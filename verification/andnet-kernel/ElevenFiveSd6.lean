import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed1080 (r : Model) : Yes (asgn r) (seeds 1080) :=
  moveClause r 1080 (sparseMask 0x93011f037c) (by decide +kernel) fun h =>
  let h0 := pos h (eq447 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq145 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1081 (r : Model) : Yes (asgn r) (seeds 1081) :=
  moveClause r 1081 (sparseMask 0x98037d) (by decide +kernel) fun h =>
  let h0 := neg h (eq448 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.1

theorem seed1082 (r : Model) : Yes (asgn r) (seeds 1082) :=
  moveClause r 1082 (sparseMask 0x124037d) (by decide +kernel) fun h =>
  let h0 := neg h (eq448 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2

theorem seed1083 (r : Model) : Yes (asgn r) (seeds 1083) :=
  moveClause r 1083 (sparseMask 0x970123037e) (by decide +kernel) fun h =>
  let h0 := pos h (eq448 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq147 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1084 (r : Model) : Yes (asgn r) (seeds 1084) :=
  moveClause r 1084 (sparseMask 0x9c037f) (by decide +kernel) fun h =>
  let h0 := neg h (eq449 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.1

theorem seed1085 (r : Model) : Yes (asgn r) (seeds 1085) :=
  moveClause r 1085 (sparseMask 0x128037f) (by decide +kernel) fun h =>
  let h0 := neg h (eq449 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2

theorem seed1086 (r : Model) : Yes (asgn r) (seeds 1086) :=
  moveClause r 1086 (sparseMask 0x9b01270380) (by decide +kernel) fun h =>
  let h0 := pos h (eq449 r) rfl
  let h1 := neg h (eq79 r) rfl
  let h2 := neg h (eq149 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1087 (r : Model) : Yes (asgn r) (seeds 1087) :=
  moveClause r 1087 (sparseMask 0xa00381) (by decide +kernel) fun h =>
  let h0 := neg h (eq450 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.1

theorem seed1088 (r : Model) : Yes (asgn r) (seeds 1088) :=
  moveClause r 1088 (sparseMask 0x12c0381) (by decide +kernel) fun h =>
  let h0 := neg h (eq450 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2

theorem seed1089 (r : Model) : Yes (asgn r) (seeds 1089) :=
  moveClause r 1089 (sparseMask 0x9f012b0382) (by decide +kernel) fun h =>
  let h0 := pos h (eq450 r) rfl
  let h1 := neg h (eq81 r) rfl
  let h2 := neg h (eq151 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1090 (r : Model) : Yes (asgn r) (seeds 1090) :=
  moveClause r 1090 (sparseMask 0x3810383) (by decide +kernel) fun h =>
  let h0 := neg h (eq451 r) rfl
  let h1 := neg h (eq450 r) rfl
  h0.1 h1

theorem seed1091 (r : Model) : Yes (asgn r) (seeds 1091) :=
  moveClause r 1091 (sparseMask 0x37f0383) (by decide +kernel) fun h =>
  let h0 := neg h (eq451 r) rfl
  let h1 := neg h (eq449 r) rfl
  h0.2.1 h1

theorem seed1092 (r : Model) : Yes (asgn r) (seeds 1092) :=
  moveClause r 1092 (sparseMask 0x37d0383) (by decide +kernel) fun h =>
  let h0 := neg h (eq451 r) rfl
  let h1 := neg h (eq448 r) rfl
  h0.2.2.1 h1

theorem seed1093 (r : Model) : Yes (asgn r) (seeds 1093) :=
  moveClause r 1093 (sparseMask 0x37b0383) (by decide +kernel) fun h =>
  let h0 := neg h (eq451 r) rfl
  let h1 := neg h (eq447 r) rfl
  h0.2.2.2.1 h1

theorem seed1094 (r : Model) : Yes (asgn r) (seeds 1094) :=
  moveClause r 1094 (sparseMask 0x3790383) (by decide +kernel) fun h =>
  let h0 := neg h (eq451 r) rfl
  let h1 := neg h (eq446 r) rfl
  h0.2.2.2.2 h1

theorem seed1095 (r : Model) : Yes (asgn r) (seeds 1095) :=
  moveClause r 1095 (sparseMask 0x37a037c037e038003820384) (by decide +kernel) fun h =>
  let h0 := pos h (eq451 r) rfl
  let h1 := pos h (eq450 r) rfl
  let h2 := pos h (eq449 r) rfl
  let h3 := pos h (eq448 r) rfl
  let h4 := pos h (eq447 r) rfl
  let h5 := pos h (eq446 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed1096 (r : Model) : Yes (asgn r) (seeds 1096) :=
  moveClause r 1096 (sparseMask 0x2f10384) (by decide +kernel) fun h =>
  let h0 := neg h (eq378 r) rfl
  let h1 := pos h (eq451 r) rfl
  h1 ⟨(fun x : q450 r => r.q.forward 2 5 10 h0 x.1 (swap r 5 10 x.2)),(fun x : q449 r => r.q.forward 2 5 9 h0 x.1 (swap r 5 9 x.2)),(fun x : q448 r => r.q.forward 2 5 8 h0 x.1 (swap r 5 8 x.2)),(fun x : q447 r => r.q.forward 2 5 7 h0 x.1 (swap r 5 7 x.2)),(fun x : q446 r => r.q.forward 2 5 6 h0 x.1 (swap r 5 6 x.2))⟩

theorem seed1097 (r : Model) : Yes (asgn r) (seeds 1097) :=
  moveClause r 1097 (sparseMask 0x1320385) (by decide +kernel) fun h =>
  let h0 := neg h (eq452 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.1

theorem seed1098 (r : Model) : Yes (asgn r) (seeds 1098) :=
  moveClause r 1098 (sparseMask 0x2fa0385) (by decide +kernel) fun h =>
  let h0 := neg h (eq452 r) rfl
  let h1 := pos h (eq382 r) rfl
  h1 h0.2

theorem seed1099 (r : Model) : Yes (asgn r) (seeds 1099) :=
  moveClause r 1099 (sparseMask 0x13102f90386) (by decide +kernel) fun h =>
  let h0 := pos h (eq452 r) rfl
  let h1 := neg h (eq154 r) rfl
  let h2 := neg h (eq382 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1100 (r : Model) : Yes (asgn r) (seeds 1100) :=
  moveClause r 1100 (sparseMask 0x1360387) (by decide +kernel) fun h =>
  let h0 := neg h (eq453 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.1

theorem seed1101 (r : Model) : Yes (asgn r) (seeds 1101) :=
  moveClause r 1101 (sparseMask 0x3000387) (by decide +kernel) fun h =>
  let h0 := neg h (eq453 r) rfl
  let h1 := pos h (eq385 r) rfl
  h1 h0.2

theorem seed1102 (r : Model) : Yes (asgn r) (seeds 1102) :=
  moveClause r 1102 (sparseMask 0x13502ff0388) (by decide +kernel) fun h =>
  let h0 := pos h (eq453 r) rfl
  let h1 := neg h (eq156 r) rfl
  let h2 := neg h (eq385 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1103 (r : Model) : Yes (asgn r) (seeds 1103) :=
  moveClause r 1103 (sparseMask 0x13a0389) (by decide +kernel) fun h =>
  let h0 := neg h (eq454 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.1

theorem seed1104 (r : Model) : Yes (asgn r) (seeds 1104) :=
  moveClause r 1104 (sparseMask 0x3060389) (by decide +kernel) fun h =>
  let h0 := neg h (eq454 r) rfl
  let h1 := pos h (eq388 r) rfl
  h1 h0.2

theorem seed1105 (r : Model) : Yes (asgn r) (seeds 1105) :=
  moveClause r 1105 (sparseMask 0x1390305038a) (by decide +kernel) fun h =>
  let h0 := pos h (eq454 r) rfl
  let h1 := neg h (eq158 r) rfl
  let h2 := neg h (eq388 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1106 (r : Model) : Yes (asgn r) (seeds 1106) :=
  moveClause r 1106 (sparseMask 0x13e038b) (by decide +kernel) fun h =>
  let h0 := neg h (eq455 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.1

theorem seed1107 (r : Model) : Yes (asgn r) (seeds 1107) :=
  moveClause r 1107 (sparseMask 0x30c038b) (by decide +kernel) fun h =>
  let h0 := neg h (eq455 r) rfl
  let h1 := pos h (eq391 r) rfl
  h1 h0.2

theorem seed1108 (r : Model) : Yes (asgn r) (seeds 1108) :=
  moveClause r 1108 (sparseMask 0x13d030b038c) (by decide +kernel) fun h =>
  let h0 := pos h (eq455 r) rfl
  let h1 := neg h (eq160 r) rfl
  let h2 := neg h (eq391 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1109 (r : Model) : Yes (asgn r) (seeds 1109) :=
  moveClause r 1109 (sparseMask 0x142038d) (by decide +kernel) fun h =>
  let h0 := neg h (eq456 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.1

theorem seed1110 (r : Model) : Yes (asgn r) (seeds 1110) :=
  moveClause r 1110 (sparseMask 0x312038d) (by decide +kernel) fun h =>
  let h0 := neg h (eq456 r) rfl
  let h1 := pos h (eq394 r) rfl
  h1 h0.2

theorem seed1111 (r : Model) : Yes (asgn r) (seeds 1111) :=
  moveClause r 1111 (sparseMask 0x1410311038e) (by decide +kernel) fun h =>
  let h0 := pos h (eq456 r) rfl
  let h1 := neg h (eq162 r) rfl
  let h2 := neg h (eq394 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1112 (r : Model) : Yes (asgn r) (seeds 1112) :=
  moveClause r 1112 (sparseMask 0x38d038f) (by decide +kernel) fun h =>
  let h0 := neg h (eq457 r) rfl
  let h1 := neg h (eq456 r) rfl
  h0.1 h1

theorem seed1113 (r : Model) : Yes (asgn r) (seeds 1113) :=
  moveClause r 1113 (sparseMask 0x38b038f) (by decide +kernel) fun h =>
  let h0 := neg h (eq457 r) rfl
  let h1 := neg h (eq455 r) rfl
  h0.2.1 h1

theorem seed1114 (r : Model) : Yes (asgn r) (seeds 1114) :=
  moveClause r 1114 (sparseMask 0x389038f) (by decide +kernel) fun h =>
  let h0 := neg h (eq457 r) rfl
  let h1 := neg h (eq454 r) rfl
  h0.2.2.1 h1

theorem seed1115 (r : Model) : Yes (asgn r) (seeds 1115) :=
  moveClause r 1115 (sparseMask 0x387038f) (by decide +kernel) fun h =>
  let h0 := neg h (eq457 r) rfl
  let h1 := neg h (eq453 r) rfl
  h0.2.2.2.1 h1

theorem seed1116 (r : Model) : Yes (asgn r) (seeds 1116) :=
  moveClause r 1116 (sparseMask 0x385038f) (by decide +kernel) fun h =>
  let h0 := neg h (eq457 r) rfl
  let h1 := neg h (eq452 r) rfl
  h0.2.2.2.2 h1

theorem seed1117 (r : Model) : Yes (asgn r) (seeds 1117) :=
  moveClause r 1117 (sparseMask 0x3860388038a038c038e0390) (by decide +kernel) fun h =>
  let h0 := pos h (eq457 r) rfl
  let h1 := pos h (eq456 r) rfl
  let h2 := pos h (eq455 r) rfl
  let h3 := pos h (eq454 r) rfl
  let h4 := pos h (eq453 r) rfl
  let h5 := pos h (eq452 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed1118 (r : Model) : Yes (asgn r) (seeds 1118) :=
  moveClause r 1118 (sparseMask 0x2f10390) (by decide +kernel) fun h =>
  let h0 := neg h (eq378 r) rfl
  let h1 := pos h (eq457 r) rfl
  h1 ⟨(fun x : q456 r => r.q.back 2 5 10 h0 x.1 ⟨(swap r 2 10 x.2.2),x.2.1⟩),(fun x : q455 r => r.q.back 2 5 9 h0 x.1 ⟨(swap r 2 9 x.2.2),x.2.1⟩),(fun x : q454 r => r.q.back 2 5 8 h0 x.1 ⟨(swap r 2 8 x.2.2),x.2.1⟩),(fun x : q453 r => r.q.back 2 5 7 h0 x.1 ⟨(swap r 2 7 x.2.2),x.2.1⟩),(fun x : q452 r => r.q.back 2 5 6 h0 x.1 ⟨(swap r 2 6 x.2.2),x.2.1⟩)⟩

theorem seed1119 (r : Model) : Yes (asgn r) (seeds 1119) :=
  moveClause r 1119 (sparseMask 0x7602f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq381 r) rfl
  let h1 := pos h (eq60 r) rfl
  h1 ((r.q.sub 2 6 h0))

theorem seed1120 (r : Model) : Yes (asgn r) (seeds 1120) :=
  moveClause r 1120 (sparseMask 0x2f70391) (by decide +kernel) fun h =>
  let h0 := neg h (eq381 r) rfl
  let h1 := neg h (eq458 r) rfl
  r.q.asymm 2 6 h0 h1

theorem seed1121 (r : Model) : Yes (asgn r) (seeds 1121) :=
  moveClause r 1121 (sparseMask 0x8c0393) (by decide +kernel) fun h =>
  let h0 := neg h (eq459 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.1

theorem seed1122 (r : Model) : Yes (asgn r) (seeds 1122) :=
  moveClause r 1122 (sparseMask 0x11c0393) (by decide +kernel) fun h =>
  let h0 := neg h (eq459 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2

theorem seed1123 (r : Model) : Yes (asgn r) (seeds 1123) :=
  moveClause r 1123 (sparseMask 0x8b011b0394) (by decide +kernel) fun h =>
  let h0 := pos h (eq459 r) rfl
  let h1 := neg h (eq71 r) rfl
  let h2 := neg h (eq143 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1124 (r : Model) : Yes (asgn r) (seeds 1124) :=
  moveClause r 1124 (sparseMask 0x940395) (by decide +kernel) fun h =>
  let h0 := neg h (eq460 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.1

theorem seed1125 (r : Model) : Yes (asgn r) (seeds 1125) :=
  moveClause r 1125 (sparseMask 0x14c0395) (by decide +kernel) fun h =>
  let h0 := neg h (eq460 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2

theorem seed1126 (r : Model) : Yes (asgn r) (seeds 1126) :=
  moveClause r 1126 (sparseMask 0x93014b0396) (by decide +kernel) fun h =>
  let h0 := pos h (eq460 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq167 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1127 (r : Model) : Yes (asgn r) (seeds 1127) :=
  moveClause r 1127 (sparseMask 0x980397) (by decide +kernel) fun h =>
  let h0 := neg h (eq461 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.1

theorem seed1128 (r : Model) : Yes (asgn r) (seeds 1128) :=
  moveClause r 1128 (sparseMask 0x1500397) (by decide +kernel) fun h =>
  let h0 := neg h (eq461 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2

theorem seed1129 (r : Model) : Yes (asgn r) (seeds 1129) :=
  moveClause r 1129 (sparseMask 0x97014f0398) (by decide +kernel) fun h =>
  let h0 := pos h (eq461 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq169 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1130 (r : Model) : Yes (asgn r) (seeds 1130) :=
  moveClause r 1130 (sparseMask 0x9c0399) (by decide +kernel) fun h =>
  let h0 := neg h (eq462 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.1

theorem seed1131 (r : Model) : Yes (asgn r) (seeds 1131) :=
  moveClause r 1131 (sparseMask 0x1540399) (by decide +kernel) fun h =>
  let h0 := neg h (eq462 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2

theorem seed1132 (r : Model) : Yes (asgn r) (seeds 1132) :=
  moveClause r 1132 (sparseMask 0x9b0153039a) (by decide +kernel) fun h =>
  let h0 := pos h (eq462 r) rfl
  let h1 := neg h (eq79 r) rfl
  let h2 := neg h (eq171 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1133 (r : Model) : Yes (asgn r) (seeds 1133) :=
  moveClause r 1133 (sparseMask 0xa0039b) (by decide +kernel) fun h =>
  let h0 := neg h (eq463 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.1

theorem seed1134 (r : Model) : Yes (asgn r) (seeds 1134) :=
  moveClause r 1134 (sparseMask 0x158039b) (by decide +kernel) fun h =>
  let h0 := neg h (eq463 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2

theorem seed1135 (r : Model) : Yes (asgn r) (seeds 1135) :=
  moveClause r 1135 (sparseMask 0x9f0157039c) (by decide +kernel) fun h =>
  let h0 := pos h (eq463 r) rfl
  let h1 := neg h (eq81 r) rfl
  let h2 := neg h (eq173 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1136 (r : Model) : Yes (asgn r) (seeds 1136) :=
  moveClause r 1136 (sparseMask 0x39b039d) (by decide +kernel) fun h =>
  let h0 := neg h (eq464 r) rfl
  let h1 := neg h (eq463 r) rfl
  h0.1 h1

theorem seed1137 (r : Model) : Yes (asgn r) (seeds 1137) :=
  moveClause r 1137 (sparseMask 0x399039d) (by decide +kernel) fun h =>
  let h0 := neg h (eq464 r) rfl
  let h1 := neg h (eq462 r) rfl
  h0.2.1 h1

theorem seed1138 (r : Model) : Yes (asgn r) (seeds 1138) :=
  moveClause r 1138 (sparseMask 0x397039d) (by decide +kernel) fun h =>
  let h0 := neg h (eq464 r) rfl
  let h1 := neg h (eq461 r) rfl
  h0.2.2.1 h1

theorem seed1139 (r : Model) : Yes (asgn r) (seeds 1139) :=
  moveClause r 1139 (sparseMask 0x395039d) (by decide +kernel) fun h =>
  let h0 := neg h (eq464 r) rfl
  let h1 := neg h (eq460 r) rfl
  h0.2.2.2.1 h1

theorem seed1140 (r : Model) : Yes (asgn r) (seeds 1140) :=
  moveClause r 1140 (sparseMask 0x393039d) (by decide +kernel) fun h =>
  let h0 := neg h (eq464 r) rfl
  let h1 := neg h (eq459 r) rfl
  h0.2.2.2.2 h1

theorem seed1141 (r : Model) : Yes (asgn r) (seeds 1141) :=
  moveClause r 1141 (sparseMask 0x39403960398039a039c039e) (by decide +kernel) fun h =>
  let h0 := pos h (eq464 r) rfl
  let h1 := pos h (eq463 r) rfl
  let h2 := pos h (eq462 r) rfl
  let h3 := pos h (eq461 r) rfl
  let h4 := pos h (eq460 r) rfl
  let h5 := pos h (eq459 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed1142 (r : Model) : Yes (asgn r) (seeds 1142) :=
  moveClause r 1142 (sparseMask 0x2f7039e) (by decide +kernel) fun h =>
  let h0 := neg h (eq381 r) rfl
  let h1 := pos h (eq464 r) rfl
  h1 ⟨(fun x : q463 r => r.q.forward 2 6 10 h0 x.1 (swap r 6 10 x.2)),(fun x : q462 r => r.q.forward 2 6 9 h0 x.1 (swap r 6 9 x.2)),(fun x : q461 r => r.q.forward 2 6 8 h0 x.1 (swap r 6 8 x.2)),(fun x : q460 r => r.q.forward 2 6 7 h0 x.1 (swap r 6 7 x.2)),(fun x : q459 r => r.q.forward 2 6 5 h0 x.1 x.2)⟩

theorem seed1143 (r : Model) : Yes (asgn r) (seeds 1143) :=
  moveClause r 1143 (sparseMask 0x15e039f) (by decide +kernel) fun h =>
  let h0 := neg h (eq465 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.1

theorem seed1144 (r : Model) : Yes (asgn r) (seeds 1144) :=
  moveClause r 1144 (sparseMask 0x300039f) (by decide +kernel) fun h =>
  let h0 := neg h (eq465 r) rfl
  let h1 := pos h (eq385 r) rfl
  h1 h0.2

theorem seed1145 (r : Model) : Yes (asgn r) (seeds 1145) :=
  moveClause r 1145 (sparseMask 0x15d02ff03a0) (by decide +kernel) fun h =>
  let h0 := pos h (eq465 r) rfl
  let h1 := neg h (eq176 r) rfl
  let h2 := neg h (eq385 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1146 (r : Model) : Yes (asgn r) (seeds 1146) :=
  moveClause r 1146 (sparseMask 0x16203a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq466 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.1

theorem seed1147 (r : Model) : Yes (asgn r) (seeds 1147) :=
  moveClause r 1147 (sparseMask 0x30603a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq466 r) rfl
  let h1 := pos h (eq388 r) rfl
  h1 h0.2

theorem seed1148 (r : Model) : Yes (asgn r) (seeds 1148) :=
  moveClause r 1148 (sparseMask 0x161030503a2) (by decide +kernel) fun h =>
  let h0 := pos h (eq466 r) rfl
  let h1 := neg h (eq178 r) rfl
  let h2 := neg h (eq388 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1149 (r : Model) : Yes (asgn r) (seeds 1149) :=
  moveClause r 1149 (sparseMask 0x16603a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq467 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.1

theorem seed1150 (r : Model) : Yes (asgn r) (seeds 1150) :=
  moveClause r 1150 (sparseMask 0x30c03a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq467 r) rfl
  let h1 := pos h (eq391 r) rfl
  h1 h0.2

theorem seed1151 (r : Model) : Yes (asgn r) (seeds 1151) :=
  moveClause r 1151 (sparseMask 0x165030b03a4) (by decide +kernel) fun h =>
  let h0 := pos h (eq467 r) rfl
  let h1 := neg h (eq180 r) rfl
  let h2 := neg h (eq391 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1152 (r : Model) : Yes (asgn r) (seeds 1152) :=
  moveClause r 1152 (sparseMask 0x16a03a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq468 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.1

theorem seed1153 (r : Model) : Yes (asgn r) (seeds 1153) :=
  moveClause r 1153 (sparseMask 0x31203a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq468 r) rfl
  let h1 := pos h (eq394 r) rfl
  h1 h0.2

theorem seed1154 (r : Model) : Yes (asgn r) (seeds 1154) :=
  moveClause r 1154 (sparseMask 0x169031103a6) (by decide +kernel) fun h =>
  let h0 := pos h (eq468 r) rfl
  let h1 := neg h (eq182 r) rfl
  let h2 := neg h (eq394 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1155 (r : Model) : Yes (asgn r) (seeds 1155) :=
  moveClause r 1155 (sparseMask 0x3a503a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq469 r) rfl
  let h1 := neg h (eq468 r) rfl
  h0.1 h1

theorem seed1156 (r : Model) : Yes (asgn r) (seeds 1156) :=
  moveClause r 1156 (sparseMask 0x3a303a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq469 r) rfl
  let h1 := neg h (eq467 r) rfl
  h0.2.1 h1

theorem seed1157 (r : Model) : Yes (asgn r) (seeds 1157) :=
  moveClause r 1157 (sparseMask 0x3a103a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq469 r) rfl
  let h1 := neg h (eq466 r) rfl
  h0.2.2.1 h1

theorem seed1158 (r : Model) : Yes (asgn r) (seeds 1158) :=
  moveClause r 1158 (sparseMask 0x39f03a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq469 r) rfl
  let h1 := neg h (eq465 r) rfl
  h0.2.2.2 h1

theorem seed1159 (r : Model) : Yes (asgn r) (seeds 1159) :=
  moveClause r 1159 (sparseMask 0x3a003a203a403a603a8) (by decide +kernel) fun h =>
  let h0 := pos h (eq469 r) rfl
  let h1 := pos h (eq468 r) rfl
  let h2 := pos h (eq467 r) rfl
  let h3 := pos h (eq466 r) rfl
  let h4 := pos h (eq465 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed1160 (r : Model) : Yes (asgn r) (seeds 1160) :=
  moveClause r 1160 (sparseMask 0x2f703a8) (by decide +kernel) fun h =>
  let h0 := neg h (eq381 r) rfl
  let h1 := pos h (eq469 r) rfl
  h1 ⟨(fun x : q468 r => r.q.back 2 6 10 h0 x.1 ⟨(swap r 2 10 x.2.2),x.2.1⟩),(fun x : q467 r => r.q.back 2 6 9 h0 x.1 ⟨(swap r 2 9 x.2.2),x.2.1⟩),(fun x : q466 r => r.q.back 2 6 8 h0 x.1 ⟨(swap r 2 8 x.2.2),x.2.1⟩),(fun x : q465 r => r.q.back 2 6 7 h0 x.1 ⟨(swap r 2 7 x.2.2),x.2.1⟩)⟩

theorem seed1161 (r : Model) : Yes (asgn r) (seeds 1161) :=
  moveClause r 1161 (sparseMask 0x7a02fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq384 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 ((r.q.sub 2 7 h0))

theorem seed1162 (r : Model) : Yes (asgn r) (seeds 1162) :=
  moveClause r 1162 (sparseMask 0x2fd03a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq384 r) rfl
  let h1 := neg h (eq470 r) rfl
  r.q.asymm 2 7 h0 h1

theorem seed1163 (r : Model) : Yes (asgn r) (seeds 1163) :=
  moveClause r 1163 (sparseMask 0x8c03ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq471 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.1

theorem seed1164 (r : Model) : Yes (asgn r) (seeds 1164) :=
  moveClause r 1164 (sparseMask 0x12003ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq471 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2

theorem seed1165 (r : Model) : Yes (asgn r) (seeds 1165) :=
  moveClause r 1165 (sparseMask 0x8b011f03ac) (by decide +kernel) fun h =>
  let h0 := pos h (eq471 r) rfl
  let h1 := neg h (eq71 r) rfl
  let h2 := neg h (eq145 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1166 (r : Model) : Yes (asgn r) (seeds 1166) :=
  moveClause r 1166 (sparseMask 0x9003ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq472 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.1

theorem seed1167 (r : Model) : Yes (asgn r) (seeds 1167) :=
  moveClause r 1167 (sparseMask 0x14c03ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq472 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2

theorem seed1168 (r : Model) : Yes (asgn r) (seeds 1168) :=
  moveClause r 1168 (sparseMask 0x8f014b03ae) (by decide +kernel) fun h =>
  let h0 := pos h (eq472 r) rfl
  let h1 := neg h (eq73 r) rfl
  let h2 := neg h (eq167 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1169 (r : Model) : Yes (asgn r) (seeds 1169) :=
  moveClause r 1169 (sparseMask 0x9803af) (by decide +kernel) fun h =>
  let h0 := neg h (eq473 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.1

theorem seed1170 (r : Model) : Yes (asgn r) (seeds 1170) :=
  moveClause r 1170 (sparseMask 0x17603af) (by decide +kernel) fun h =>
  let h0 := neg h (eq473 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2

theorem seed1171 (r : Model) : Yes (asgn r) (seeds 1171) :=
  moveClause r 1171 (sparseMask 0x97017503b0) (by decide +kernel) fun h =>
  let h0 := pos h (eq473 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq188 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1172 (r : Model) : Yes (asgn r) (seeds 1172) :=
  moveClause r 1172 (sparseMask 0x9c03b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq474 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.1

theorem seed1173 (r : Model) : Yes (asgn r) (seeds 1173) :=
  moveClause r 1173 (sparseMask 0x17a03b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq474 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2

theorem seed1174 (r : Model) : Yes (asgn r) (seeds 1174) :=
  moveClause r 1174 (sparseMask 0x9b017903b2) (by decide +kernel) fun h =>
  let h0 := pos h (eq474 r) rfl
  let h1 := neg h (eq79 r) rfl
  let h2 := neg h (eq190 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1175 (r : Model) : Yes (asgn r) (seeds 1175) :=
  moveClause r 1175 (sparseMask 0xa003b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq475 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.1

theorem seed1176 (r : Model) : Yes (asgn r) (seeds 1176) :=
  moveClause r 1176 (sparseMask 0x17e03b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq475 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2

theorem seed1177 (r : Model) : Yes (asgn r) (seeds 1177) :=
  moveClause r 1177 (sparseMask 0x9f017d03b4) (by decide +kernel) fun h =>
  let h0 := pos h (eq475 r) rfl
  let h1 := neg h (eq81 r) rfl
  let h2 := neg h (eq192 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1178 (r : Model) : Yes (asgn r) (seeds 1178) :=
  moveClause r 1178 (sparseMask 0x3b303b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq476 r) rfl
  let h1 := neg h (eq475 r) rfl
  h0.1 h1

theorem seed1179 (r : Model) : Yes (asgn r) (seeds 1179) :=
  moveClause r 1179 (sparseMask 0x3b103b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq476 r) rfl
  let h1 := neg h (eq474 r) rfl
  h0.2.1 h1

theorem seed1180 (r : Model) : Yes (asgn r) (seeds 1180) :=
  moveClause r 1180 (sparseMask 0x3af03b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq476 r) rfl
  let h1 := neg h (eq473 r) rfl
  h0.2.2.1 h1

theorem seed1181 (r : Model) : Yes (asgn r) (seeds 1181) :=
  moveClause r 1181 (sparseMask 0x3ad03b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq476 r) rfl
  let h1 := neg h (eq472 r) rfl
  h0.2.2.2.1 h1

theorem seed1182 (r : Model) : Yes (asgn r) (seeds 1182) :=
  moveClause r 1182 (sparseMask 0x3ab03b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq476 r) rfl
  let h1 := neg h (eq471 r) rfl
  h0.2.2.2.2 h1

theorem seed1183 (r : Model) : Yes (asgn r) (seeds 1183) :=
  moveClause r 1183 (sparseMask 0x3ac03ae03b003b203b403b6) (by decide +kernel) fun h =>
  let h0 := pos h (eq476 r) rfl
  let h1 := pos h (eq475 r) rfl
  let h2 := pos h (eq474 r) rfl
  let h3 := pos h (eq473 r) rfl
  let h4 := pos h (eq472 r) rfl
  let h5 := pos h (eq471 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed1184 (r : Model) : Yes (asgn r) (seeds 1184) :=
  moveClause r 1184 (sparseMask 0x2fd03b6) (by decide +kernel) fun h =>
  let h0 := neg h (eq384 r) rfl
  let h1 := pos h (eq476 r) rfl
  h1 ⟨(fun x : q475 r => r.q.forward 2 7 10 h0 x.1 (swap r 7 10 x.2)),(fun x : q474 r => r.q.forward 2 7 9 h0 x.1 (swap r 7 9 x.2)),(fun x : q473 r => r.q.forward 2 7 8 h0 x.1 (swap r 7 8 x.2)),(fun x : q472 r => r.q.forward 2 7 6 h0 x.1 x.2),(fun x : q471 r => r.q.forward 2 7 5 h0 x.1 x.2)⟩

theorem seed1185 (r : Model) : Yes (asgn r) (seeds 1185) :=
  moveClause r 1185 (sparseMask 0x18403b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq477 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.1

theorem seed1186 (r : Model) : Yes (asgn r) (seeds 1186) :=
  moveClause r 1186 (sparseMask 0x30603b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq477 r) rfl
  let h1 := pos h (eq388 r) rfl
  h1 h0.2

theorem seed1187 (r : Model) : Yes (asgn r) (seeds 1187) :=
  moveClause r 1187 (sparseMask 0x183030503b8) (by decide +kernel) fun h =>
  let h0 := pos h (eq477 r) rfl
  let h1 := neg h (eq195 r) rfl
  let h2 := neg h (eq388 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1188 (r : Model) : Yes (asgn r) (seeds 1188) :=
  moveClause r 1188 (sparseMask 0x18803b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq478 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.1

theorem seed1189 (r : Model) : Yes (asgn r) (seeds 1189) :=
  moveClause r 1189 (sparseMask 0x30c03b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq478 r) rfl
  let h1 := pos h (eq391 r) rfl
  h1 h0.2

theorem seed1190 (r : Model) : Yes (asgn r) (seeds 1190) :=
  moveClause r 1190 (sparseMask 0x187030b03ba) (by decide +kernel) fun h =>
  let h0 := pos h (eq478 r) rfl
  let h1 := neg h (eq197 r) rfl
  let h2 := neg h (eq391 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1191 (r : Model) : Yes (asgn r) (seeds 1191) :=
  moveClause r 1191 (sparseMask 0x18c03bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq479 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.1

theorem seed1192 (r : Model) : Yes (asgn r) (seeds 1192) :=
  moveClause r 1192 (sparseMask 0x31203bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq479 r) rfl
  let h1 := pos h (eq394 r) rfl
  h1 h0.2

theorem seed1193 (r : Model) : Yes (asgn r) (seeds 1193) :=
  moveClause r 1193 (sparseMask 0x18b031103bc) (by decide +kernel) fun h =>
  let h0 := pos h (eq479 r) rfl
  let h1 := neg h (eq199 r) rfl
  let h2 := neg h (eq394 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1194 (r : Model) : Yes (asgn r) (seeds 1194) :=
  moveClause r 1194 (sparseMask 0x3bb03bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq480 r) rfl
  let h1 := neg h (eq479 r) rfl
  h0.1 h1

theorem seed1195 (r : Model) : Yes (asgn r) (seeds 1195) :=
  moveClause r 1195 (sparseMask 0x3b903bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq480 r) rfl
  let h1 := neg h (eq478 r) rfl
  h0.2.1 h1

theorem seed1196 (r : Model) : Yes (asgn r) (seeds 1196) :=
  moveClause r 1196 (sparseMask 0x3b703bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq480 r) rfl
  let h1 := neg h (eq477 r) rfl
  h0.2.2 h1

theorem seed1197 (r : Model) : Yes (asgn r) (seeds 1197) :=
  moveClause r 1197 (sparseMask 0x3b803ba03bc03be) (by decide +kernel) fun h =>
  let h0 := pos h (eq480 r) rfl
  let h1 := pos h (eq479 r) rfl
  let h2 := pos h (eq478 r) rfl
  let h3 := pos h (eq477 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed1198 (r : Model) : Yes (asgn r) (seeds 1198) :=
  moveClause r 1198 (sparseMask 0x2fd03be) (by decide +kernel) fun h =>
  let h0 := neg h (eq384 r) rfl
  let h1 := pos h (eq480 r) rfl
  h1 ⟨(fun x : q479 r => r.q.back 2 7 10 h0 x.1 ⟨(swap r 2 10 x.2.2),x.2.1⟩),(fun x : q478 r => r.q.back 2 7 9 h0 x.1 ⟨(swap r 2 9 x.2.2),x.2.1⟩),(fun x : q477 r => r.q.back 2 7 8 h0 x.1 ⟨(swap r 2 8 x.2.2),x.2.1⟩)⟩

theorem seed1199 (r : Model) : Yes (asgn r) (seeds 1199) :=
  moveClause r 1199 (sparseMask 0x7e0303) (by decide +kernel) fun h =>
  let h0 := neg h (eq387 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 ((r.q.sub 2 8 h0))

theorem seed1200 (r : Model) : Yes (asgn r) (seeds 1200) :=
  moveClause r 1200 (sparseMask 0x30303bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq387 r) rfl
  let h1 := neg h (eq481 r) rfl
  r.q.asymm 2 8 h0 h1

theorem seed1201 (r : Model) : Yes (asgn r) (seeds 1201) :=
  moveClause r 1201 (sparseMask 0x8c03c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq482 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.1

theorem seed1202 (r : Model) : Yes (asgn r) (seeds 1202) :=
  moveClause r 1202 (sparseMask 0x12403c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq482 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2

theorem seed1203 (r : Model) : Yes (asgn r) (seeds 1203) :=
  moveClause r 1203 (sparseMask 0x8b012303c2) (by decide +kernel) fun h =>
  let h0 := pos h (eq482 r) rfl
  let h1 := neg h (eq71 r) rfl
  let h2 := neg h (eq147 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1204 (r : Model) : Yes (asgn r) (seeds 1204) :=
  moveClause r 1204 (sparseMask 0x9003c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq483 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.1

theorem seed1205 (r : Model) : Yes (asgn r) (seeds 1205) :=
  moveClause r 1205 (sparseMask 0x15003c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq483 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2

theorem seed1206 (r : Model) : Yes (asgn r) (seeds 1206) :=
  moveClause r 1206 (sparseMask 0x8f014f03c4) (by decide +kernel) fun h =>
  let h0 := pos h (eq483 r) rfl
  let h1 := neg h (eq73 r) rfl
  let h2 := neg h (eq169 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1207 (r : Model) : Yes (asgn r) (seeds 1207) :=
  moveClause r 1207 (sparseMask 0x9403c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq484 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.1

theorem seed1208 (r : Model) : Yes (asgn r) (seeds 1208) :=
  moveClause r 1208 (sparseMask 0x17603c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq484 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2

theorem seed1209 (r : Model) : Yes (asgn r) (seeds 1209) :=
  moveClause r 1209 (sparseMask 0x93017503c6) (by decide +kernel) fun h =>
  let h0 := pos h (eq484 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq188 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1210 (r : Model) : Yes (asgn r) (seeds 1210) :=
  moveClause r 1210 (sparseMask 0x9c03c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq485 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.1

theorem seed1211 (r : Model) : Yes (asgn r) (seeds 1211) :=
  moveClause r 1211 (sparseMask 0x19a03c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq485 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2

theorem seed1212 (r : Model) : Yes (asgn r) (seeds 1212) :=
  moveClause r 1212 (sparseMask 0x9b019903c8) (by decide +kernel) fun h =>
  let h0 := pos h (eq485 r) rfl
  let h1 := neg h (eq79 r) rfl
  let h2 := neg h (eq206 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1213 (r : Model) : Yes (asgn r) (seeds 1213) :=
  moveClause r 1213 (sparseMask 0xa003c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq486 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.1

theorem seed1214 (r : Model) : Yes (asgn r) (seeds 1214) :=
  moveClause r 1214 (sparseMask 0x19e03c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq486 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2

theorem seed1215 (r : Model) : Yes (asgn r) (seeds 1215) :=
  moveClause r 1215 (sparseMask 0x9f019d03ca) (by decide +kernel) fun h =>
  let h0 := pos h (eq486 r) rfl
  let h1 := neg h (eq81 r) rfl
  let h2 := neg h (eq208 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1216 (r : Model) : Yes (asgn r) (seeds 1216) :=
  moveClause r 1216 (sparseMask 0x3c903cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq487 r) rfl
  let h1 := neg h (eq486 r) rfl
  h0.1 h1

theorem seed1217 (r : Model) : Yes (asgn r) (seeds 1217) :=
  moveClause r 1217 (sparseMask 0x3c703cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq487 r) rfl
  let h1 := neg h (eq485 r) rfl
  h0.2.1 h1

theorem seed1218 (r : Model) : Yes (asgn r) (seeds 1218) :=
  moveClause r 1218 (sparseMask 0x3c503cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq487 r) rfl
  let h1 := neg h (eq484 r) rfl
  h0.2.2.1 h1

theorem seed1219 (r : Model) : Yes (asgn r) (seeds 1219) :=
  moveClause r 1219 (sparseMask 0x3c303cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq487 r) rfl
  let h1 := neg h (eq483 r) rfl
  h0.2.2.2.1 h1

theorem seed1220 (r : Model) : Yes (asgn r) (seeds 1220) :=
  moveClause r 1220 (sparseMask 0x3c103cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq487 r) rfl
  let h1 := neg h (eq482 r) rfl
  h0.2.2.2.2 h1

theorem seed1221 (r : Model) : Yes (asgn r) (seeds 1221) :=
  moveClause r 1221 (sparseMask 0x3c203c403c603c803ca03cc) (by decide +kernel) fun h =>
  let h0 := pos h (eq487 r) rfl
  let h1 := pos h (eq486 r) rfl
  let h2 := pos h (eq485 r) rfl
  let h3 := pos h (eq484 r) rfl
  let h4 := pos h (eq483 r) rfl
  let h5 := pos h (eq482 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed1222 (r : Model) : Yes (asgn r) (seeds 1222) :=
  moveClause r 1222 (sparseMask 0x30303cc) (by decide +kernel) fun h =>
  let h0 := neg h (eq387 r) rfl
  let h1 := pos h (eq487 r) rfl
  h1 ⟨(fun x : q486 r => r.q.forward 2 8 10 h0 x.1 (swap r 8 10 x.2)),(fun x : q485 r => r.q.forward 2 8 9 h0 x.1 (swap r 8 9 x.2)),(fun x : q484 r => r.q.forward 2 8 7 h0 x.1 x.2),(fun x : q483 r => r.q.forward 2 8 6 h0 x.1 x.2),(fun x : q482 r => r.q.forward 2 8 5 h0 x.1 x.2)⟩

theorem seed1223 (r : Model) : Yes (asgn r) (seeds 1223) :=
  moveClause r 1223 (sparseMask 0x1a403cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq488 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.1

theorem seed1224 (r : Model) : Yes (asgn r) (seeds 1224) :=
  moveClause r 1224 (sparseMask 0x30c03cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq488 r) rfl
  let h1 := pos h (eq391 r) rfl
  h1 h0.2

theorem seed1225 (r : Model) : Yes (asgn r) (seeds 1225) :=
  moveClause r 1225 (sparseMask 0x1a3030b03ce) (by decide +kernel) fun h =>
  let h0 := pos h (eq488 r) rfl
  let h1 := neg h (eq211 r) rfl
  let h2 := neg h (eq391 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1226 (r : Model) : Yes (asgn r) (seeds 1226) :=
  moveClause r 1226 (sparseMask 0x1a803cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq489 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.1

theorem seed1227 (r : Model) : Yes (asgn r) (seeds 1227) :=
  moveClause r 1227 (sparseMask 0x31203cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq489 r) rfl
  let h1 := pos h (eq394 r) rfl
  h1 h0.2

theorem seed1228 (r : Model) : Yes (asgn r) (seeds 1228) :=
  moveClause r 1228 (sparseMask 0x1a7031103d0) (by decide +kernel) fun h =>
  let h0 := pos h (eq489 r) rfl
  let h1 := neg h (eq213 r) rfl
  let h2 := neg h (eq394 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1229 (r : Model) : Yes (asgn r) (seeds 1229) :=
  moveClause r 1229 (sparseMask 0x3cf03d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq490 r) rfl
  let h1 := neg h (eq489 r) rfl
  h0.1 h1

theorem seed1230 (r : Model) : Yes (asgn r) (seeds 1230) :=
  moveClause r 1230 (sparseMask 0x3cd03d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq490 r) rfl
  let h1 := neg h (eq488 r) rfl
  h0.2 h1

theorem seed1231 (r : Model) : Yes (asgn r) (seeds 1231) :=
  moveClause r 1231 (sparseMask 0x3ce03d003d2) (by decide +kernel) fun h =>
  let h0 := pos h (eq490 r) rfl
  let h1 := pos h (eq489 r) rfl
  let h2 := pos h (eq488 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1232 (r : Model) : Yes (asgn r) (seeds 1232) :=
  moveClause r 1232 (sparseMask 0x30303d2) (by decide +kernel) fun h =>
  let h0 := neg h (eq387 r) rfl
  let h1 := pos h (eq490 r) rfl
  h1 ⟨(fun x : q489 r => r.q.back 2 8 10 h0 x.1 ⟨(swap r 2 10 x.2.2),x.2.1⟩),(fun x : q488 r => r.q.back 2 8 9 h0 x.1 ⟨(swap r 2 9 x.2.2),x.2.1⟩)⟩

theorem seed1233 (r : Model) : Yes (asgn r) (seeds 1233) :=
  moveClause r 1233 (sparseMask 0x820309) (by decide +kernel) fun h =>
  let h0 := neg h (eq390 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 ((r.q.sub 2 9 h0))

theorem seed1234 (r : Model) : Yes (asgn r) (seeds 1234) :=
  moveClause r 1234 (sparseMask 0x30903d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq390 r) rfl
  let h1 := neg h (eq491 r) rfl
  r.q.asymm 2 9 h0 h1

theorem seed1235 (r : Model) : Yes (asgn r) (seeds 1235) :=
  moveClause r 1235 (sparseMask 0x8c03d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq492 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.1

theorem seed1236 (r : Model) : Yes (asgn r) (seeds 1236) :=
  moveClause r 1236 (sparseMask 0x12803d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq492 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2

theorem seed1237 (r : Model) : Yes (asgn r) (seeds 1237) :=
  moveClause r 1237 (sparseMask 0x8b012703d6) (by decide +kernel) fun h =>
  let h0 := pos h (eq492 r) rfl
  let h1 := neg h (eq71 r) rfl
  let h2 := neg h (eq149 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1238 (r : Model) : Yes (asgn r) (seeds 1238) :=
  moveClause r 1238 (sparseMask 0x9003d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq493 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.1

theorem seed1239 (r : Model) : Yes (asgn r) (seeds 1239) :=
  moveClause r 1239 (sparseMask 0x15403d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq493 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2

theorem seed1240 (r : Model) : Yes (asgn r) (seeds 1240) :=
  moveClause r 1240 (sparseMask 0x8f015303d8) (by decide +kernel) fun h =>
  let h0 := pos h (eq493 r) rfl
  let h1 := neg h (eq73 r) rfl
  let h2 := neg h (eq171 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1241 (r : Model) : Yes (asgn r) (seeds 1241) :=
  moveClause r 1241 (sparseMask 0x9403d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq494 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.1

theorem seed1242 (r : Model) : Yes (asgn r) (seeds 1242) :=
  moveClause r 1242 (sparseMask 0x17a03d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq494 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2

theorem seed1243 (r : Model) : Yes (asgn r) (seeds 1243) :=
  moveClause r 1243 (sparseMask 0x93017903da) (by decide +kernel) fun h =>
  let h0 := pos h (eq494 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq190 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1244 (r : Model) : Yes (asgn r) (seeds 1244) :=
  moveClause r 1244 (sparseMask 0x9803db) (by decide +kernel) fun h =>
  let h0 := neg h (eq495 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.1

theorem seed1245 (r : Model) : Yes (asgn r) (seeds 1245) :=
  moveClause r 1245 (sparseMask 0x19a03db) (by decide +kernel) fun h =>
  let h0 := neg h (eq495 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2

theorem seed1246 (r : Model) : Yes (asgn r) (seeds 1246) :=
  moveClause r 1246 (sparseMask 0x97019903dc) (by decide +kernel) fun h =>
  let h0 := pos h (eq495 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq206 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1247 (r : Model) : Yes (asgn r) (seeds 1247) :=
  moveClause r 1247 (sparseMask 0xa003dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq496 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.1

theorem seed1248 (r : Model) : Yes (asgn r) (seeds 1248) :=
  moveClause r 1248 (sparseMask 0x1b803dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq496 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2

theorem seed1249 (r : Model) : Yes (asgn r) (seeds 1249) :=
  moveClause r 1249 (sparseMask 0x9f01b703de) (by decide +kernel) fun h =>
  let h0 := pos h (eq496 r) rfl
  let h1 := neg h (eq81 r) rfl
  let h2 := neg h (eq221 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1250 (r : Model) : Yes (asgn r) (seeds 1250) :=
  moveClause r 1250 (sparseMask 0x3dd03df) (by decide +kernel) fun h =>
  let h0 := neg h (eq497 r) rfl
  let h1 := neg h (eq496 r) rfl
  h0.1 h1

theorem seed1251 (r : Model) : Yes (asgn r) (seeds 1251) :=
  moveClause r 1251 (sparseMask 0x3db03df) (by decide +kernel) fun h =>
  let h0 := neg h (eq497 r) rfl
  let h1 := neg h (eq495 r) rfl
  h0.2.1 h1

theorem seed1252 (r : Model) : Yes (asgn r) (seeds 1252) :=
  moveClause r 1252 (sparseMask 0x3d903df) (by decide +kernel) fun h =>
  let h0 := neg h (eq497 r) rfl
  let h1 := neg h (eq494 r) rfl
  h0.2.2.1 h1

theorem seed1253 (r : Model) : Yes (asgn r) (seeds 1253) :=
  moveClause r 1253 (sparseMask 0x3d703df) (by decide +kernel) fun h =>
  let h0 := neg h (eq497 r) rfl
  let h1 := neg h (eq493 r) rfl
  h0.2.2.2.1 h1

theorem seed1254 (r : Model) : Yes (asgn r) (seeds 1254) :=
  moveClause r 1254 (sparseMask 0x3d503df) (by decide +kernel) fun h =>
  let h0 := neg h (eq497 r) rfl
  let h1 := neg h (eq492 r) rfl
  h0.2.2.2.2 h1

theorem seed1255 (r : Model) : Yes (asgn r) (seeds 1255) :=
  moveClause r 1255 (sparseMask 0x3d603d803da03dc03de03e0) (by decide +kernel) fun h =>
  let h0 := pos h (eq497 r) rfl
  let h1 := pos h (eq496 r) rfl
  let h2 := pos h (eq495 r) rfl
  let h3 := pos h (eq494 r) rfl
  let h4 := pos h (eq493 r) rfl
  let h5 := pos h (eq492 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed1256 (r : Model) : Yes (asgn r) (seeds 1256) :=
  moveClause r 1256 (sparseMask 0x30903e0) (by decide +kernel) fun h =>
  let h0 := neg h (eq390 r) rfl
  let h1 := pos h (eq497 r) rfl
  h1 ⟨(fun x : q496 r => r.q.forward 2 9 10 h0 x.1 (swap r 9 10 x.2)),(fun x : q495 r => r.q.forward 2 9 8 h0 x.1 x.2),(fun x : q494 r => r.q.forward 2 9 7 h0 x.1 x.2),(fun x : q493 r => r.q.forward 2 9 6 h0 x.1 x.2),(fun x : q492 r => r.q.forward 2 9 5 h0 x.1 x.2)⟩

theorem seed1257 (r : Model) : Yes (asgn r) (seeds 1257) :=
  moveClause r 1257 (sparseMask 0x1be03e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq498 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.1

theorem seed1258 (r : Model) : Yes (asgn r) (seeds 1258) :=
  moveClause r 1258 (sparseMask 0x31203e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq498 r) rfl
  let h1 := pos h (eq394 r) rfl
  h1 h0.2

theorem seed1259 (r : Model) : Yes (asgn r) (seeds 1259) :=
  moveClause r 1259 (sparseMask 0x1bd031103e2) (by decide +kernel) fun h =>
  let h0 := pos h (eq498 r) rfl
  let h1 := neg h (eq224 r) rfl
  let h2 := neg h (eq394 r) rfl
  h0 ⟨h1,h2⟩

end ElevenFiveSAT
