import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed8100 (r : Model) : Yes (asgn r) (seeds 8100) :=
  moveClause r 8100 (sparseMask 0x16613eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2597 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.2

theorem seed8104 (r : Model) : Yes (asgn r) (seeds 8104) :=
  moveClause r 8104 (sparseMask 0x19d13ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq2598 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed8105 (r : Model) : Yes (asgn r) (seeds 8105) :=
  moveClause r 8105 (sparseMask 0xb813ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq2598 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.1

theorem seed8106 (r : Model) : Yes (asgn r) (seeds 8106) :=
  moveClause r 8106 (sparseMask 0x18413ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq2598 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed8107 (r : Model) : Yes (asgn r) (seeds 8107) :=
  moveClause r 8107 (sparseMask 0xbc13ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq2599 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.1

theorem seed8108 (r : Model) : Yes (asgn r) (seeds 8108) :=
  moveClause r 8108 (sparseMask 0x18813ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq2599 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed8112 (r : Model) : Yes (asgn r) (seeds 8112) :=
  moveClause r 8112 (sparseMask 0x1b713f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2600 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed8113 (r : Model) : Yes (asgn r) (seeds 8113) :=
  moveClause r 8113 (sparseMask 0x1a413f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2600 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed8119 (r : Model) : Yes (asgn r) (seeds 8119) :=
  moveClause r 8119 (sparseMask 0x100e30247) (by decide +kernel) fun h =>
  let h0 := neg h (eq115 r) rfl
  let h1 := neg h (eq2 r) rfl
  let h2 := neg h (eq293 r) rfl
  r.q.triangle 4 0 1 h0 h1 h2

theorem seed8121 (r : Model) : Yes (asgn r) (seeds 8121) :=
  moveClause r 8121 (sparseMask 0x2e13f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2601 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed8122 (r : Model) : Yes (asgn r) (seeds 8122) :=
  moveClause r 8122 (sparseMask 0xe613f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2601 r) rfl
  let h1 := pos h (eq116 r) rfl
  h1 h0.2.2

theorem seed8123 (r : Model) : Yes (asgn r) (seeds 8123) :=
  moveClause r 8123 (sparseMask 0x3813f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2602 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed8124 (r : Model) : Yes (asgn r) (seeds 8124) :=
  moveClause r 8124 (sparseMask 0xea13f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2602 r) rfl
  let h1 := pos h (eq118 r) rfl
  h1 h0.2.2

theorem seed8125 (r : Model) : Yes (asgn r) (seeds 8125) :=
  moveClause r 8125 (sparseMask 0x4313f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2603 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.1 h1

theorem seed8126 (r : Model) : Yes (asgn r) (seeds 8126) :=
  moveClause r 8126 (sparseMask 0x4213f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2603 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed8127 (r : Model) : Yes (asgn r) (seeds 8127) :=
  moveClause r 8127 (sparseMask 0xee13f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2603 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2.2

theorem seed8128 (r : Model) : Yes (asgn r) (seeds 8128) :=
  moveClause r 8128 (sparseMask 0x4d13f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2604 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed8129 (r : Model) : Yes (asgn r) (seeds 8129) :=
  moveClause r 8129 (sparseMask 0x4c13f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2604 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed8130 (r : Model) : Yes (asgn r) (seeds 8130) :=
  moveClause r 8130 (sparseMask 0xf213f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2604 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.2

theorem seed8131 (r : Model) : Yes (asgn r) (seeds 8131) :=
  moveClause r 8131 (sparseMask 0x5713fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2605 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

theorem seed8132 (r : Model) : Yes (asgn r) (seeds 8132) :=
  moveClause r 8132 (sparseMask 0x5613fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2605 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed8133 (r : Model) : Yes (asgn r) (seeds 8133) :=
  moveClause r 8133 (sparseMask 0xf613fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2605 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.2

theorem seed8134 (r : Model) : Yes (asgn r) (seeds 8134) :=
  moveClause r 8134 (sparseMask 0x6113fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2606 r) rfl
  let h1 := neg h (eq50 r) rfl
  h0.1 h1

theorem seed8135 (r : Model) : Yes (asgn r) (seeds 8135) :=
  moveClause r 8135 (sparseMask 0x6013fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2606 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed8136 (r : Model) : Yes (asgn r) (seeds 8136) :=
  moveClause r 8136 (sparseMask 0xfa13fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2606 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.2

theorem seed8139 (r : Model) : Yes (asgn r) (seeds 8139) :=
  moveClause r 8139 (sparseMask 0x2f13ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq2607 r) rfl
  let h1 := neg h (eq25 r) rfl
  h0.1 h1

theorem seed8140 (r : Model) : Yes (asgn r) (seeds 8140) :=
  moveClause r 8140 (sparseMask 0x8c13ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq2607 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed8141 (r : Model) : Yes (asgn r) (seeds 8141) :=
  moveClause r 8141 (sparseMask 0xe613ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq2607 r) rfl
  let h1 := pos h (eq116 r) rfl
  h1 h0.2.2

theorem seed8142 (r : Model) : Yes (asgn r) (seeds 8142) :=
  moveClause r 8142 (sparseMask 0x901401) (by decide +kernel) fun h =>
  let h0 := neg h (eq2608 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed8143 (r : Model) : Yes (asgn r) (seeds 8143) :=
  moveClause r 8143 (sparseMask 0xea1401) (by decide +kernel) fun h =>
  let h0 := neg h (eq2608 r) rfl
  let h1 := pos h (eq118 r) rfl
  h1 h0.2.2

theorem seed8144 (r : Model) : Yes (asgn r) (seeds 8144) :=
  moveClause r 8144 (sparseMask 0x431403) (by decide +kernel) fun h =>
  let h0 := neg h (eq2609 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.1 h1

theorem seed8145 (r : Model) : Yes (asgn r) (seeds 8145) :=
  moveClause r 8145 (sparseMask 0x941403) (by decide +kernel) fun h =>
  let h0 := neg h (eq2609 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed8146 (r : Model) : Yes (asgn r) (seeds 8146) :=
  moveClause r 8146 (sparseMask 0xee1403) (by decide +kernel) fun h =>
  let h0 := neg h (eq2609 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2.2

theorem seed8147 (r : Model) : Yes (asgn r) (seeds 8147) :=
  moveClause r 8147 (sparseMask 0x4d1405) (by decide +kernel) fun h =>
  let h0 := neg h (eq2610 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed8148 (r : Model) : Yes (asgn r) (seeds 8148) :=
  moveClause r 8148 (sparseMask 0x981405) (by decide +kernel) fun h =>
  let h0 := neg h (eq2610 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.1

theorem seed8149 (r : Model) : Yes (asgn r) (seeds 8149) :=
  moveClause r 8149 (sparseMask 0xf21405) (by decide +kernel) fun h =>
  let h0 := neg h (eq2610 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.2

theorem seed8150 (r : Model) : Yes (asgn r) (seeds 8150) :=
  moveClause r 8150 (sparseMask 0x571407) (by decide +kernel) fun h =>
  let h0 := neg h (eq2611 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

theorem seed8151 (r : Model) : Yes (asgn r) (seeds 8151) :=
  moveClause r 8151 (sparseMask 0x9c1407) (by decide +kernel) fun h =>
  let h0 := neg h (eq2611 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed8152 (r : Model) : Yes (asgn r) (seeds 8152) :=
  moveClause r 8152 (sparseMask 0xf61407) (by decide +kernel) fun h =>
  let h0 := neg h (eq2611 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.2

theorem seed8153 (r : Model) : Yes (asgn r) (seeds 8153) :=
  moveClause r 8153 (sparseMask 0xa01409) (by decide +kernel) fun h =>
  let h0 := neg h (eq2612 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.1

theorem seed8154 (r : Model) : Yes (asgn r) (seeds 8154) :=
  moveClause r 8154 (sparseMask 0xfa1409) (by decide +kernel) fun h =>
  let h0 := neg h (eq2612 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.2

theorem seed8157 (r : Model) : Yes (asgn r) (seeds 8157) :=
  moveClause r 8157 (sparseMask 0xc6140b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2613 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.1

theorem seed8158 (r : Model) : Yes (asgn r) (seeds 8158) :=
  moveClause r 8158 (sparseMask 0xe6140b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2613 r) rfl
  let h1 := pos h (eq116 r) rfl
  h1 h0.2.2

theorem seed8159 (r : Model) : Yes (asgn r) (seeds 8159) :=
  moveClause r 8159 (sparseMask 0x39140d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2614 r) rfl
  let h1 := neg h (eq30 r) rfl
  h0.1 h1

theorem seed8160 (r : Model) : Yes (asgn r) (seeds 8160) :=
  moveClause r 8160 (sparseMask 0xee140f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2615 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2.2

theorem seed8161 (r : Model) : Yes (asgn r) (seeds 8161) :=
  moveClause r 8161 (sparseMask 0xd21411) (by decide +kernel) fun h =>
  let h0 := neg h (eq2616 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.1

theorem seed8162 (r : Model) : Yes (asgn r) (seeds 8162) :=
  moveClause r 8162 (sparseMask 0xd61413) (by decide +kernel) fun h =>
  let h0 := neg h (eq2617 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.1

theorem seed8163 (r : Model) : Yes (asgn r) (seeds 8163) :=
  moveClause r 8163 (sparseMask 0xda1415) (by decide +kernel) fun h =>
  let h0 := neg h (eq2618 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.1

theorem seed8165 (r : Model) : Yes (asgn r) (seeds 8165) :=
  moveClause r 8165 (sparseMask 0x3100e30581) (by decide +kernel) fun h =>
  let h0 := neg h (eq115 r) rfl
  let h1 := neg h (eq26 r) rfl
  let h2 := neg h (eq706 r) rfl
  r.q.triangle 4 0 5 h0 h1 h2

theorem seed8167 (r : Model) : Yes (asgn r) (seeds 8167) :=
  moveClause r 8167 (sparseMask 0x391417) (by decide +kernel) fun h =>
  let h0 := neg h (eq2619 r) rfl
  let h1 := neg h (eq30 r) rfl
  h0.1 h1

theorem seed8168 (r : Model) : Yes (asgn r) (seeds 8168) :=
  moveClause r 8168 (sparseMask 0xea1417) (by decide +kernel) fun h =>
  let h0 := neg h (eq2619 r) rfl
  let h1 := pos h (eq118 r) rfl
  h1 h0.2.1

theorem seed8169 (r : Model) : Yes (asgn r) (seeds 8169) :=
  moveClause r 8169 (sparseMask 0x1321417) (by decide +kernel) fun h =>
  let h0 := neg h (eq2619 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.2

theorem seed8170 (r : Model) : Yes (asgn r) (seeds 8170) :=
  moveClause r 8170 (sparseMask 0x3a00e901311418) (by decide +kernel) fun h =>
  let h0 := pos h (eq2619 r) rfl
  let h1 := pos h (eq30 r) rfl
  let h2 := neg h (eq118 r) rfl
  let h3 := neg h (eq154 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed8171 (r : Model) : Yes (asgn r) (seeds 8171) :=
  moveClause r 8171 (sparseMask 0x431419) (by decide +kernel) fun h =>
  let h0 := neg h (eq2620 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.1 h1

theorem seed8172 (r : Model) : Yes (asgn r) (seeds 8172) :=
  moveClause r 8172 (sparseMask 0xee1419) (by decide +kernel) fun h =>
  let h0 := neg h (eq2620 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2.1

theorem seed8173 (r : Model) : Yes (asgn r) (seeds 8173) :=
  moveClause r 8173 (sparseMask 0x1361419) (by decide +kernel) fun h =>
  let h0 := neg h (eq2620 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.2

theorem seed8174 (r : Model) : Yes (asgn r) (seeds 8174) :=
  moveClause r 8174 (sparseMask 0x4d141b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2621 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed8175 (r : Model) : Yes (asgn r) (seeds 8175) :=
  moveClause r 8175 (sparseMask 0xf2141b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2621 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.1

theorem seed8176 (r : Model) : Yes (asgn r) (seeds 8176) :=
  moveClause r 8176 (sparseMask 0x13a141b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2621 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.2

theorem seed8177 (r : Model) : Yes (asgn r) (seeds 8177) :=
  moveClause r 8177 (sparseMask 0xf6141d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2622 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.1

theorem seed8178 (r : Model) : Yes (asgn r) (seeds 8178) :=
  moveClause r 8178 (sparseMask 0x13e141d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2622 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.2

theorem seed8179 (r : Model) : Yes (asgn r) (seeds 8179) :=
  moveClause r 8179 (sparseMask 0xfa141f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2623 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.1

theorem seed8180 (r : Model) : Yes (asgn r) (seeds 8180) :=
  moveClause r 8180 (sparseMask 0x142141f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2623 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.2

theorem seed8183 (r : Model) : Yes (asgn r) (seeds 8183) :=
  moveClause r 8183 (sparseMask 0x431421) (by decide +kernel) fun h =>
  let h0 := neg h (eq2624 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.1 h1

theorem seed8184 (r : Model) : Yes (asgn r) (seeds 8184) :=
  moveClause r 8184 (sparseMask 0xee1421) (by decide +kernel) fun h =>
  let h0 := neg h (eq2624 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2.1

theorem seed8185 (r : Model) : Yes (asgn r) (seeds 8185) :=
  moveClause r 8185 (sparseMask 0x15e1421) (by decide +kernel) fun h =>
  let h0 := neg h (eq2624 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.2

theorem seed8186 (r : Model) : Yes (asgn r) (seeds 8186) :=
  moveClause r 8186 (sparseMask 0x4d1423) (by decide +kernel) fun h =>
  let h0 := neg h (eq2625 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed8187 (r : Model) : Yes (asgn r) (seeds 8187) :=
  moveClause r 8187 (sparseMask 0xf21423) (by decide +kernel) fun h =>
  let h0 := neg h (eq2625 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.1

theorem seed8188 (r : Model) : Yes (asgn r) (seeds 8188) :=
  moveClause r 8188 (sparseMask 0x1621423) (by decide +kernel) fun h =>
  let h0 := neg h (eq2625 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.2

theorem seed8189 (r : Model) : Yes (asgn r) (seeds 8189) :=
  moveClause r 8189 (sparseMask 0x571425) (by decide +kernel) fun h =>
  let h0 := neg h (eq2626 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

theorem seed8190 (r : Model) : Yes (asgn r) (seeds 8190) :=
  moveClause r 8190 (sparseMask 0xf61425) (by decide +kernel) fun h =>
  let h0 := neg h (eq2626 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.1

theorem seed8191 (r : Model) : Yes (asgn r) (seeds 8191) :=
  moveClause r 8191 (sparseMask 0x1661425) (by decide +kernel) fun h =>
  let h0 := neg h (eq2626 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.2

theorem seed8192 (r : Model) : Yes (asgn r) (seeds 8192) :=
  moveClause r 8192 (sparseMask 0xfa1427) (by decide +kernel) fun h =>
  let h0 := neg h (eq2627 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.1

theorem seed8193 (r : Model) : Yes (asgn r) (seeds 8193) :=
  moveClause r 8193 (sparseMask 0x16a1427) (by decide +kernel) fun h =>
  let h0 := neg h (eq2627 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.2

theorem seed8194 (r : Model) : Yes (asgn r) (seeds 8194) :=
  moveClause r 8194 (sparseMask 0x6200f901691428) (by decide +kernel) fun h =>
  let h0 := pos h (eq2627 r) rfl
  let h1 := pos h (eq50 r) rfl
  let h2 := neg h (eq126 r) rfl
  let h3 := neg h (eq182 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed8197 (r : Model) : Yes (asgn r) (seeds 8197) :=
  moveClause r 8197 (sparseMask 0x4d1429) (by decide +kernel) fun h =>
  let h0 := neg h (eq2628 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed8198 (r : Model) : Yes (asgn r) (seeds 8198) :=
  moveClause r 8198 (sparseMask 0xf21429) (by decide +kernel) fun h =>
  let h0 := neg h (eq2628 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.1

theorem seed8199 (r : Model) : Yes (asgn r) (seeds 8199) :=
  moveClause r 8199 (sparseMask 0x1841429) (by decide +kernel) fun h =>
  let h0 := neg h (eq2628 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed8200 (r : Model) : Yes (asgn r) (seeds 8200) :=
  moveClause r 8200 (sparseMask 0x57142b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2629 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

theorem seed8201 (r : Model) : Yes (asgn r) (seeds 8201) :=
  moveClause r 8201 (sparseMask 0xf6142b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2629 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.1

theorem seed8202 (r : Model) : Yes (asgn r) (seeds 8202) :=
  moveClause r 8202 (sparseMask 0x188142b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2629 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed8203 (r : Model) : Yes (asgn r) (seeds 8203) :=
  moveClause r 8203 (sparseMask 0xfa142d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2630 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.1

theorem seed8204 (r : Model) : Yes (asgn r) (seeds 8204) :=
  moveClause r 8204 (sparseMask 0x18c142d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2630 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed8205 (r : Model) : Yes (asgn r) (seeds 8205) :=
  moveClause r 8205 (sparseMask 0x6200f9018b142e) (by decide +kernel) fun h =>
  let h0 := pos h (eq2630 r) rfl
  let h1 := pos h (eq50 r) rfl
  let h2 := neg h (eq126 r) rfl
  let h3 := neg h (eq199 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed8208 (r : Model) : Yes (asgn r) (seeds 8208) :=
  moveClause r 8208 (sparseMask 0x57142f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2631 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

theorem seed8209 (r : Model) : Yes (asgn r) (seeds 8209) :=
  moveClause r 8209 (sparseMask 0xf6142f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2631 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.1

theorem seed8210 (r : Model) : Yes (asgn r) (seeds 8210) :=
  moveClause r 8210 (sparseMask 0x1a4142f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2631 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed8211 (r : Model) : Yes (asgn r) (seeds 8211) :=
  moveClause r 8211 (sparseMask 0xfa1431) (by decide +kernel) fun h =>
  let h0 := neg h (eq2632 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.1

theorem seed8212 (r : Model) : Yes (asgn r) (seeds 8212) :=
  moveClause r 8212 (sparseMask 0x1a81431) (by decide +kernel) fun h =>
  let h0 := neg h (eq2632 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed8215 (r : Model) : Yes (asgn r) (seeds 8215) :=
  moveClause r 8215 (sparseMask 0x611433) (by decide +kernel) fun h =>
  let h0 := neg h (eq2633 r) rfl
  let h1 := neg h (eq50 r) rfl
  h0.1 h1

theorem seed8216 (r : Model) : Yes (asgn r) (seeds 8216) :=
  moveClause r 8216 (sparseMask 0xfa1433) (by decide +kernel) fun h =>
  let h0 := neg h (eq2633 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.1

theorem seed8217 (r : Model) : Yes (asgn r) (seeds 8217) :=
  moveClause r 8217 (sparseMask 0x1be1433) (by decide +kernel) fun h =>
  let h0 := neg h (eq2633 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed8222 (r : Model) : Yes (asgn r) (seeds 8222) :=
  moveClause r 8222 (sparseMask 0x81435) (by decide +kernel) fun h =>
  let h0 := neg h (eq2634 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed8223 (r : Model) : Yes (asgn r) (seeds 8223) :=
  moveClause r 8223 (sparseMask 0xe61435) (by decide +kernel) fun h =>
  let h0 := neg h (eq2634 r) rfl
  let h1 := pos h (eq116 r) rfl
  h1 h0.2.2

theorem seed8224 (r : Model) : Yes (asgn r) (seeds 8224) :=
  moveClause r 8224 (sparseMask 0xe1437) (by decide +kernel) fun h =>
  let h0 := neg h (eq2635 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed8225 (r : Model) : Yes (asgn r) (seeds 8225) :=
  moveClause r 8225 (sparseMask 0xea1437) (by decide +kernel) fun h =>
  let h0 := neg h (eq2635 r) rfl
  let h1 := pos h (eq118 r) rfl
  h1 h0.2.2

theorem seed8226 (r : Model) : Yes (asgn r) (seeds 8226) :=
  moveClause r 8226 (sparseMask 0x141439) (by decide +kernel) fun h =>
  let h0 := neg h (eq2636 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed8227 (r : Model) : Yes (asgn r) (seeds 8227) :=
  moveClause r 8227 (sparseMask 0xee1439) (by decide +kernel) fun h =>
  let h0 := neg h (eq2636 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2.2

theorem seed8228 (r : Model) : Yes (asgn r) (seeds 8228) :=
  moveClause r 8228 (sparseMask 0x1b143b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2637 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed8229 (r : Model) : Yes (asgn r) (seeds 8229) :=
  moveClause r 8229 (sparseMask 0x1a143b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2637 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed8230 (r : Model) : Yes (asgn r) (seeds 8230) :=
  moveClause r 8230 (sparseMask 0xf2143b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2637 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.2

theorem seed8231 (r : Model) : Yes (asgn r) (seeds 8231) :=
  moveClause r 8231 (sparseMask 0x21143d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2638 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.1 h1

theorem seed8232 (r : Model) : Yes (asgn r) (seeds 8232) :=
  moveClause r 8232 (sparseMask 0x20143d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2638 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed8233 (r : Model) : Yes (asgn r) (seeds 8233) :=
  moveClause r 8233 (sparseMask 0xf6143d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2638 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.2

theorem seed8234 (r : Model) : Yes (asgn r) (seeds 8234) :=
  moveClause r 8234 (sparseMask 0x27143f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2639 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed8235 (r : Model) : Yes (asgn r) (seeds 8235) :=
  moveClause r 8235 (sparseMask 0x26143f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2639 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.2.1

theorem seed8236 (r : Model) : Yes (asgn r) (seeds 8236) :=
  moveClause r 8236 (sparseMask 0xfa143f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2639 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.2

theorem seed8237 (r : Model) : Yes (asgn r) (seeds 8237) :=
  moveClause r 8237 (sparseMask 0x25002800f91440) (by decide +kernel) fun h =>
  let h0 := pos h (eq2639 r) rfl
  let h1 := pos h (eq21 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq126 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed8240 (r : Model) : Yes (asgn r) (seeds 8240) :=
  moveClause r 8240 (sparseMask 0x91441) (by decide +kernel) fun h =>
  let h0 := neg h (eq2640 r) rfl
  let h1 := neg h (eq6 r) rfl
  h0.1 h1

theorem seed8241 (r : Model) : Yes (asgn r) (seeds 8241) :=
  moveClause r 8241 (sparseMask 0x8c1441) (by decide +kernel) fun h =>
  let h0 := neg h (eq2640 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed8242 (r : Model) : Yes (asgn r) (seeds 8242) :=
  moveClause r 8242 (sparseMask 0xe61441) (by decide +kernel) fun h =>
  let h0 := neg h (eq2640 r) rfl
  let h1 := pos h (eq116 r) rfl
  h1 h0.2.2

theorem seed8243 (r : Model) : Yes (asgn r) (seeds 8243) :=
  moveClause r 8243 (sparseMask 0xf1443) (by decide +kernel) fun h =>
  let h0 := neg h (eq2641 r) rfl
  let h1 := neg h (eq9 r) rfl
  h0.1 h1

theorem seed8244 (r : Model) : Yes (asgn r) (seeds 8244) :=
  moveClause r 8244 (sparseMask 0x901443) (by decide +kernel) fun h =>
  let h0 := neg h (eq2641 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed8245 (r : Model) : Yes (asgn r) (seeds 8245) :=
  moveClause r 8245 (sparseMask 0xea1443) (by decide +kernel) fun h =>
  let h0 := neg h (eq2641 r) rfl
  let h1 := pos h (eq118 r) rfl
  h1 h0.2.2

theorem seed8246 (r : Model) : Yes (asgn r) (seeds 8246) :=
  moveClause r 8246 (sparseMask 0x151445) (by decide +kernel) fun h =>
  let h0 := neg h (eq2642 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.1 h1

theorem seed8247 (r : Model) : Yes (asgn r) (seeds 8247) :=
  moveClause r 8247 (sparseMask 0x941445) (by decide +kernel) fun h =>
  let h0 := neg h (eq2642 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed8248 (r : Model) : Yes (asgn r) (seeds 8248) :=
  moveClause r 8248 (sparseMask 0xee1445) (by decide +kernel) fun h =>
  let h0 := neg h (eq2642 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2.2

theorem seed8249 (r : Model) : Yes (asgn r) (seeds 8249) :=
  moveClause r 8249 (sparseMask 0x981447) (by decide +kernel) fun h =>
  let h0 := neg h (eq2643 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.1

theorem seed8250 (r : Model) : Yes (asgn r) (seeds 8250) :=
  moveClause r 8250 (sparseMask 0xf21447) (by decide +kernel) fun h =>
  let h0 := neg h (eq2643 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.2

theorem seed8251 (r : Model) : Yes (asgn r) (seeds 8251) :=
  moveClause r 8251 (sparseMask 0x9c1449) (by decide +kernel) fun h =>
  let h0 := neg h (eq2644 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed8252 (r : Model) : Yes (asgn r) (seeds 8252) :=
  moveClause r 8252 (sparseMask 0xf61449) (by decide +kernel) fun h =>
  let h0 := neg h (eq2644 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.2

theorem seed8253 (r : Model) : Yes (asgn r) (seeds 8253) :=
  moveClause r 8253 (sparseMask 0x27144b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2645 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed8254 (r : Model) : Yes (asgn r) (seeds 8254) :=
  moveClause r 8254 (sparseMask 0xa0144b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2645 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.1

theorem seed8255 (r : Model) : Yes (asgn r) (seeds 8255) :=
  moveClause r 8255 (sparseMask 0xfa144b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2645 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.2

theorem seed8257 (r : Model) : Yes (asgn r) (seeds 8257) :=
  moveClause r 8257 (sparseMask 0x225024b045d) (by decide +kernel) fun h =>
  let h0 := neg h (eq295 r) rfl
  let h1 := neg h (eq276 r) rfl
  let h2 := neg h (eq560 r) rfl
  r.q.triangle 4 1 3 h0 h1 h2

theorem seed8259 (r : Model) : Yes (asgn r) (seeds 8259) :=
  moveClause r 8259 (sparseMask 0xc6144d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2646 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.1

theorem seed8260 (r : Model) : Yes (asgn r) (seeds 8260) :=
  moveClause r 8260 (sparseMask 0xe6144d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2646 r) rfl
  let h1 := pos h (eq116 r) rfl
  h1 h0.2.2

theorem seed8261 (r : Model) : Yes (asgn r) (seeds 8261) :=
  moveClause r 8261 (sparseMask 0xca144f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2647 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.1

theorem seed8262 (r : Model) : Yes (asgn r) (seeds 8262) :=
  moveClause r 8262 (sparseMask 0xea144f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2647 r) rfl
  let h1 := pos h (eq118 r) rfl
  h1 h0.2.2

theorem seed8263 (r : Model) : Yes (asgn r) (seeds 8263) :=
  moveClause r 8263 (sparseMask 0x151451) (by decide +kernel) fun h =>
  let h0 := neg h (eq2648 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.1 h1

theorem seed8264 (r : Model) : Yes (asgn r) (seeds 8264) :=
  moveClause r 8264 (sparseMask 0xce1451) (by decide +kernel) fun h =>
  let h0 := neg h (eq2648 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.1

theorem seed8265 (r : Model) : Yes (asgn r) (seeds 8265) :=
  moveClause r 8265 (sparseMask 0xee1451) (by decide +kernel) fun h =>
  let h0 := neg h (eq2648 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2.2

theorem seed8266 (r : Model) : Yes (asgn r) (seeds 8266) :=
  moveClause r 8266 (sparseMask 0xd21453) (by decide +kernel) fun h =>
  let h0 := neg h (eq2649 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.1

theorem seed8267 (r : Model) : Yes (asgn r) (seeds 8267) :=
  moveClause r 8267 (sparseMask 0xf21453) (by decide +kernel) fun h =>
  let h0 := neg h (eq2649 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.2

theorem seed8268 (r : Model) : Yes (asgn r) (seeds 8268) :=
  moveClause r 8268 (sparseMask 0x211455) (by decide +kernel) fun h =>
  let h0 := neg h (eq2650 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.1 h1

theorem seed8269 (r : Model) : Yes (asgn r) (seeds 8269) :=
  moveClause r 8269 (sparseMask 0xd61455) (by decide +kernel) fun h =>
  let h0 := neg h (eq2650 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.1

theorem seed8270 (r : Model) : Yes (asgn r) (seeds 8270) :=
  moveClause r 8270 (sparseMask 0xf61455) (by decide +kernel) fun h =>
  let h0 := neg h (eq2650 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.2

theorem seed8271 (r : Model) : Yes (asgn r) (seeds 8271) :=
  moveClause r 8271 (sparseMask 0x271457) (by decide +kernel) fun h =>
  let h0 := neg h (eq2651 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed8272 (r : Model) : Yes (asgn r) (seeds 8272) :=
  moveClause r 8272 (sparseMask 0xda1457) (by decide +kernel) fun h =>
  let h0 := neg h (eq2651 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.1

theorem seed8273 (r : Model) : Yes (asgn r) (seeds 8273) :=
  moveClause r 8273 (sparseMask 0xfa1457) (by decide +kernel) fun h =>
  let h0 := neg h (eq2651 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.2

theorem seed8275 (r : Model) : Yes (asgn r) (seeds 8275) :=
  moveClause r 8275 (sparseMask 0x1dd024b0581) (by decide +kernel) fun h =>
  let h0 := neg h (eq295 r) rfl
  let h1 := neg h (eq240 r) rfl
  let h2 := neg h (eq706 r) rfl
  r.q.triangle 4 1 5 h0 h1 h2

theorem seed8277 (r : Model) : Yes (asgn r) (seeds 8277) :=
  moveClause r 8277 (sparseMask 0xf1459) (by decide +kernel) fun h =>
  let h0 := neg h (eq2652 r) rfl
  let h1 := neg h (eq9 r) rfl
  h0.1 h1

theorem seed8278 (r : Model) : Yes (asgn r) (seeds 8278) :=
  moveClause r 8278 (sparseMask 0xea1459) (by decide +kernel) fun h =>
  let h0 := neg h (eq2652 r) rfl
  let h1 := pos h (eq118 r) rfl
  h1 h0.2.1

theorem seed8279 (r : Model) : Yes (asgn r) (seeds 8279) :=
  moveClause r 8279 (sparseMask 0x1321459) (by decide +kernel) fun h =>
  let h0 := neg h (eq2652 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.2

end ElevenFiveSAT
