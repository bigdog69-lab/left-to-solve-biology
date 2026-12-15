import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed9180 (r : Model) : Yes (asgn r) (seeds 9180) :=
  moveClause r 9180 (sparseMask 0x8b0337047f) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq577 r) rfl
  let h2 := neg h (eq413 r) rfl
  r.q.route 5 2 3 h0 h1 h2

theorem seed9182 (r : Model) : Yes (asgn r) (seeds 9182) :=
  moveClause r 9182 (sparseMask 0x751697) (by decide +kernel) fun h =>
  let h0 := neg h (eq2983 r) rfl
  let h1 := neg h (eq60 r) rfl
  h0.1 h1

theorem seed9183 (r : Model) : Yes (asgn r) (seeds 9183) :=
  moveClause r 9183 (sparseMask 0xca1697) (by decide +kernel) fun h =>
  let h0 := neg h (eq2983 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.1

theorem seed9184 (r : Model) : Yes (asgn r) (seeds 9184) :=
  moveClause r 9184 (sparseMask 0x11c1697) (by decide +kernel) fun h =>
  let h0 := neg h (eq2983 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2.2

theorem seed9185 (r : Model) : Yes (asgn r) (seeds 9185) :=
  moveClause r 9185 (sparseMask 0x791699) (by decide +kernel) fun h =>
  let h0 := neg h (eq2984 r) rfl
  let h1 := neg h (eq62 r) rfl
  h0.1 h1

theorem seed9186 (r : Model) : Yes (asgn r) (seeds 9186) :=
  moveClause r 9186 (sparseMask 0xce1699) (by decide +kernel) fun h =>
  let h0 := neg h (eq2984 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.1

theorem seed9187 (r : Model) : Yes (asgn r) (seeds 9187) :=
  moveClause r 9187 (sparseMask 0x1201699) (by decide +kernel) fun h =>
  let h0 := neg h (eq2984 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed9188 (r : Model) : Yes (asgn r) (seeds 9188) :=
  moveClause r 9188 (sparseMask 0x7d169b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2985 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed9189 (r : Model) : Yes (asgn r) (seeds 9189) :=
  moveClause r 9189 (sparseMask 0xd2169b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2985 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.1

theorem seed9190 (r : Model) : Yes (asgn r) (seeds 9190) :=
  moveClause r 9190 (sparseMask 0x124169b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2985 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed9191 (r : Model) : Yes (asgn r) (seeds 9191) :=
  moveClause r 9191 (sparseMask 0x81169d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2986 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed9192 (r : Model) : Yes (asgn r) (seeds 9192) :=
  moveClause r 9192 (sparseMask 0xd6169d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2986 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.1

theorem seed9193 (r : Model) : Yes (asgn r) (seeds 9193) :=
  moveClause r 9193 (sparseMask 0x128169d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2986 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed9194 (r : Model) : Yes (asgn r) (seeds 9194) :=
  moveClause r 9194 (sparseMask 0x85169f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2987 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed9195 (r : Model) : Yes (asgn r) (seeds 9195) :=
  moveClause r 9195 (sparseMask 0xda169f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2987 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.1

theorem seed9196 (r : Model) : Yes (asgn r) (seeds 9196) :=
  moveClause r 9196 (sparseMask 0x12c169f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2987 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed9198 (r : Model) : Yes (asgn r) (seeds 9198) :=
  moveClause r 9198 (sparseMask 0x8b00e50358) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq116 r) rfl
  let h2 := pos h (eq429 r) rfl
  h2 ((r.q.mono 5 2 4 h0 (swap r 4 5 h1)))

theorem seed9199 (r : Model) : Yes (asgn r) (seeds 9199) :=
  moveClause r 9199 (sparseMask 0x8b03590581) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq706 r) rfl
  let h2 := neg h (eq430 r) rfl
  r.q.route 5 2 4 h0 h1 h2

theorem seed9201 (r : Model) : Yes (asgn r) (seeds 9201) :=
  moveClause r 9201 (sparseMask 0x76008b011b) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq143 r) rfl
  let h2 := pos h (eq60 r) rfl
  h2 ((r.q.mono 5 2 6 h0 h1))

theorem seed9202 (r : Model) : Yes (asgn r) (seeds 9202) :=
  moveClause r 9202 (sparseMask 0x8b03910607) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq773 r) rfl
  let h2 := neg h (eq458 r) rfl
  r.q.route 5 2 6 h0 h1 h2

theorem seed9204 (r : Model) : Yes (asgn r) (seeds 9204) :=
  moveClause r 9204 (sparseMask 0x7916a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2993 r) rfl
  let h1 := neg h (eq62 r) rfl
  h0.1 h1

theorem seed9205 (r : Model) : Yes (asgn r) (seeds 9205) :=
  moveClause r 9205 (sparseMask 0x12016a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2993 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.1

theorem seed9206 (r : Model) : Yes (asgn r) (seeds 9206) :=
  moveClause r 9206 (sparseMask 0x15e16a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2993 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.2

theorem seed9207 (r : Model) : Yes (asgn r) (seeds 9207) :=
  moveClause r 9207 (sparseMask 0x12416a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2994 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.1

theorem seed9208 (r : Model) : Yes (asgn r) (seeds 9208) :=
  moveClause r 9208 (sparseMask 0x16216a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2994 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.2

theorem seed9209 (r : Model) : Yes (asgn r) (seeds 9209) :=
  moveClause r 9209 (sparseMask 0x8116a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2995 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed9210 (r : Model) : Yes (asgn r) (seeds 9210) :=
  moveClause r 9210 (sparseMask 0x12816a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2995 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.1

theorem seed9211 (r : Model) : Yes (asgn r) (seeds 9211) :=
  moveClause r 9211 (sparseMask 0x16616a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2995 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.2

theorem seed9212 (r : Model) : Yes (asgn r) (seeds 9212) :=
  moveClause r 9212 (sparseMask 0x8516a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2996 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed9213 (r : Model) : Yes (asgn r) (seeds 9213) :=
  moveClause r 9213 (sparseMask 0x12c16a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2996 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.1

theorem seed9214 (r : Model) : Yes (asgn r) (seeds 9214) :=
  moveClause r 9214 (sparseMask 0x16a16a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2996 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.2

theorem seed9216 (r : Model) : Yes (asgn r) (seeds 9216) :=
  moveClause r 9216 (sparseMask 0x7a008b011f) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq145 r) rfl
  let h2 := pos h (eq62 r) rfl
  h2 ((r.q.mono 5 2 7 h0 h1))

theorem seed9217 (r : Model) : Yes (asgn r) (seeds 9217) :=
  moveClause r 9217 (sparseMask 0x8b03a9060d) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq776 r) rfl
  let h2 := neg h (eq470 r) rfl
  r.q.route 5 2 7 h0 h1 h2

theorem seed9218 (r : Model) : Yes (asgn r) (seeds 9218) :=
  moveClause r 9218 (sparseMask 0x2fd0377069d) (by decide +kernel) fun h =>
  let h0 := neg h (eq445 r) rfl
  let h1 := neg h (eq384 r) rfl
  let h2 := neg h (eq848 r) rfl
  r.q.triangle 5 2 7 h0 h1 h2

theorem seed9220 (r : Model) : Yes (asgn r) (seeds 9220) :=
  moveClause r 9220 (sparseMask 0x12416a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2997 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.1

theorem seed9221 (r : Model) : Yes (asgn r) (seeds 9221) :=
  moveClause r 9221 (sparseMask 0x18416a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2997 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed9222 (r : Model) : Yes (asgn r) (seeds 9222) :=
  moveClause r 9222 (sparseMask 0x8116ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq2998 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed9223 (r : Model) : Yes (asgn r) (seeds 9223) :=
  moveClause r 9223 (sparseMask 0x12816ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq2998 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.1

theorem seed9224 (r : Model) : Yes (asgn r) (seeds 9224) :=
  moveClause r 9224 (sparseMask 0x18816ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq2998 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed9225 (r : Model) : Yes (asgn r) (seeds 9225) :=
  moveClause r 9225 (sparseMask 0x8516ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq2999 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed9226 (r : Model) : Yes (asgn r) (seeds 9226) :=
  moveClause r 9226 (sparseMask 0x12c16ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq2999 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.1

theorem seed9227 (r : Model) : Yes (asgn r) (seeds 9227) :=
  moveClause r 9227 (sparseMask 0x18c16ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq2999 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed9229 (r : Model) : Yes (asgn r) (seeds 9229) :=
  moveClause r 9229 (sparseMask 0x7e008b0123) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq147 r) rfl
  let h2 := pos h (eq64 r) rfl
  h2 ((r.q.mono 5 2 8 h0 h1))

theorem seed9230 (r : Model) : Yes (asgn r) (seeds 9230) :=
  moveClause r 9230 (sparseMask 0x8b03bf0613) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq779 r) rfl
  let h2 := neg h (eq481 r) rfl
  r.q.route 5 2 8 h0 h1 h2

theorem seed9232 (r : Model) : Yes (asgn r) (seeds 9232) :=
  moveClause r 9232 (sparseMask 0x8116af) (by decide +kernel) fun h =>
  let h0 := neg h (eq3000 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed9233 (r : Model) : Yes (asgn r) (seeds 9233) :=
  moveClause r 9233 (sparseMask 0x12816af) (by decide +kernel) fun h =>
  let h0 := neg h (eq3000 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.1

theorem seed9234 (r : Model) : Yes (asgn r) (seeds 9234) :=
  moveClause r 9234 (sparseMask 0x1a416af) (by decide +kernel) fun h =>
  let h0 := neg h (eq3000 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed9235 (r : Model) : Yes (asgn r) (seeds 9235) :=
  moveClause r 9235 (sparseMask 0x8516b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3001 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed9236 (r : Model) : Yes (asgn r) (seeds 9236) :=
  moveClause r 9236 (sparseMask 0x12c16b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3001 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.1

theorem seed9237 (r : Model) : Yes (asgn r) (seeds 9237) :=
  moveClause r 9237 (sparseMask 0x1a816b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3001 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed9239 (r : Model) : Yes (asgn r) (seeds 9239) :=
  moveClause r 9239 (sparseMask 0x82008b0127) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq149 r) rfl
  let h2 := pos h (eq66 r) rfl
  h2 ((r.q.mono 5 2 9 h0 h1))

theorem seed9240 (r : Model) : Yes (asgn r) (seeds 9240) :=
  moveClause r 9240 (sparseMask 0x8b03d30619) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq782 r) rfl
  let h2 := neg h (eq491 r) rfl
  r.q.route 5 2 9 h0 h1 h2

theorem seed9241 (r : Model) : Yes (asgn r) (seeds 9241) :=
  moveClause r 9241 (sparseMask 0x309037706c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq445 r) rfl
  let h1 := neg h (eq390 r) rfl
  let h2 := neg h (eq867 r) rfl
  r.q.triangle 5 2 9 h0 h1 h2

theorem seed9243 (r : Model) : Yes (asgn r) (seeds 9243) :=
  moveClause r 9243 (sparseMask 0x8516b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3002 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed9244 (r : Model) : Yes (asgn r) (seeds 9244) :=
  moveClause r 9244 (sparseMask 0x12c16b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3002 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.1

theorem seed9245 (r : Model) : Yes (asgn r) (seeds 9245) :=
  moveClause r 9245 (sparseMask 0x1be16b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3002 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed9247 (r : Model) : Yes (asgn r) (seeds 9247) :=
  moveClause r 9247 (sparseMask 0x86008b012b) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq151 r) rfl
  let h2 := pos h (eq68 r) rfl
  h2 ((r.q.mono 5 2 10 h0 h1))

theorem seed9248 (r : Model) : Yes (asgn r) (seeds 9248) :=
  moveClause r 9248 (sparseMask 0x8b03e3061f) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq785 r) rfl
  let h2 := neg h (eq499 r) rfl
  r.q.route 5 2 10 h0 h1 h2

theorem seed9251 (r : Model) : Yes (asgn r) (seeds 9251) :=
  moveClause r 9251 (sparseMask 0x2f00a800c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq25 r) rfl
  let h2 := pos h (eq85 r) rfl
  h2 (swap r 3 0 (r.q.mono 5 3 0 h0 (swap r 0 5 h1)))

theorem seed9252 (r : Model) : Yes (asgn r) (seeds 9252) :=
  moveClause r 9252 (sparseMask 0xa500c50119) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq142 r) rfl
  let h2 := neg h (eq84 r) rfl
  r.q.route 5 3 0 h0 h1 h2

theorem seed9254 (r : Model) : Yes (asgn r) (seeds 9254) :=
  moveClause r 9254 (sparseMask 0xe16b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3003 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed9255 (r : Model) : Yes (asgn r) (seeds 9255) :=
  moveClause r 9255 (sparseMask 0x11c16b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3003 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2.2

theorem seed9256 (r : Model) : Yes (asgn r) (seeds 9256) :=
  moveClause r 9256 (sparseMask 0x1416b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3004 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed9257 (r : Model) : Yes (asgn r) (seeds 9257) :=
  moveClause r 9257 (sparseMask 0x12016b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3004 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed9258 (r : Model) : Yes (asgn r) (seeds 9258) :=
  moveClause r 9258 (sparseMask 0x1a16b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3005 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed9259 (r : Model) : Yes (asgn r) (seeds 9259) :=
  moveClause r 9259 (sparseMask 0x12416b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3005 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed9260 (r : Model) : Yes (asgn r) (seeds 9260) :=
  moveClause r 9260 (sparseMask 0xbb16bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3006 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed9261 (r : Model) : Yes (asgn r) (seeds 9261) :=
  moveClause r 9261 (sparseMask 0x2016bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3006 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed9262 (r : Model) : Yes (asgn r) (seeds 9262) :=
  moveClause r 9262 (sparseMask 0x12816bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3006 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed9263 (r : Model) : Yes (asgn r) (seeds 9263) :=
  moveClause r 9263 (sparseMask 0xbf16bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3007 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed9264 (r : Model) : Yes (asgn r) (seeds 9264) :=
  moveClause r 9264 (sparseMask 0x2616bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3007 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.2.1

theorem seed9265 (r : Model) : Yes (asgn r) (seeds 9265) :=
  moveClause r 9265 (sparseMask 0x12c16bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3007 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed9267 (r : Model) : Yes (asgn r) (seeds 9267) :=
  moveClause r 9267 (sparseMask 0x900c50228) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq6 r) rfl
  let h2 := pos h (eq277 r) rfl
  h2 (swap r 3 1 (r.q.mono 5 3 1 h0 (swap r 1 5 h1)))

theorem seed9268 (r : Model) : Yes (asgn r) (seeds 9268) :=
  moveClause r 9268 (sparseMask 0xc502250269) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq310 r) rfl
  let h2 := neg h (eq276 r) rfl
  r.q.route 5 3 1 h0 h1 h2

theorem seed9270 (r : Model) : Yes (asgn r) (seeds 9270) :=
  moveClause r 9270 (sparseMask 0x3816bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3008 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed9271 (r : Model) : Yes (asgn r) (seeds 9271) :=
  moveClause r 9271 (sparseMask 0x11c16bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3008 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2.2

theorem seed9272 (r : Model) : Yes (asgn r) (seeds 9272) :=
  moveClause r 9272 (sparseMask 0xb316c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3009 r) rfl
  let h1 := neg h (eq91 r) rfl
  h0.1 h1

theorem seed9273 (r : Model) : Yes (asgn r) (seeds 9273) :=
  moveClause r 9273 (sparseMask 0x4216c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3009 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed9274 (r : Model) : Yes (asgn r) (seeds 9274) :=
  moveClause r 9274 (sparseMask 0x12016c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3009 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed9275 (r : Model) : Yes (asgn r) (seeds 9275) :=
  moveClause r 9275 (sparseMask 0xb716c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3010 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed9276 (r : Model) : Yes (asgn r) (seeds 9276) :=
  moveClause r 9276 (sparseMask 0x4c16c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3010 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed9277 (r : Model) : Yes (asgn r) (seeds 9277) :=
  moveClause r 9277 (sparseMask 0x12416c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3010 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed9278 (r : Model) : Yes (asgn r) (seeds 9278) :=
  moveClause r 9278 (sparseMask 0xbb16c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3011 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed9279 (r : Model) : Yes (asgn r) (seeds 9279) :=
  moveClause r 9279 (sparseMask 0x5616c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3011 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed9280 (r : Model) : Yes (asgn r) (seeds 9280) :=
  moveClause r 9280 (sparseMask 0x12816c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3011 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed9281 (r : Model) : Yes (asgn r) (seeds 9281) :=
  moveClause r 9281 (sparseMask 0xbf16c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3012 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed9282 (r : Model) : Yes (asgn r) (seeds 9282) :=
  moveClause r 9282 (sparseMask 0x6016c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3012 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed9283 (r : Model) : Yes (asgn r) (seeds 9283) :=
  moveClause r 9283 (sparseMask 0x12c16c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3012 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed9285 (r : Model) : Yes (asgn r) (seeds 9285) :=
  moveClause r 9285 (sparseMask 0x7100c50336) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq58 r) rfl
  let h2 := pos h (eq412 r) rfl
  h2 (swap r 3 2 (r.q.mono 5 3 2 h0 (swap r 2 5 h1)))

theorem seed9286 (r : Model) : Yes (asgn r) (seeds 9286) :=
  moveClause r 9286 (sparseMask 0xc503330377) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq445 r) rfl
  let h2 := neg h (eq411 r) rfl
  r.q.route 5 3 2 h0 h1 h2

theorem seed9288 (r : Model) : Yes (asgn r) (seeds 9288) :=
  moveClause r 9288 (sparseMask 0x9016c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3013 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed9289 (r : Model) : Yes (asgn r) (seeds 9289) :=
  moveClause r 9289 (sparseMask 0xb316cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3014 r) rfl
  let h1 := neg h (eq91 r) rfl
  h0.1 h1

theorem seed9290 (r : Model) : Yes (asgn r) (seeds 9290) :=
  moveClause r 9290 (sparseMask 0x9416cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3014 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed9291 (r : Model) : Yes (asgn r) (seeds 9291) :=
  moveClause r 9291 (sparseMask 0x12016cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3014 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed9292 (r : Model) : Yes (asgn r) (seeds 9292) :=
  moveClause r 9292 (sparseMask 0xb716cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3015 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed9293 (r : Model) : Yes (asgn r) (seeds 9293) :=
  moveClause r 9293 (sparseMask 0x9816cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3015 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.1

theorem seed9294 (r : Model) : Yes (asgn r) (seeds 9294) :=
  moveClause r 9294 (sparseMask 0x12416cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3015 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed9295 (r : Model) : Yes (asgn r) (seeds 9295) :=
  moveClause r 9295 (sparseMask 0xbb16cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3016 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed9296 (r : Model) : Yes (asgn r) (seeds 9296) :=
  moveClause r 9296 (sparseMask 0x9c16cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3016 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed9297 (r : Model) : Yes (asgn r) (seeds 9297) :=
  moveClause r 9297 (sparseMask 0x12816cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3016 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed9298 (r : Model) : Yes (asgn r) (seeds 9298) :=
  moveClause r 9298 (sparseMask 0xbf16d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3017 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed9299 (r : Model) : Yes (asgn r) (seeds 9299) :=
  moveClause r 9299 (sparseMask 0xa016d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3017 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.1

theorem seed9300 (r : Model) : Yes (asgn r) (seeds 9300) :=
  moveClause r 9300 (sparseMask 0x12c16d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3017 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed9302 (r : Model) : Yes (asgn r) (seeds 9302) :=
  moveClause r 9302 (sparseMask 0xc500e50460) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq116 r) rfl
  let h2 := pos h (eq561 r) rfl
  h2 ((r.q.mono 5 3 4 h0 (swap r 4 5 h1)))

theorem seed9303 (r : Model) : Yes (asgn r) (seeds 9303) :=
  moveClause r 9303 (sparseMask 0xc504610581) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq706 r) rfl
  let h2 := neg h (eq562 r) rfl
  r.q.route 5 3 4 h0 h1 h2

theorem seed9305 (r : Model) : Yes (asgn r) (seeds 9305) :=
  moveClause r 9305 (sparseMask 0xb000c5011b) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq143 r) rfl
  let h2 := pos h (eq89 r) rfl
  h2 ((r.q.mono 5 3 6 h0 h1))

theorem seed9306 (r : Model) : Yes (asgn r) (seeds 9306) :=
  moveClause r 9306 (sparseMask 0xc504990607) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq773 r) rfl
  let h2 := neg h (eq590 r) rfl
  r.q.route 5 3 6 h0 h1 h2

theorem seed9308 (r : Model) : Yes (asgn r) (seeds 9308) :=
  moveClause r 9308 (sparseMask 0x12016d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3023 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.1

theorem seed9309 (r : Model) : Yes (asgn r) (seeds 9309) :=
  moveClause r 9309 (sparseMask 0x15e16d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3023 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.2

theorem seed9310 (r : Model) : Yes (asgn r) (seeds 9310) :=
  moveClause r 9310 (sparseMask 0x12416d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3024 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.1

theorem seed9311 (r : Model) : Yes (asgn r) (seeds 9311) :=
  moveClause r 9311 (sparseMask 0x12816d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3025 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.1

theorem seed9312 (r : Model) : Yes (asgn r) (seeds 9312) :=
  moveClause r 9312 (sparseMask 0x12c16d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3026 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.1

theorem seed9313 (r : Model) : Yes (asgn r) (seeds 9313) :=
  moveClause r 9313 (sparseMask 0x16a16d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3026 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.2

theorem seed9315 (r : Model) : Yes (asgn r) (seeds 9315) :=
  moveClause r 9315 (sparseMask 0xb400c5011f) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq145 r) rfl
  let h2 := pos h (eq91 r) rfl
  h2 ((r.q.mono 5 3 7 h0 h1))

theorem seed9316 (r : Model) : Yes (asgn r) (seeds 9316) :=
  moveClause r 9316 (sparseMask 0xc504b1060d) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq776 r) rfl
  let h2 := neg h (eq602 r) rfl
  r.q.route 5 3 7 h0 h1 h2

theorem seed9317 (r : Model) : Yes (asgn r) (seeds 9317) :=
  moveClause r 9317 (sparseMask 0x40b047f069d) (by decide +kernel) fun h =>
  let h0 := neg h (eq577 r) rfl
  let h1 := neg h (eq519 r) rfl
  let h2 := neg h (eq848 r) rfl
  r.q.triangle 5 3 7 h0 h1 h2

theorem seed9319 (r : Model) : Yes (asgn r) (seeds 9319) :=
  moveClause r 9319 (sparseMask 0xb716db) (by decide +kernel) fun h =>
  let h0 := neg h (eq3027 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.1 h1

theorem seed9320 (r : Model) : Yes (asgn r) (seeds 9320) :=
  moveClause r 9320 (sparseMask 0x12416db) (by decide +kernel) fun h =>
  let h0 := neg h (eq3027 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.1

theorem seed9321 (r : Model) : Yes (asgn r) (seeds 9321) :=
  moveClause r 9321 (sparseMask 0x18416db) (by decide +kernel) fun h =>
  let h0 := neg h (eq3027 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed9322 (r : Model) : Yes (asgn r) (seeds 9322) :=
  moveClause r 9322 (sparseMask 0xbb16dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3028 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed9323 (r : Model) : Yes (asgn r) (seeds 9323) :=
  moveClause r 9323 (sparseMask 0x12816dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3028 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.1

theorem seed9324 (r : Model) : Yes (asgn r) (seeds 9324) :=
  moveClause r 9324 (sparseMask 0x18816dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3028 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed9325 (r : Model) : Yes (asgn r) (seeds 9325) :=
  moveClause r 9325 (sparseMask 0xbf16df) (by decide +kernel) fun h =>
  let h0 := neg h (eq3029 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed9326 (r : Model) : Yes (asgn r) (seeds 9326) :=
  moveClause r 9326 (sparseMask 0x12c16df) (by decide +kernel) fun h =>
  let h0 := neg h (eq3029 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.1

theorem seed9327 (r : Model) : Yes (asgn r) (seeds 9327) :=
  moveClause r 9327 (sparseMask 0x18c16df) (by decide +kernel) fun h =>
  let h0 := neg h (eq3029 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed9329 (r : Model) : Yes (asgn r) (seeds 9329) :=
  moveClause r 9329 (sparseMask 0xb800c50123) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq147 r) rfl
  let h2 := pos h (eq93 r) rfl
  h2 ((r.q.mono 5 3 8 h0 h1))

theorem seed9330 (r : Model) : Yes (asgn r) (seeds 9330) :=
  moveClause r 9330 (sparseMask 0xc504c70613) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq779 r) rfl
  let h2 := neg h (eq613 r) rfl
  r.q.route 5 3 8 h0 h1 h2

theorem seed9331 (r : Model) : Yes (asgn r) (seeds 9331) :=
  moveClause r 9331 (sparseMask 0x411047f06b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq577 r) rfl
  let h1 := neg h (eq522 r) rfl
  let h2 := neg h (eq858 r) rfl
  r.q.triangle 5 3 8 h0 h1 h2

theorem seed9333 (r : Model) : Yes (asgn r) (seeds 9333) :=
  moveClause r 9333 (sparseMask 0xbb16e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3030 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed9334 (r : Model) : Yes (asgn r) (seeds 9334) :=
  moveClause r 9334 (sparseMask 0x12816e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3030 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.1

theorem seed9335 (r : Model) : Yes (asgn r) (seeds 9335) :=
  moveClause r 9335 (sparseMask 0x1a416e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3030 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed9336 (r : Model) : Yes (asgn r) (seeds 9336) :=
  moveClause r 9336 (sparseMask 0xbf16e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3031 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed9337 (r : Model) : Yes (asgn r) (seeds 9337) :=
  moveClause r 9337 (sparseMask 0x12c16e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3031 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.1

theorem seed9338 (r : Model) : Yes (asgn r) (seeds 9338) :=
  moveClause r 9338 (sparseMask 0x1a816e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3031 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed9340 (r : Model) : Yes (asgn r) (seeds 9340) :=
  moveClause r 9340 (sparseMask 0xbc00c50127) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq149 r) rfl
  let h2 := pos h (eq95 r) rfl
  h2 ((r.q.mono 5 3 9 h0 h1))

theorem seed9341 (r : Model) : Yes (asgn r) (seeds 9341) :=
  moveClause r 9341 (sparseMask 0xc504db0619) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq782 r) rfl
  let h2 := neg h (eq623 r) rfl
  r.q.route 5 3 9 h0 h1 h2

theorem seed9343 (r : Model) : Yes (asgn r) (seeds 9343) :=
  moveClause r 9343 (sparseMask 0xbf16e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3032 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed9344 (r : Model) : Yes (asgn r) (seeds 9344) :=
  moveClause r 9344 (sparseMask 0x12c16e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3032 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.1

theorem seed9345 (r : Model) : Yes (asgn r) (seeds 9345) :=
  moveClause r 9345 (sparseMask 0x1be16e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3032 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed9347 (r : Model) : Yes (asgn r) (seeds 9347) :=
  moveClause r 9347 (sparseMask 0xc000c5012b) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq151 r) rfl
  let h2 := pos h (eq97 r) rfl
  h2 ((r.q.mono 5 3 10 h0 h1))

theorem seed9348 (r : Model) : Yes (asgn r) (seeds 9348) :=
  moveClause r 9348 (sparseMask 0xc504eb061f) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq785 r) rfl
  let h2 := neg h (eq631 r) rfl
  r.q.route 5 3 10 h0 h1 h2

theorem seed9351 (r : Model) : Yes (asgn r) (seeds 9351) :=
  moveClause r 9351 (sparseMask 0x2f00e200ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq25 r) rfl
  let h2 := pos h (eq114 r) rfl
  h2 (swap r 4 0 (r.q.mono 5 4 0 h0 (swap r 0 5 h1)))

theorem seed9352 (r : Model) : Yes (asgn r) (seeds 9352) :=
  moveClause r 9352 (sparseMask 0xdf00ff0119) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq142 r) rfl
  let h2 := neg h (eq113 r) rfl
  r.q.route 5 4 0 h0 h1 h2

theorem seed9354 (r : Model) : Yes (asgn r) (seeds 9354) :=
  moveClause r 9354 (sparseMask 0xe16e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3033 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed9355 (r : Model) : Yes (asgn r) (seeds 9355) :=
  moveClause r 9355 (sparseMask 0x1416e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3034 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed9356 (r : Model) : Yes (asgn r) (seeds 9356) :=
  moveClause r 9356 (sparseMask 0x12016e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3034 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed9357 (r : Model) : Yes (asgn r) (seeds 9357) :=
  moveClause r 9357 (sparseMask 0x1a16eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3035 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed9358 (r : Model) : Yes (asgn r) (seeds 9358) :=
  moveClause r 9358 (sparseMask 0x12416eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3035 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed9359 (r : Model) : Yes (asgn r) (seeds 9359) :=
  moveClause r 9359 (sparseMask 0x12816ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq3036 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

end ElevenFiveSAT
