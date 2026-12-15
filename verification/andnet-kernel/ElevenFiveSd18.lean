import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed3240 (r : Model) : Yes (asgn r) (seeds 3240) :=
  moveClause r 3240 (sparseMask 0x183019d085a) (by decide +kernel) fun h =>
  let h0 := pos h (eq1070 r) rfl
  let h1 := neg h (eq195 r) rfl
  let h2 := neg h (eq208 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3241 (r : Model) : Yes (asgn r) (seeds 3241) :=
  moveClause r 3241 (sparseMask 0x188085b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1071 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.1

theorem seed3242 (r : Model) : Yes (asgn r) (seeds 3242) :=
  moveClause r 3242 (sparseMask 0x1b8085b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1071 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2

theorem seed3243 (r : Model) : Yes (asgn r) (seeds 3243) :=
  moveClause r 3243 (sparseMask 0x18701b7085c) (by decide +kernel) fun h =>
  let h0 := pos h (eq1071 r) rfl
  let h1 := neg h (eq197 r) rfl
  let h2 := neg h (eq221 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3244 (r : Model) : Yes (asgn r) (seeds 3244) :=
  moveClause r 3244 (sparseMask 0x85b085d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1072 r) rfl
  let h1 := neg h (eq1071 r) rfl
  h0.1 h1

theorem seed3245 (r : Model) : Yes (asgn r) (seeds 3245) :=
  moveClause r 3245 (sparseMask 0x859085d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1072 r) rfl
  let h1 := neg h (eq1070 r) rfl
  h0.2 h1

theorem seed3246 (r : Model) : Yes (asgn r) (seeds 3246) :=
  moveClause r 3246 (sparseMask 0x85a085c085e) (by decide +kernel) fun h =>
  let h0 := pos h (eq1072 r) rfl
  let h1 := pos h (eq1071 r) rfl
  let h2 := pos h (eq1070 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3247 (r : Model) : Yes (asgn r) (seeds 3247) :=
  moveClause r 3247 (sparseMask 0x7c5085e) (by decide +kernel) fun h =>
  let h0 := neg h (eq996 r) rfl
  let h1 := pos h (eq1072 r) rfl
  h1 ⟨(fun x : q1071 r => r.q.forward 7 10 9 h0 x.1 x.2),(fun x : q1070 r => r.q.forward 7 10 8 h0 x.1 x.2)⟩

theorem seed3248 (r : Model) : Yes (asgn r) (seeds 3248) :=
  moveClause r 3248 (sparseMask 0x4e0191) (by decide +kernel) fun h =>
  let h0 := neg h (eq202 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 (swap r 8 0 (r.q.sub 8 0 h0))

theorem seed3249 (r : Model) : Yes (asgn r) (seeds 3249) :=
  moveClause r 3249 (sparseMask 0x4f0191) (by decide +kernel) fun h =>
  let h0 := neg h (eq202 r) rfl
  let h1 := neg h (eq41 r) rfl
  r.q.asymm 8 0 h0 h1

theorem seed3250 (r : Model) : Yes (asgn r) (seeds 3250) :=
  moveClause r 3250 0x10000000000001000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq40 r) rfl
  r.q.gap 8 0 h0 (swap r 0 8 h1)

theorem seed3251 (r : Model) : Yes (asgn r) (seeds 3251) :=
  moveClause r 3251 (sparseMask 0x58085f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1073 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.1

theorem seed3252 (r : Model) : Yes (asgn r) (seeds 3252) :=
  moveClause r 3252 (sparseMask 0x1a4085f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1073 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2

theorem seed3253 (r : Model) : Yes (asgn r) (seeds 3253) :=
  moveClause r 3253 (sparseMask 0x5701a30860) (by decide +kernel) fun h =>
  let h0 := pos h (eq1073 r) rfl
  let h1 := neg h (eq45 r) rfl
  let h2 := neg h (eq211 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3254 (r : Model) : Yes (asgn r) (seeds 3254) :=
  moveClause r 3254 (sparseMask 0x620861) (by decide +kernel) fun h =>
  let h0 := neg h (eq1074 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.1

theorem seed3255 (r : Model) : Yes (asgn r) (seeds 3255) :=
  moveClause r 3255 (sparseMask 0x1a80861) (by decide +kernel) fun h =>
  let h0 := neg h (eq1074 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2

theorem seed3256 (r : Model) : Yes (asgn r) (seeds 3256) :=
  moveClause r 3256 (sparseMask 0x6101a70862) (by decide +kernel) fun h =>
  let h0 := pos h (eq1074 r) rfl
  let h1 := neg h (eq50 r) rfl
  let h2 := neg h (eq213 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3257 (r : Model) : Yes (asgn r) (seeds 3257) :=
  moveClause r 3257 (sparseMask 0x8610863) (by decide +kernel) fun h =>
  let h0 := neg h (eq1075 r) rfl
  let h1 := neg h (eq1074 r) rfl
  h0.1 h1

theorem seed3258 (r : Model) : Yes (asgn r) (seeds 3258) :=
  moveClause r 3258 (sparseMask 0x85f0863) (by decide +kernel) fun h =>
  let h0 := neg h (eq1075 r) rfl
  let h1 := neg h (eq1073 r) rfl
  h0.2 h1

theorem seed3259 (r : Model) : Yes (asgn r) (seeds 3259) :=
  moveClause r 3259 (sparseMask 0x86008620864) (by decide +kernel) fun h =>
  let h0 := pos h (eq1075 r) rfl
  let h1 := pos h (eq1074 r) rfl
  let h2 := pos h (eq1073 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3260 (r : Model) : Yes (asgn r) (seeds 3260) :=
  moveClause r 3260 (sparseMask 0x1910864) (by decide +kernel) fun h =>
  let h0 := neg h (eq202 r) rfl
  let h1 := pos h (eq1075 r) rfl
  h1 ⟨(fun x : q1074 r => r.q.forward 8 0 10 h0 x.2 (swap r 0 10 x.1)),(fun x : q1073 r => r.q.forward 8 0 9 h0 x.2 (swap r 0 9 x.1))⟩

theorem seed3261 (r : Model) : Yes (asgn r) (seeds 3261) :=
  moveClause r 3261 (sparseMask 0x6b10865) (by decide +kernel) fun h =>
  let h0 := neg h (eq1076 r) rfl
  let h1 := neg h (eq858 r) rfl
  h0.1 h1

theorem seed3262 (r : Model) : Yes (asgn r) (seeds 3262) :=
  moveClause r 3262 (sparseMask 0x1240865) (by decide +kernel) fun h =>
  let h0 := neg h (eq1076 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2

theorem seed3263 (r : Model) : Yes (asgn r) (seeds 3263) :=
  moveClause r 3263 (sparseMask 0x12306b20866) (by decide +kernel) fun h =>
  let h0 := pos h (eq1076 r) rfl
  let h1 := pos h (eq858 r) rfl
  let h2 := neg h (eq147 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3264 (r : Model) : Yes (asgn r) (seeds 3264) :=
  moveClause r 3264 (sparseMask 0x80867) (by decide +kernel) fun h =>
  let h0 := neg h (eq1077 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.1

theorem seed3265 (r : Model) : Yes (asgn r) (seeds 3265) :=
  moveClause r 3265 (sparseMask 0x8660867) (by decide +kernel) fun h =>
  let h0 := neg h (eq1077 r) rfl
  let h1 := pos h (eq1076 r) rfl
  h1 h0.2

theorem seed3266 (r : Model) : Yes (asgn r) (seeds 3266) :=
  moveClause r 3266 (sparseMask 0x7830869) (by decide +kernel) fun h =>
  let h0 := neg h (eq1078 r) rfl
  let h1 := neg h (eq963 r) rfl
  h0.1 h1

theorem seed3267 (r : Model) : Yes (asgn r) (seeds 3267) :=
  moveClause r 3267 (sparseMask 0x1500869) (by decide +kernel) fun h =>
  let h0 := neg h (eq1078 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2

theorem seed3268 (r : Model) : Yes (asgn r) (seeds 3268) :=
  moveClause r 3268 (sparseMask 0x14f0784086a) (by decide +kernel) fun h =>
  let h0 := pos h (eq1078 r) rfl
  let h1 := pos h (eq963 r) rfl
  let h2 := neg h (eq169 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3269 (r : Model) : Yes (asgn r) (seeds 3269) :=
  moveClause r 3269 (sparseMask 0xe086b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1079 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.1

theorem seed3270 (r : Model) : Yes (asgn r) (seeds 3270) :=
  moveClause r 3270 (sparseMask 0x86a086b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1079 r) rfl
  let h1 := pos h (eq1078 r) rfl
  h1 h0.2

theorem seed3271 (r : Model) : Yes (asgn r) (seeds 3271) :=
  moveClause r 3271 (sparseMask 0x83f086d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1080 r) rfl
  let h1 := neg h (eq1057 r) rfl
  h0.1 h1

theorem seed3272 (r : Model) : Yes (asgn r) (seeds 3272) :=
  moveClause r 3272 (sparseMask 0x176086d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1080 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2

theorem seed3273 (r : Model) : Yes (asgn r) (seeds 3273) :=
  moveClause r 3273 (sparseMask 0x1750840086e) (by decide +kernel) fun h =>
  let h0 := pos h (eq1080 r) rfl
  let h1 := pos h (eq1057 r) rfl
  let h2 := neg h (eq188 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3274 (r : Model) : Yes (asgn r) (seeds 3274) :=
  moveClause r 3274 (sparseMask 0x14086f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1081 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.1

theorem seed3275 (r : Model) : Yes (asgn r) (seeds 3275) :=
  moveClause r 3275 (sparseMask 0x86e086f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1081 r) rfl
  let h1 := pos h (eq1080 r) rfl
  h1 h0.2

theorem seed3276 (r : Model) : Yes (asgn r) (seeds 3276) :=
  moveClause r 3276 (sparseMask 0x8710873) (by decide +kernel) fun h =>
  let h0 := neg h (eq1083 r) rfl
  let h1 := neg h (eq1082 r) rfl
  h0.1 h1

theorem seed3277 (r : Model) : Yes (asgn r) (seeds 3277) :=
  moveClause r 3277 (sparseMask 0x19a0873) (by decide +kernel) fun h =>
  let h0 := neg h (eq1083 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2

theorem seed3278 (r : Model) : Yes (asgn r) (seeds 3278) :=
  moveClause r 3278 (sparseMask 0x19908720874) (by decide +kernel) fun h =>
  let h0 := pos h (eq1083 r) rfl
  let h1 := pos h (eq1082 r) rfl
  let h2 := neg h (eq206 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3279 (r : Model) : Yes (asgn r) (seeds 3279) :=
  moveClause r 3279 (sparseMask 0x200875) (by decide +kernel) fun h =>
  let h0 := neg h (eq1084 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.1

theorem seed3280 (r : Model) : Yes (asgn r) (seeds 3280) :=
  moveClause r 3280 (sparseMask 0x8740875) (by decide +kernel) fun h =>
  let h0 := neg h (eq1084 r) rfl
  let h1 := pos h (eq1083 r) rfl
  h1 h0.2

theorem seed3281 (r : Model) : Yes (asgn r) (seeds 3281) :=
  moveClause r 3281 (sparseMask 0x1f08730876) (by decide +kernel) fun h =>
  let h0 := pos h (eq1084 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq1083 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3282 (r : Model) : Yes (asgn r) (seeds 3282) :=
  moveClause r 3282 (sparseMask 0x8770879) (by decide +kernel) fun h =>
  let h0 := neg h (eq1086 r) rfl
  let h1 := neg h (eq1085 r) rfl
  h0.1 h1

theorem seed3283 (r : Model) : Yes (asgn r) (seeds 3283) :=
  moveClause r 3283 (sparseMask 0x19e0879) (by decide +kernel) fun h =>
  let h0 := neg h (eq1086 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2

theorem seed3284 (r : Model) : Yes (asgn r) (seeds 3284) :=
  moveClause r 3284 (sparseMask 0x19d0878087a) (by decide +kernel) fun h =>
  let h0 := pos h (eq1086 r) rfl
  let h1 := pos h (eq1085 r) rfl
  let h2 := neg h (eq208 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3285 (r : Model) : Yes (asgn r) (seeds 3285) :=
  moveClause r 3285 (sparseMask 0x26087b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1087 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.1

theorem seed3286 (r : Model) : Yes (asgn r) (seeds 3286) :=
  moveClause r 3286 (sparseMask 0x87a087b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1087 r) rfl
  let h1 := pos h (eq1086 r) rfl
  h1 h0.2

theorem seed3287 (r : Model) : Yes (asgn r) (seeds 3287) :=
  moveClause r 3287 (sparseMask 0x250879087c) (by decide +kernel) fun h =>
  let h0 := pos h (eq1087 r) rfl
  let h1 := neg h (eq20 r) rfl
  let h2 := neg h (eq1086 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3288 (r : Model) : Yes (asgn r) (seeds 3288) :=
  moveClause r 3288 (sparseMask 0x87b087d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1088 r) rfl
  let h1 := neg h (eq1087 r) rfl
  h0.1 h1

theorem seed3289 (r : Model) : Yes (asgn r) (seeds 3289) :=
  moveClause r 3289 (sparseMask 0x875087d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1088 r) rfl
  let h1 := neg h (eq1084 r) rfl
  h0.2.1 h1

theorem seed3290 (r : Model) : Yes (asgn r) (seeds 3290) :=
  moveClause r 3290 (sparseMask 0x868086c08700876087c087e) (by decide +kernel) fun h =>
  let h0 := pos h (eq1088 r) rfl
  let h1 := pos h (eq1087 r) rfl
  let h2 := pos h (eq1084 r) rfl
  let h3 := pos h (eq1081 r) rfl
  let h4 := pos h (eq1079 r) rfl
  let h5 := pos h (eq1077 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed3291 (r : Model) : Yes (asgn r) (seeds 3291) :=
  moveClause r 3291 (sparseMask 0x191087e) (by decide +kernel) fun h =>
  let h0 := neg h (eq202 r) rfl
  let h1 := pos h (eq1088 r) rfl
  h1 ⟨(fun x : q1087 r => r.q.back 8 0 10 h0 x.1 ⟨(swap r 8 10 x.2.2),x.2.1⟩),(fun x : q1084 r => r.q.back 8 0 9 h0 x.1 ⟨(swap r 8 9 x.2.2),x.2.1⟩),(fun x : q1081 r => r.q.back 8 0 7 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1079 r => r.q.back 8 0 6 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1077 r => r.q.back 8 0 5 h0 x.1 ⟨x.2.2,x.2.1⟩)⟩

theorem seed3292 (r : Model) : Yes (asgn r) (seeds 3292) :=
  moveClause r 3292 (sparseMask 0x1c02b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq346 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 (swap r 8 1 (r.q.sub 8 1 h0))

theorem seed3293 (r : Model) : Yes (asgn r) (seeds 3293) :=
  moveClause r 3293 (sparseMask 0x1ef02b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq346 r) rfl
  let h1 := neg h (eq249 r) rfl
  r.q.asymm 8 1 h0 h1

theorem seed3294 (r : Model) : Yes (asgn r) (seeds 3294) :=
  moveClause r 3294 0x4000000000004000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq15 r) rfl
  r.q.gap 8 1 h0 (swap r 1 8 h1)

theorem seed3295 (r : Model) : Yes (asgn r) (seeds 3295) :=
  moveClause r 3295 (sparseMask 0x22087f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1089 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.1

theorem seed3296 (r : Model) : Yes (asgn r) (seeds 3296) :=
  moveClause r 3296 (sparseMask 0x1a4087f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1089 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2

theorem seed3297 (r : Model) : Yes (asgn r) (seeds 3297) :=
  moveClause r 3297 (sparseMask 0x2101a30880) (by decide +kernel) fun h =>
  let h0 := pos h (eq1089 r) rfl
  let h1 := neg h (eq18 r) rfl
  let h2 := neg h (eq211 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3298 (r : Model) : Yes (asgn r) (seeds 3298) :=
  moveClause r 3298 (sparseMask 0x280881) (by decide +kernel) fun h =>
  let h0 := neg h (eq1090 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.1

theorem seed3299 (r : Model) : Yes (asgn r) (seeds 3299) :=
  moveClause r 3299 (sparseMask 0x1a80881) (by decide +kernel) fun h =>
  let h0 := neg h (eq1090 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2

theorem seed3300 (r : Model) : Yes (asgn r) (seeds 3300) :=
  moveClause r 3300 (sparseMask 0x2701a70882) (by decide +kernel) fun h =>
  let h0 := pos h (eq1090 r) rfl
  let h1 := neg h (eq21 r) rfl
  let h2 := neg h (eq213 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3301 (r : Model) : Yes (asgn r) (seeds 3301) :=
  moveClause r 3301 (sparseMask 0x8810883) (by decide +kernel) fun h =>
  let h0 := neg h (eq1091 r) rfl
  let h1 := neg h (eq1090 r) rfl
  h0.1 h1

theorem seed3302 (r : Model) : Yes (asgn r) (seeds 3302) :=
  moveClause r 3302 (sparseMask 0x87f0883) (by decide +kernel) fun h =>
  let h0 := neg h (eq1091 r) rfl
  let h1 := neg h (eq1089 r) rfl
  h0.2 h1

theorem seed3303 (r : Model) : Yes (asgn r) (seeds 3303) :=
  moveClause r 3303 (sparseMask 0x88008820884) (by decide +kernel) fun h =>
  let h0 := pos h (eq1091 r) rfl
  let h1 := pos h (eq1090 r) rfl
  let h2 := pos h (eq1089 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3304 (r : Model) : Yes (asgn r) (seeds 3304) :=
  moveClause r 3304 (sparseMask 0x2b10884) (by decide +kernel) fun h =>
  let h0 := neg h (eq346 r) rfl
  let h1 := pos h (eq1091 r) rfl
  h1 ⟨(fun x : q1090 r => r.q.forward 8 1 10 h0 x.2 (swap r 1 10 x.1)),(fun x : q1089 r => r.q.forward 8 1 9 h0 x.2 (swap r 1 9 x.1))⟩

theorem seed3305 (r : Model) : Yes (asgn r) (seeds 3305) :=
  moveClause r 3305 (sparseMask 0x2e0885) (by decide +kernel) fun h =>
  let h0 := neg h (eq1092 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.1

theorem seed3306 (r : Model) : Yes (asgn r) (seeds 3306) :=
  moveClause r 3306 (sparseMask 0x8660885) (by decide +kernel) fun h =>
  let h0 := neg h (eq1092 r) rfl
  let h1 := pos h (eq1076 r) rfl
  h1 h0.2

theorem seed3307 (r : Model) : Yes (asgn r) (seeds 3307) :=
  moveClause r 3307 (sparseMask 0x2d08650886) (by decide +kernel) fun h =>
  let h0 := pos h (eq1092 r) rfl
  let h1 := neg h (eq24 r) rfl
  let h2 := neg h (eq1076 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3308 (r : Model) : Yes (asgn r) (seeds 3308) :=
  moveClause r 3308 (sparseMask 0x380887) (by decide +kernel) fun h =>
  let h0 := neg h (eq1093 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.1

theorem seed3309 (r : Model) : Yes (asgn r) (seeds 3309) :=
  moveClause r 3309 (sparseMask 0x86a0887) (by decide +kernel) fun h =>
  let h0 := neg h (eq1093 r) rfl
  let h1 := pos h (eq1078 r) rfl
  h1 h0.2

theorem seed3310 (r : Model) : Yes (asgn r) (seeds 3310) :=
  moveClause r 3310 (sparseMask 0x3708690888) (by decide +kernel) fun h =>
  let h0 := pos h (eq1093 r) rfl
  let h1 := neg h (eq29 r) rfl
  let h2 := neg h (eq1078 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3311 (r : Model) : Yes (asgn r) (seeds 3311) :=
  moveClause r 3311 (sparseMask 0x420889) (by decide +kernel) fun h =>
  let h0 := neg h (eq1094 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.1

theorem seed3312 (r : Model) : Yes (asgn r) (seeds 3312) :=
  moveClause r 3312 (sparseMask 0x86e0889) (by decide +kernel) fun h =>
  let h0 := neg h (eq1094 r) rfl
  let h1 := pos h (eq1080 r) rfl
  h1 h0.2

theorem seed3313 (r : Model) : Yes (asgn r) (seeds 3313) :=
  moveClause r 3313 (sparseMask 0x41086d088a) (by decide +kernel) fun h =>
  let h0 := pos h (eq1094 r) rfl
  let h1 := neg h (eq34 r) rfl
  let h2 := neg h (eq1080 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3314 (r : Model) : Yes (asgn r) (seeds 3314) :=
  moveClause r 3314 (sparseMask 0x56088b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1095 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.1

theorem seed3315 (r : Model) : Yes (asgn r) (seeds 3315) :=
  moveClause r 3315 (sparseMask 0x874088b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1095 r) rfl
  let h1 := pos h (eq1083 r) rfl
  h1 h0.2

theorem seed3316 (r : Model) : Yes (asgn r) (seeds 3316) :=
  moveClause r 3316 (sparseMask 0x550873088c) (by decide +kernel) fun h =>
  let h0 := pos h (eq1095 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq1083 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3317 (r : Model) : Yes (asgn r) (seeds 3317) :=
  moveClause r 3317 (sparseMask 0x60088d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1096 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.1

theorem seed3318 (r : Model) : Yes (asgn r) (seeds 3318) :=
  moveClause r 3318 (sparseMask 0x87a088d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1096 r) rfl
  let h1 := pos h (eq1086 r) rfl
  h1 h0.2

theorem seed3319 (r : Model) : Yes (asgn r) (seeds 3319) :=
  moveClause r 3319 (sparseMask 0x5f0879088e) (by decide +kernel) fun h =>
  let h0 := pos h (eq1096 r) rfl
  let h1 := neg h (eq49 r) rfl
  let h2 := neg h (eq1086 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3320 (r : Model) : Yes (asgn r) (seeds 3320) :=
  moveClause r 3320 (sparseMask 0x88d088f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1097 r) rfl
  let h1 := neg h (eq1096 r) rfl
  h0.1 h1

theorem seed3321 (r : Model) : Yes (asgn r) (seeds 3321) :=
  moveClause r 3321 (sparseMask 0x88b088f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1097 r) rfl
  let h1 := neg h (eq1095 r) rfl
  h0.2.1 h1

theorem seed3322 (r : Model) : Yes (asgn r) (seeds 3322) :=
  moveClause r 3322 (sparseMask 0x889088f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1097 r) rfl
  let h1 := neg h (eq1094 r) rfl
  h0.2.2.1 h1

theorem seed3323 (r : Model) : Yes (asgn r) (seeds 3323) :=
  moveClause r 3323 (sparseMask 0x887088f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1097 r) rfl
  let h1 := neg h (eq1093 r) rfl
  h0.2.2.2.1 h1

theorem seed3324 (r : Model) : Yes (asgn r) (seeds 3324) :=
  moveClause r 3324 (sparseMask 0x885088f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1097 r) rfl
  let h1 := neg h (eq1092 r) rfl
  h0.2.2.2.2 h1

theorem seed3325 (r : Model) : Yes (asgn r) (seeds 3325) :=
  moveClause r 3325 (sparseMask 0x8860888088a088c088e0890) (by decide +kernel) fun h =>
  let h0 := pos h (eq1097 r) rfl
  let h1 := pos h (eq1096 r) rfl
  let h2 := pos h (eq1095 r) rfl
  let h3 := pos h (eq1094 r) rfl
  let h4 := pos h (eq1093 r) rfl
  let h5 := pos h (eq1092 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed3326 (r : Model) : Yes (asgn r) (seeds 3326) :=
  moveClause r 3326 (sparseMask 0x2b10890) (by decide +kernel) fun h =>
  let h0 := neg h (eq346 r) rfl
  let h1 := pos h (eq1097 r) rfl
  h1 ⟨(fun x : q1096 r => r.q.back 8 1 10 h0 x.1 ⟨(swap r 8 10 x.2.2),x.2.1⟩),(fun x : q1095 r => r.q.back 8 1 9 h0 x.1 ⟨(swap r 8 9 x.2.2),x.2.1⟩),(fun x : q1094 r => r.q.back 8 1 7 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1093 r => r.q.back 8 1 6 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1092 r => r.q.back 8 1 5 h0 x.1 ⟨x.2.2,x.2.1⟩)⟩

theorem seed3327 (r : Model) : Yes (asgn r) (seeds 3327) :=
  moveClause r 3327 (sparseMask 0x7e03bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq481 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 (swap r 8 2 (r.q.sub 8 2 h0))

theorem seed3328 (r : Model) : Yes (asgn r) (seeds 3328) :=
  moveClause r 3328 (sparseMask 0x30303bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq481 r) rfl
  let h1 := neg h (eq387 r) rfl
  r.q.asymm 8 2 h0 h1

theorem seed3329 (r : Model) : Yes (asgn r) (seeds 3329) :=
  moveClause r 3329 (sparseMask 0x7d0097) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq64 r) rfl
  r.q.gap 8 2 h0 (swap r 2 8 h1)

theorem seed3330 (r : Model) : Yes (asgn r) (seeds 3330) :=
  moveClause r 3330 (sparseMask 0x820891) (by decide +kernel) fun h =>
  let h0 := neg h (eq1098 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.1

theorem seed3331 (r : Model) : Yes (asgn r) (seeds 3331) :=
  moveClause r 3331 (sparseMask 0x1a40891) (by decide +kernel) fun h =>
  let h0 := neg h (eq1098 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2

theorem seed3332 (r : Model) : Yes (asgn r) (seeds 3332) :=
  moveClause r 3332 (sparseMask 0x8101a30892) (by decide +kernel) fun h =>
  let h0 := pos h (eq1098 r) rfl
  let h1 := neg h (eq66 r) rfl
  let h2 := neg h (eq211 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3333 (r : Model) : Yes (asgn r) (seeds 3333) :=
  moveClause r 3333 (sparseMask 0x860893) (by decide +kernel) fun h =>
  let h0 := neg h (eq1099 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.1

theorem seed3334 (r : Model) : Yes (asgn r) (seeds 3334) :=
  moveClause r 3334 (sparseMask 0x1a80893) (by decide +kernel) fun h =>
  let h0 := neg h (eq1099 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2

theorem seed3335 (r : Model) : Yes (asgn r) (seeds 3335) :=
  moveClause r 3335 (sparseMask 0x8501a70894) (by decide +kernel) fun h =>
  let h0 := pos h (eq1099 r) rfl
  let h1 := neg h (eq68 r) rfl
  let h2 := neg h (eq213 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3336 (r : Model) : Yes (asgn r) (seeds 3336) :=
  moveClause r 3336 (sparseMask 0x8930895) (by decide +kernel) fun h =>
  let h0 := neg h (eq1100 r) rfl
  let h1 := neg h (eq1099 r) rfl
  h0.1 h1

theorem seed3337 (r : Model) : Yes (asgn r) (seeds 3337) :=
  moveClause r 3337 (sparseMask 0x8910895) (by decide +kernel) fun h =>
  let h0 := neg h (eq1100 r) rfl
  let h1 := neg h (eq1098 r) rfl
  h0.2 h1

theorem seed3338 (r : Model) : Yes (asgn r) (seeds 3338) :=
  moveClause r 3338 (sparseMask 0x89208940896) (by decide +kernel) fun h =>
  let h0 := pos h (eq1100 r) rfl
  let h1 := pos h (eq1099 r) rfl
  let h2 := pos h (eq1098 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3339 (r : Model) : Yes (asgn r) (seeds 3339) :=
  moveClause r 3339 (sparseMask 0x3bf0896) (by decide +kernel) fun h =>
  let h0 := neg h (eq481 r) rfl
  let h1 := pos h (eq1100 r) rfl
  h1 ⟨(fun x : q1099 r => r.q.forward 8 2 10 h0 x.2 (swap r 2 10 x.1)),(fun x : q1098 r => r.q.forward 8 2 9 h0 x.2 (swap r 2 9 x.1))⟩

theorem seed3340 (r : Model) : Yes (asgn r) (seeds 3340) :=
  moveClause r 3340 (sparseMask 0x8c0897) (by decide +kernel) fun h =>
  let h0 := neg h (eq1101 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.1

theorem seed3341 (r : Model) : Yes (asgn r) (seeds 3341) :=
  moveClause r 3341 (sparseMask 0x8660897) (by decide +kernel) fun h =>
  let h0 := neg h (eq1101 r) rfl
  let h1 := pos h (eq1076 r) rfl
  h1 h0.2

theorem seed3342 (r : Model) : Yes (asgn r) (seeds 3342) :=
  moveClause r 3342 (sparseMask 0x8b08650898) (by decide +kernel) fun h =>
  let h0 := pos h (eq1101 r) rfl
  let h1 := neg h (eq71 r) rfl
  let h2 := neg h (eq1076 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3343 (r : Model) : Yes (asgn r) (seeds 3343) :=
  moveClause r 3343 (sparseMask 0x900899) (by decide +kernel) fun h =>
  let h0 := neg h (eq1102 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.1

theorem seed3344 (r : Model) : Yes (asgn r) (seeds 3344) :=
  moveClause r 3344 (sparseMask 0x86a0899) (by decide +kernel) fun h =>
  let h0 := neg h (eq1102 r) rfl
  let h1 := pos h (eq1078 r) rfl
  h1 h0.2

theorem seed3345 (r : Model) : Yes (asgn r) (seeds 3345) :=
  moveClause r 3345 (sparseMask 0x8f0869089a) (by decide +kernel) fun h =>
  let h0 := pos h (eq1102 r) rfl
  let h1 := neg h (eq73 r) rfl
  let h2 := neg h (eq1078 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3346 (r : Model) : Yes (asgn r) (seeds 3346) :=
  moveClause r 3346 (sparseMask 0x94089b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1103 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.1

theorem seed3347 (r : Model) : Yes (asgn r) (seeds 3347) :=
  moveClause r 3347 (sparseMask 0x86e089b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1103 r) rfl
  let h1 := pos h (eq1080 r) rfl
  h1 h0.2

theorem seed3348 (r : Model) : Yes (asgn r) (seeds 3348) :=
  moveClause r 3348 (sparseMask 0x93086d089c) (by decide +kernel) fun h =>
  let h0 := pos h (eq1103 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq1080 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3349 (r : Model) : Yes (asgn r) (seeds 3349) :=
  moveClause r 3349 (sparseMask 0x9c089d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1104 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.1

theorem seed3350 (r : Model) : Yes (asgn r) (seeds 3350) :=
  moveClause r 3350 (sparseMask 0x874089d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1104 r) rfl
  let h1 := pos h (eq1083 r) rfl
  h1 h0.2

theorem seed3351 (r : Model) : Yes (asgn r) (seeds 3351) :=
  moveClause r 3351 (sparseMask 0x9b0873089e) (by decide +kernel) fun h =>
  let h0 := pos h (eq1104 r) rfl
  let h1 := neg h (eq79 r) rfl
  let h2 := neg h (eq1083 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3352 (r : Model) : Yes (asgn r) (seeds 3352) :=
  moveClause r 3352 (sparseMask 0xa0089f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1105 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.1

theorem seed3353 (r : Model) : Yes (asgn r) (seeds 3353) :=
  moveClause r 3353 (sparseMask 0x87a089f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1105 r) rfl
  let h1 := pos h (eq1086 r) rfl
  h1 h0.2

theorem seed3354 (r : Model) : Yes (asgn r) (seeds 3354) :=
  moveClause r 3354 (sparseMask 0x9f087908a0) (by decide +kernel) fun h =>
  let h0 := pos h (eq1105 r) rfl
  let h1 := neg h (eq81 r) rfl
  let h2 := neg h (eq1086 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3355 (r : Model) : Yes (asgn r) (seeds 3355) :=
  moveClause r 3355 (sparseMask 0x89f08a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1106 r) rfl
  let h1 := neg h (eq1105 r) rfl
  h0.1 h1

theorem seed3356 (r : Model) : Yes (asgn r) (seeds 3356) :=
  moveClause r 3356 (sparseMask 0x89d08a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1106 r) rfl
  let h1 := neg h (eq1104 r) rfl
  h0.2.1 h1

theorem seed3357 (r : Model) : Yes (asgn r) (seeds 3357) :=
  moveClause r 3357 (sparseMask 0x89b08a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1106 r) rfl
  let h1 := neg h (eq1103 r) rfl
  h0.2.2.1 h1

theorem seed3358 (r : Model) : Yes (asgn r) (seeds 3358) :=
  moveClause r 3358 (sparseMask 0x89908a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1106 r) rfl
  let h1 := neg h (eq1102 r) rfl
  h0.2.2.2.1 h1

theorem seed3359 (r : Model) : Yes (asgn r) (seeds 3359) :=
  moveClause r 3359 (sparseMask 0x89708a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1106 r) rfl
  let h1 := neg h (eq1101 r) rfl
  h0.2.2.2.2 h1

theorem seed3360 (r : Model) : Yes (asgn r) (seeds 3360) :=
  moveClause r 3360 (sparseMask 0x898089a089c089e08a008a2) (by decide +kernel) fun h =>
  let h0 := pos h (eq1106 r) rfl
  let h1 := pos h (eq1105 r) rfl
  let h2 := pos h (eq1104 r) rfl
  let h3 := pos h (eq1103 r) rfl
  let h4 := pos h (eq1102 r) rfl
  let h5 := pos h (eq1101 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed3361 (r : Model) : Yes (asgn r) (seeds 3361) :=
  moveClause r 3361 (sparseMask 0x3bf08a2) (by decide +kernel) fun h =>
  let h0 := neg h (eq481 r) rfl
  let h1 := pos h (eq1106 r) rfl
  h1 ⟨(fun x : q1105 r => r.q.back 8 2 10 h0 x.1 ⟨(swap r 8 10 x.2.2),x.2.1⟩),(fun x : q1104 r => r.q.back 8 2 9 h0 x.1 ⟨(swap r 8 9 x.2.2),x.2.1⟩),(fun x : q1103 r => r.q.back 8 2 7 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1102 r => r.q.back 8 2 6 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1101 r => r.q.back 8 2 5 h0 x.1 ⟨x.2.2,x.2.1⟩)⟩

theorem seed3362 (r : Model) : Yes (asgn r) (seeds 3362) :=
  moveClause r 3362 (sparseMask 0xb804c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq613 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 (swap r 8 3 (r.q.sub 8 3 h0))

theorem seed3363 (r : Model) : Yes (asgn r) (seeds 3363) :=
  moveClause r 3363 (sparseMask 0x41104c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq613 r) rfl
  let h1 := neg h (eq522 r) rfl
  r.q.asymm 8 3 h0 h1

theorem seed3364 (r : Model) : Yes (asgn r) (seeds 3364) :=
  moveClause r 3364 (sparseMask 0xb700d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq93 r) rfl
  r.q.gap 8 3 h0 (swap r 3 8 h1)

theorem seed3365 (r : Model) : Yes (asgn r) (seeds 3365) :=
  moveClause r 3365 (sparseMask 0xbc08a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1107 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.1

theorem seed3366 (r : Model) : Yes (asgn r) (seeds 3366) :=
  moveClause r 3366 (sparseMask 0x1a408a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1107 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2

theorem seed3367 (r : Model) : Yes (asgn r) (seeds 3367) :=
  moveClause r 3367 (sparseMask 0xbb01a308a4) (by decide +kernel) fun h =>
  let h0 := pos h (eq1107 r) rfl
  let h1 := neg h (eq95 r) rfl
  let h2 := neg h (eq211 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3368 (r : Model) : Yes (asgn r) (seeds 3368) :=
  moveClause r 3368 (sparseMask 0xc008a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1108 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.1

theorem seed3369 (r : Model) : Yes (asgn r) (seeds 3369) :=
  moveClause r 3369 (sparseMask 0x1a808a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1108 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2

theorem seed3370 (r : Model) : Yes (asgn r) (seeds 3370) :=
  moveClause r 3370 (sparseMask 0xbf01a708a6) (by decide +kernel) fun h =>
  let h0 := pos h (eq1108 r) rfl
  let h1 := neg h (eq97 r) rfl
  let h2 := neg h (eq213 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3371 (r : Model) : Yes (asgn r) (seeds 3371) :=
  moveClause r 3371 (sparseMask 0x8a508a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1109 r) rfl
  let h1 := neg h (eq1108 r) rfl
  h0.1 h1

theorem seed3372 (r : Model) : Yes (asgn r) (seeds 3372) :=
  moveClause r 3372 (sparseMask 0x8a308a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1109 r) rfl
  let h1 := neg h (eq1107 r) rfl
  h0.2 h1

theorem seed3373 (r : Model) : Yes (asgn r) (seeds 3373) :=
  moveClause r 3373 (sparseMask 0x8a408a608a8) (by decide +kernel) fun h =>
  let h0 := pos h (eq1109 r) rfl
  let h1 := pos h (eq1108 r) rfl
  let h2 := pos h (eq1107 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3374 (r : Model) : Yes (asgn r) (seeds 3374) :=
  moveClause r 3374 (sparseMask 0x4c708a8) (by decide +kernel) fun h =>
  let h0 := neg h (eq613 r) rfl
  let h1 := pos h (eq1109 r) rfl
  h1 ⟨(fun x : q1108 r => r.q.forward 8 3 10 h0 x.2 (swap r 3 10 x.1)),(fun x : q1107 r => r.q.forward 8 3 9 h0 x.2 (swap r 3 9 x.1))⟩

theorem seed3375 (r : Model) : Yes (asgn r) (seeds 3375) :=
  moveClause r 3375 (sparseMask 0xc608a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1110 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.1

theorem seed3376 (r : Model) : Yes (asgn r) (seeds 3376) :=
  moveClause r 3376 (sparseMask 0x86608a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1110 r) rfl
  let h1 := pos h (eq1076 r) rfl
  h1 h0.2

theorem seed3377 (r : Model) : Yes (asgn r) (seeds 3377) :=
  moveClause r 3377 (sparseMask 0xc5086508aa) (by decide +kernel) fun h =>
  let h0 := pos h (eq1110 r) rfl
  let h1 := neg h (eq100 r) rfl
  let h2 := neg h (eq1076 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3378 (r : Model) : Yes (asgn r) (seeds 3378) :=
  moveClause r 3378 (sparseMask 0xca08ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq1111 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.1

theorem seed3379 (r : Model) : Yes (asgn r) (seeds 3379) :=
  moveClause r 3379 (sparseMask 0x86a08ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq1111 r) rfl
  let h1 := pos h (eq1078 r) rfl
  h1 h0.2

theorem seed3380 (r : Model) : Yes (asgn r) (seeds 3380) :=
  moveClause r 3380 (sparseMask 0xc9086908ac) (by decide +kernel) fun h =>
  let h0 := pos h (eq1111 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1078 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3381 (r : Model) : Yes (asgn r) (seeds 3381) :=
  moveClause r 3381 (sparseMask 0xce08ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq1112 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.1

theorem seed3382 (r : Model) : Yes (asgn r) (seeds 3382) :=
  moveClause r 3382 (sparseMask 0x86e08ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq1112 r) rfl
  let h1 := pos h (eq1080 r) rfl
  h1 h0.2

theorem seed3383 (r : Model) : Yes (asgn r) (seeds 3383) :=
  moveClause r 3383 (sparseMask 0xcd086d08ae) (by decide +kernel) fun h =>
  let h0 := pos h (eq1112 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq1080 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3384 (r : Model) : Yes (asgn r) (seeds 3384) :=
  moveClause r 3384 (sparseMask 0xd608af) (by decide +kernel) fun h =>
  let h0 := neg h (eq1113 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.1

theorem seed3385 (r : Model) : Yes (asgn r) (seeds 3385) :=
  moveClause r 3385 (sparseMask 0x87408af) (by decide +kernel) fun h =>
  let h0 := neg h (eq1113 r) rfl
  let h1 := pos h (eq1083 r) rfl
  h1 h0.2

theorem seed3386 (r : Model) : Yes (asgn r) (seeds 3386) :=
  moveClause r 3386 (sparseMask 0xd5087308b0) (by decide +kernel) fun h =>
  let h0 := pos h (eq1113 r) rfl
  let h1 := neg h (eq108 r) rfl
  let h2 := neg h (eq1083 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3387 (r : Model) : Yes (asgn r) (seeds 3387) :=
  moveClause r 3387 (sparseMask 0xda08b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1114 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.1

theorem seed3388 (r : Model) : Yes (asgn r) (seeds 3388) :=
  moveClause r 3388 (sparseMask 0x87a08b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1114 r) rfl
  let h1 := pos h (eq1086 r) rfl
  h1 h0.2

theorem seed3389 (r : Model) : Yes (asgn r) (seeds 3389) :=
  moveClause r 3389 (sparseMask 0xd9087908b2) (by decide +kernel) fun h =>
  let h0 := pos h (eq1114 r) rfl
  let h1 := neg h (eq110 r) rfl
  let h2 := neg h (eq1086 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3390 (r : Model) : Yes (asgn r) (seeds 3390) :=
  moveClause r 3390 (sparseMask 0x8b108b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1115 r) rfl
  let h1 := neg h (eq1114 r) rfl
  h0.1 h1

theorem seed3391 (r : Model) : Yes (asgn r) (seeds 3391) :=
  moveClause r 3391 (sparseMask 0x8af08b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1115 r) rfl
  let h1 := neg h (eq1113 r) rfl
  h0.2.1 h1

theorem seed3392 (r : Model) : Yes (asgn r) (seeds 3392) :=
  moveClause r 3392 (sparseMask 0x8ad08b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1115 r) rfl
  let h1 := neg h (eq1112 r) rfl
  h0.2.2.1 h1

theorem seed3393 (r : Model) : Yes (asgn r) (seeds 3393) :=
  moveClause r 3393 (sparseMask 0x8ab08b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1115 r) rfl
  let h1 := neg h (eq1111 r) rfl
  h0.2.2.2.1 h1

theorem seed3394 (r : Model) : Yes (asgn r) (seeds 3394) :=
  moveClause r 3394 (sparseMask 0x8a908b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1115 r) rfl
  let h1 := neg h (eq1110 r) rfl
  h0.2.2.2.2 h1

theorem seed3395 (r : Model) : Yes (asgn r) (seeds 3395) :=
  moveClause r 3395 (sparseMask 0x8aa08ac08ae08b008b208b4) (by decide +kernel) fun h =>
  let h0 := pos h (eq1115 r) rfl
  let h1 := pos h (eq1114 r) rfl
  let h2 := pos h (eq1113 r) rfl
  let h3 := pos h (eq1112 r) rfl
  let h4 := pos h (eq1111 r) rfl
  let h5 := pos h (eq1110 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed3396 (r : Model) : Yes (asgn r) (seeds 3396) :=
  moveClause r 3396 (sparseMask 0x4c708b4) (by decide +kernel) fun h =>
  let h0 := neg h (eq613 r) rfl
  let h1 := pos h (eq1115 r) rfl
  h1 ⟨(fun x : q1114 r => r.q.back 8 3 10 h0 x.1 ⟨(swap r 8 10 x.2.2),x.2.1⟩),(fun x : q1113 r => r.q.back 8 3 9 h0 x.1 ⟨(swap r 8 9 x.2.2),x.2.1⟩),(fun x : q1112 r => r.q.back 8 3 7 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1111 r => r.q.back 8 3 6 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1110 r => r.q.back 8 3 5 h0 x.1 ⟨x.2.2,x.2.1⟩)⟩

theorem seed3397 (r : Model) : Yes (asgn r) (seeds 3397) :=
  moveClause r 3397 (sparseMask 0xf205c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq742 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 (swap r 8 4 (r.q.sub 8 4 h0))

theorem seed3398 (r : Model) : Yes (asgn r) (seeds 3398) :=
  moveClause r 3398 (sparseMask 0x51905c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq742 r) rfl
  let h1 := neg h (eq654 r) rfl
  r.q.asymm 8 4 h0 h1

theorem seed3399 (r : Model) : Yes (asgn r) (seeds 3399) :=
  moveClause r 3399 (sparseMask 0xf1010b) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq122 r) rfl
  r.q.gap 8 4 h0 (swap r 4 8 h1)

theorem seed3400 (r : Model) : Yes (asgn r) (seeds 3400) :=
  moveClause r 3400 (sparseMask 0xf608b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1116 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.1

theorem seed3401 (r : Model) : Yes (asgn r) (seeds 3401) :=
  moveClause r 3401 (sparseMask 0x1a408b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1116 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2

theorem seed3402 (r : Model) : Yes (asgn r) (seeds 3402) :=
  moveClause r 3402 (sparseMask 0xf501a308b6) (by decide +kernel) fun h =>
  let h0 := pos h (eq1116 r) rfl
  let h1 := neg h (eq124 r) rfl
  let h2 := neg h (eq211 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3403 (r : Model) : Yes (asgn r) (seeds 3403) :=
  moveClause r 3403 (sparseMask 0xfa08b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1117 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.1

theorem seed3404 (r : Model) : Yes (asgn r) (seeds 3404) :=
  moveClause r 3404 (sparseMask 0x1a808b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1117 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2

theorem seed3405 (r : Model) : Yes (asgn r) (seeds 3405) :=
  moveClause r 3405 (sparseMask 0xf901a708b8) (by decide +kernel) fun h =>
  let h0 := pos h (eq1117 r) rfl
  let h1 := neg h (eq126 r) rfl
  let h2 := neg h (eq213 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3406 (r : Model) : Yes (asgn r) (seeds 3406) :=
  moveClause r 3406 (sparseMask 0x8b708b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1118 r) rfl
  let h1 := neg h (eq1117 r) rfl
  h0.1 h1

theorem seed3407 (r : Model) : Yes (asgn r) (seeds 3407) :=
  moveClause r 3407 (sparseMask 0x8b508b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1118 r) rfl
  let h1 := neg h (eq1116 r) rfl
  h0.2 h1

theorem seed3408 (r : Model) : Yes (asgn r) (seeds 3408) :=
  moveClause r 3408 (sparseMask 0x8b608b808ba) (by decide +kernel) fun h =>
  let h0 := pos h (eq1118 r) rfl
  let h1 := pos h (eq1117 r) rfl
  let h2 := pos h (eq1116 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3409 (r : Model) : Yes (asgn r) (seeds 3409) :=
  moveClause r 3409 (sparseMask 0x5c908ba) (by decide +kernel) fun h =>
  let h0 := neg h (eq742 r) rfl
  let h1 := pos h (eq1118 r) rfl
  h1 ⟨(fun x : q1117 r => r.q.forward 8 4 10 h0 x.2 (swap r 4 10 x.1)),(fun x : q1116 r => r.q.forward 8 4 9 h0 x.2 (swap r 4 9 x.1))⟩

theorem seed3410 (r : Model) : Yes (asgn r) (seeds 3410) :=
  moveClause r 3410 (sparseMask 0x10008bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1119 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.1

theorem seed3411 (r : Model) : Yes (asgn r) (seeds 3411) :=
  moveClause r 3411 (sparseMask 0x86608bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1119 r) rfl
  let h1 := pos h (eq1076 r) rfl
  h1 h0.2

theorem seed3412 (r : Model) : Yes (asgn r) (seeds 3412) :=
  moveClause r 3412 (sparseMask 0xff086508bc) (by decide +kernel) fun h =>
  let h0 := pos h (eq1119 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq1076 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3413 (r : Model) : Yes (asgn r) (seeds 3413) :=
  moveClause r 3413 (sparseMask 0x10408bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1120 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.1

theorem seed3414 (r : Model) : Yes (asgn r) (seeds 3414) :=
  moveClause r 3414 (sparseMask 0x86a08bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1120 r) rfl
  let h1 := pos h (eq1078 r) rfl
  h1 h0.2

theorem seed3415 (r : Model) : Yes (asgn r) (seeds 3415) :=
  moveClause r 3415 (sparseMask 0x103086908be) (by decide +kernel) fun h =>
  let h0 := pos h (eq1120 r) rfl
  let h1 := neg h (eq131 r) rfl
  let h2 := neg h (eq1078 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3416 (r : Model) : Yes (asgn r) (seeds 3416) :=
  moveClause r 3416 (sparseMask 0x10808bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1121 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.1

theorem seed3417 (r : Model) : Yes (asgn r) (seeds 3417) :=
  moveClause r 3417 (sparseMask 0x86e08bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1121 r) rfl
  let h1 := pos h (eq1080 r) rfl
  h1 h0.2

theorem seed3418 (r : Model) : Yes (asgn r) (seeds 3418) :=
  moveClause r 3418 (sparseMask 0x107086d08c0) (by decide +kernel) fun h =>
  let h0 := pos h (eq1121 r) rfl
  let h1 := neg h (eq133 r) rfl
  let h2 := neg h (eq1080 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3419 (r : Model) : Yes (asgn r) (seeds 3419) :=
  moveClause r 3419 (sparseMask 0x11008c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1122 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.1

end ElevenFiveSAT
