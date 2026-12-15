import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed9360 (r : Model) : Yes (asgn r) (seeds 9360) :=
  moveClause r 9360 (sparseMask 0x12c16ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq3037 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed9362 (r : Model) : Yes (asgn r) (seeds 9362) :=
  moveClause r 9362 (sparseMask 0x900ff024a) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq6 r) rfl
  let h2 := pos h (eq294 r) rfl
  h2 (swap r 4 1 (r.q.mono 5 4 1 h0 (swap r 1 5 h1)))

theorem seed9363 (r : Model) : Yes (asgn r) (seeds 9363) :=
  moveClause r 9363 (sparseMask 0xff02470269) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq310 r) rfl
  let h2 := neg h (eq293 r) rfl
  r.q.route 5 4 1 h0 h1 h2

theorem seed9365 (r : Model) : Yes (asgn r) (seeds 9365) :=
  moveClause r 9365 (sparseMask 0x3816f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3038 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed9366 (r : Model) : Yes (asgn r) (seeds 9366) :=
  moveClause r 9366 (sparseMask 0x11c16f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3038 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2.2

theorem seed9367 (r : Model) : Yes (asgn r) (seeds 9367) :=
  moveClause r 9367 (sparseMask 0x12016f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3039 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed9368 (r : Model) : Yes (asgn r) (seeds 9368) :=
  moveClause r 9368 (sparseMask 0x4c16f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3040 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed9369 (r : Model) : Yes (asgn r) (seeds 9369) :=
  moveClause r 9369 (sparseMask 0x12416f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3040 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed9370 (r : Model) : Yes (asgn r) (seeds 9370) :=
  moveClause r 9370 (sparseMask 0x12816f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3041 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed9371 (r : Model) : Yes (asgn r) (seeds 9371) :=
  moveClause r 9371 (sparseMask 0x6016f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3042 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed9372 (r : Model) : Yes (asgn r) (seeds 9372) :=
  moveClause r 9372 (sparseMask 0x12c16f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3042 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed9374 (r : Model) : Yes (asgn r) (seeds 9374) :=
  moveClause r 9374 (sparseMask 0x7100ff0358) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq58 r) rfl
  let h2 := pos h (eq429 r) rfl
  h2 (swap r 4 2 (r.q.mono 5 4 2 h0 (swap r 2 5 h1)))

theorem seed9375 (r : Model) : Yes (asgn r) (seeds 9375) :=
  moveClause r 9375 (sparseMask 0xff03550377) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq445 r) rfl
  let h2 := neg h (eq428 r) rfl
  r.q.route 5 4 2 h0 h1 h2

theorem seed9376 (r : Model) : Yes (asgn r) (seeds 9376) :=
  moveClause r 9376 (sparseMask 0xab00ff0460) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq87 r) rfl
  let h2 := pos h (eq561 r) rfl
  h2 (swap r 4 3 (r.q.mono 5 4 3 h0 (swap r 3 5 h1)))

theorem seed9377 (r : Model) : Yes (asgn r) (seeds 9377) :=
  moveClause r 9377 (sparseMask 0xff045d047f) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq577 r) rfl
  let h2 := neg h (eq560 r) rfl
  r.q.route 5 4 3 h0 h1 h2

theorem seed9379 (r : Model) : Yes (asgn r) (seeds 9379) :=
  moveClause r 9379 (sparseMask 0x11c16fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3048 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2.2

theorem seed9380 (r : Model) : Yes (asgn r) (seeds 9380) :=
  moveClause r 9380 (sparseMask 0xce16fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3049 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.1

theorem seed9381 (r : Model) : Yes (asgn r) (seeds 9381) :=
  moveClause r 9381 (sparseMask 0x12416ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq3050 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed9382 (r : Model) : Yes (asgn r) (seeds 9382) :=
  moveClause r 9382 (sparseMask 0x1281701) (by decide +kernel) fun h =>
  let h0 := neg h (eq3051 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed9383 (r : Model) : Yes (asgn r) (seeds 9383) :=
  moveClause r 9383 (sparseMask 0x12c1703) (by decide +kernel) fun h =>
  let h0 := neg h (eq3052 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed9385 (r : Model) : Yes (asgn r) (seeds 9385) :=
  moveClause r 9385 (sparseMask 0xea00ff011b) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq143 r) rfl
  let h2 := pos h (eq118 r) rfl
  h2 ((r.q.mono 5 4 6 h0 h1))

theorem seed9386 (r : Model) : Yes (asgn r) (seeds 9386) :=
  moveClause r 9386 (sparseMask 0xff059b0607) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq773 r) rfl
  let h2 := neg h (eq719 r) rfl
  r.q.route 5 4 6 h0 h1 h2

theorem seed9388 (r : Model) : Yes (asgn r) (seeds 9388) :=
  moveClause r 9388 (sparseMask 0x1201705) (by decide +kernel) fun h =>
  let h0 := neg h (eq3053 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.1

theorem seed9389 (r : Model) : Yes (asgn r) (seeds 9389) :=
  moveClause r 9389 (sparseMask 0x15e1705) (by decide +kernel) fun h =>
  let h0 := neg h (eq3053 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.2

theorem seed9390 (r : Model) : Yes (asgn r) (seeds 9390) :=
  moveClause r 9390 (sparseMask 0x1241707) (by decide +kernel) fun h =>
  let h0 := neg h (eq3054 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.1

theorem seed9391 (r : Model) : Yes (asgn r) (seeds 9391) :=
  moveClause r 9391 (sparseMask 0x1281709) (by decide +kernel) fun h =>
  let h0 := neg h (eq3055 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.1

theorem seed9392 (r : Model) : Yes (asgn r) (seeds 9392) :=
  moveClause r 9392 (sparseMask 0x12c170b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3056 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.1

theorem seed9394 (r : Model) : Yes (asgn r) (seeds 9394) :=
  moveClause r 9394 (sparseMask 0xee00ff011f) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq145 r) rfl
  let h2 := pos h (eq120 r) rfl
  h2 ((r.q.mono 5 4 7 h0 h1))

theorem seed9395 (r : Model) : Yes (asgn r) (seeds 9395) :=
  moveClause r 9395 (sparseMask 0xff05b3060d) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq776 r) rfl
  let h2 := neg h (eq731 r) rfl
  r.q.route 5 4 7 h0 h1 h2

theorem seed9397 (r : Model) : Yes (asgn r) (seeds 9397) :=
  moveClause r 9397 (sparseMask 0x124170d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3057 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.1

theorem seed9398 (r : Model) : Yes (asgn r) (seeds 9398) :=
  moveClause r 9398 (sparseMask 0x128170f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3058 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.1

theorem seed9399 (r : Model) : Yes (asgn r) (seeds 9399) :=
  moveClause r 9399 (sparseMask 0x12c1711) (by decide +kernel) fun h =>
  let h0 := neg h (eq3059 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.1

theorem seed9401 (r : Model) : Yes (asgn r) (seeds 9401) :=
  moveClause r 9401 (sparseMask 0xf200ff0123) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq147 r) rfl
  let h2 := pos h (eq122 r) rfl
  h2 ((r.q.mono 5 4 8 h0 h1))

theorem seed9402 (r : Model) : Yes (asgn r) (seeds 9402) :=
  moveClause r 9402 (sparseMask 0xff05c90613) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq779 r) rfl
  let h2 := neg h (eq742 r) rfl
  r.q.route 5 4 8 h0 h1 h2

theorem seed9404 (r : Model) : Yes (asgn r) (seeds 9404) :=
  moveClause r 9404 (sparseMask 0xf600ff0127) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq149 r) rfl
  let h2 := pos h (eq124 r) rfl
  h2 ((r.q.mono 5 4 9 h0 h1))

theorem seed9405 (r : Model) : Yes (asgn r) (seeds 9405) :=
  moveClause r 9405 (sparseMask 0xff05dd0619) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq782 r) rfl
  let h2 := neg h (eq752 r) rfl
  r.q.route 5 4 9 h0 h1 h2

theorem seed9406 (r : Model) : Yes (asgn r) (seeds 9406) :=
  moveClause r 9406 (sparseMask 0x51f058106c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq706 r) rfl
  let h1 := neg h (eq657 r) rfl
  let h2 := neg h (eq867 r) rfl
  r.q.triangle 5 4 9 h0 h1 h2

theorem seed9408 (r : Model) : Yes (asgn r) (seeds 9408) :=
  moveClause r 9408 (sparseMask 0xf91713) (by decide +kernel) fun h =>
  let h0 := neg h (eq3062 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed9409 (r : Model) : Yes (asgn r) (seeds 9409) :=
  moveClause r 9409 (sparseMask 0x1be1713) (by decide +kernel) fun h =>
  let h0 := neg h (eq3062 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed9411 (r : Model) : Yes (asgn r) (seeds 9411) :=
  moveClause r 9411 (sparseMask 0xfa00ff012b) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq151 r) rfl
  let h2 := pos h (eq126 r) rfl
  h2 ((r.q.mono 5 4 10 h0 h1))

theorem seed9412 (r : Model) : Yes (asgn r) (seeds 9412) :=
  moveClause r 9412 (sparseMask 0xff05ed061f) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq785 r) rfl
  let h2 := neg h (eq760 r) rfl
  r.q.route 5 4 10 h0 h1 h2

theorem seed9415 (r : Model) : Yes (asgn r) (seeds 9415) :=
  moveClause r 9415 (sparseMask 0x3101470607) (by decide +kernel) fun h =>
  let h0 := neg h (eq773 r) rfl
  let h1 := neg h (eq165 r) rfl
  let h2 := neg h (eq26 r) rfl
  r.q.triangle 5 6 0 h0 h1 h2

theorem seed9417 (r : Model) : Yes (asgn r) (seeds 9417) :=
  moveClause r 9417 (sparseMask 0x141715) (by decide +kernel) fun h =>
  let h0 := neg h (eq3063 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed9418 (r : Model) : Yes (asgn r) (seeds 9418) :=
  moveClause r 9418 (sparseMask 0x1201715) (by decide +kernel) fun h =>
  let h0 := neg h (eq3063 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed9419 (r : Model) : Yes (asgn r) (seeds 9419) :=
  moveClause r 9419 (sparseMask 0x1a1717) (by decide +kernel) fun h =>
  let h0 := neg h (eq3064 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed9420 (r : Model) : Yes (asgn r) (seeds 9420) :=
  moveClause r 9420 (sparseMask 0x1241717) (by decide +kernel) fun h =>
  let h0 := neg h (eq3064 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed9421 (r : Model) : Yes (asgn r) (seeds 9421) :=
  moveClause r 9421 (sparseMask 0x201719) (by decide +kernel) fun h =>
  let h0 := neg h (eq3065 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed9422 (r : Model) : Yes (asgn r) (seeds 9422) :=
  moveClause r 9422 (sparseMask 0x1281719) (by decide +kernel) fun h =>
  let h0 := neg h (eq3065 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed9423 (r : Model) : Yes (asgn r) (seeds 9423) :=
  moveClause r 9423 (sparseMask 0x12c171b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3066 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed9425 (r : Model) : Yes (asgn r) (seeds 9425) :=
  moveClause r 9425 (sparseMask 0x1dd02830607) (by decide +kernel) fun h =>
  let h0 := neg h (eq773 r) rfl
  let h1 := neg h (eq323 r) rfl
  let h2 := neg h (eq240 r) rfl
  r.q.triangle 5 6 1 h0 h1 h2

theorem seed9427 (r : Model) : Yes (asgn r) (seeds 9427) :=
  moveClause r 9427 (sparseMask 0x42171d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3067 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed9428 (r : Model) : Yes (asgn r) (seeds 9428) :=
  moveClause r 9428 (sparseMask 0x120171d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3067 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed9429 (r : Model) : Yes (asgn r) (seeds 9429) :=
  moveClause r 9429 (sparseMask 0x4c171f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3068 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed9430 (r : Model) : Yes (asgn r) (seeds 9430) :=
  moveClause r 9430 (sparseMask 0x124171f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3068 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed9431 (r : Model) : Yes (asgn r) (seeds 9431) :=
  moveClause r 9431 (sparseMask 0x1281721) (by decide +kernel) fun h =>
  let h0 := neg h (eq3069 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed9432 (r : Model) : Yes (asgn r) (seeds 9432) :=
  moveClause r 9432 (sparseMask 0x1571723) (by decide +kernel) fun h =>
  let h0 := neg h (eq3070 r) rfl
  let h1 := neg h (eq173 r) rfl
  h0.1 h1

theorem seed9433 (r : Model) : Yes (asgn r) (seeds 9433) :=
  moveClause r 9433 (sparseMask 0x601723) (by decide +kernel) fun h =>
  let h0 := neg h (eq3070 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed9434 (r : Model) : Yes (asgn r) (seeds 9434) :=
  moveClause r 9434 (sparseMask 0x12c1723) (by decide +kernel) fun h =>
  let h0 := neg h (eq3070 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed9436 (r : Model) : Yes (asgn r) (seeds 9436) :=
  moveClause r 9436 (sparseMask 0x2f103910607) (by decide +kernel) fun h =>
  let h0 := neg h (eq773 r) rfl
  let h1 := neg h (eq458 r) rfl
  let h2 := neg h (eq378 r) rfl
  r.q.triangle 5 6 2 h0 h1 h2

theorem seed9438 (r : Model) : Yes (asgn r) (seeds 9438) :=
  moveClause r 9438 (sparseMask 0x941725) (by decide +kernel) fun h =>
  let h0 := neg h (eq3071 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed9439 (r : Model) : Yes (asgn r) (seeds 9439) :=
  moveClause r 9439 (sparseMask 0x1201725) (by decide +kernel) fun h =>
  let h0 := neg h (eq3071 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed9440 (r : Model) : Yes (asgn r) (seeds 9440) :=
  moveClause r 9440 (sparseMask 0x14f1727) (by decide +kernel) fun h =>
  let h0 := neg h (eq3072 r) rfl
  let h1 := neg h (eq169 r) rfl
  h0.1 h1

theorem seed9441 (r : Model) : Yes (asgn r) (seeds 9441) :=
  moveClause r 9441 (sparseMask 0x1241727) (by decide +kernel) fun h =>
  let h0 := neg h (eq3072 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed9442 (r : Model) : Yes (asgn r) (seeds 9442) :=
  moveClause r 9442 (sparseMask 0x9c1729) (by decide +kernel) fun h =>
  let h0 := neg h (eq3073 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed9443 (r : Model) : Yes (asgn r) (seeds 9443) :=
  moveClause r 9443 (sparseMask 0x1281729) (by decide +kernel) fun h =>
  let h0 := neg h (eq3073 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed9444 (r : Model) : Yes (asgn r) (seeds 9444) :=
  moveClause r 9444 (sparseMask 0xa0172b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3074 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.1

theorem seed9445 (r : Model) : Yes (asgn r) (seeds 9445) :=
  moveClause r 9445 (sparseMask 0x12c172b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3074 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed9447 (r : Model) : Yes (asgn r) (seeds 9447) :=
  moveClause r 9447 (sparseMask 0x3ff04990607) (by decide +kernel) fun h =>
  let h0 := neg h (eq773 r) rfl
  let h1 := neg h (eq590 r) rfl
  let h2 := neg h (eq513 r) rfl
  r.q.triangle 5 6 3 h0 h1 h2

theorem seed9448 (r : Model) : Yes (asgn r) (seeds 9448) :=
  moveClause r 9448 (sparseMask 0xce172d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3075 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.1

theorem seed9449 (r : Model) : Yes (asgn r) (seeds 9449) :=
  moveClause r 9449 (sparseMask 0x120172d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3075 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed9450 (r : Model) : Yes (asgn r) (seeds 9450) :=
  moveClause r 9450 (sparseMask 0xd2172f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3076 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.1

theorem seed9451 (r : Model) : Yes (asgn r) (seeds 9451) :=
  moveClause r 9451 (sparseMask 0x124172f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3076 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed9452 (r : Model) : Yes (asgn r) (seeds 9452) :=
  moveClause r 9452 (sparseMask 0x1281731) (by decide +kernel) fun h =>
  let h0 := neg h (eq3077 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed9453 (r : Model) : Yes (asgn r) (seeds 9453) :=
  moveClause r 9453 (sparseMask 0x12c1733) (by decide +kernel) fun h =>
  let h0 := neg h (eq3078 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed9456 (r : Model) : Yes (asgn r) (seeds 9456) :=
  moveClause r 9456 (sparseMask 0x1201735) (by decide +kernel) fun h =>
  let h0 := neg h (eq3079 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed9457 (r : Model) : Yes (asgn r) (seeds 9457) :=
  moveClause r 9457 (sparseMask 0x1241737) (by decide +kernel) fun h =>
  let h0 := neg h (eq3080 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed9458 (r : Model) : Yes (asgn r) (seeds 9458) :=
  moveClause r 9458 (sparseMask 0x1281739) (by decide +kernel) fun h =>
  let h0 := neg h (eq3081 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed9459 (r : Model) : Yes (asgn r) (seeds 9459) :=
  moveClause r 9459 (sparseMask 0x12c173b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3082 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed9461 (r : Model) : Yes (asgn r) (seeds 9461) :=
  moveClause r 9461 (sparseMask 0x607069d06eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq773 r) rfl
  let h1 := neg h (eq887 r) rfl
  let h2 := neg h (eq848 r) rfl
  r.q.triangle 5 6 7 h0 h1 h2

theorem seed9463 (r : Model) : Yes (asgn r) (seeds 9463) :=
  moveClause r 9463 (sparseMask 0x124173d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3083 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.1

theorem seed9464 (r : Model) : Yes (asgn r) (seeds 9464) :=
  moveClause r 9464 (sparseMask 0x184173d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3083 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed9465 (r : Model) : Yes (asgn r) (seeds 9465) :=
  moveClause r 9465 (sparseMask 0x128173f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3084 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.1

theorem seed9466 (r : Model) : Yes (asgn r) (seeds 9466) :=
  moveClause r 9466 (sparseMask 0x188173f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3084 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed9467 (r : Model) : Yes (asgn r) (seeds 9467) :=
  moveClause r 9467 (sparseMask 0x12c1741) (by decide +kernel) fun h =>
  let h0 := neg h (eq3085 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.1

theorem seed9468 (r : Model) : Yes (asgn r) (seeds 9468) :=
  moveClause r 9468 (sparseMask 0x18c1741) (by decide +kernel) fun h =>
  let h0 := neg h (eq3085 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed9471 (r : Model) : Yes (asgn r) (seeds 9471) :=
  moveClause r 9471 (sparseMask 0x60706b106f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq773 r) rfl
  let h1 := neg h (eq890 r) rfl
  let h2 := neg h (eq858 r) rfl
  r.q.triangle 5 6 8 h0 h1 h2

theorem seed9473 (r : Model) : Yes (asgn r) (seeds 9473) :=
  moveClause r 9473 (sparseMask 0x1a41743) (by decide +kernel) fun h =>
  let h0 := neg h (eq3086 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed9474 (r : Model) : Yes (asgn r) (seeds 9474) :=
  moveClause r 9474 (sparseMask 0x12c1745) (by decide +kernel) fun h =>
  let h0 := neg h (eq3087 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.1

theorem seed9477 (r : Model) : Yes (asgn r) (seeds 9477) :=
  moveClause r 9477 (sparseMask 0x60706c306f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq773 r) rfl
  let h1 := neg h (eq893 r) rfl
  let h2 := neg h (eq867 r) rfl
  r.q.triangle 5 6 9 h0 h1 h2

theorem seed9479 (r : Model) : Yes (asgn r) (seeds 9479) :=
  moveClause r 9479 (sparseMask 0x12c1747) (by decide +kernel) fun h =>
  let h0 := neg h (eq3088 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.1

theorem seed9482 (r : Model) : Yes (asgn r) (seeds 9482) :=
  moveClause r 9482 (sparseMask 0x60706d106fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq773 r) rfl
  let h1 := neg h (eq896 r) rfl
  let h2 := neg h (eq874 r) rfl
  r.q.triangle 5 6 10 h0 h1 h2

theorem seed9486 (r : Model) : Yes (asgn r) (seeds 9486) :=
  moveClause r 9486 (sparseMask 0x31016f060d) (by decide +kernel) fun h =>
  let h0 := neg h (eq776 r) rfl
  let h1 := neg h (eq185 r) rfl
  let h2 := neg h (eq26 r) rfl
  r.q.triangle 5 7 0 h0 h1 h2

theorem seed9488 (r : Model) : Yes (asgn r) (seeds 9488) :=
  moveClause r 9488 (sparseMask 0xe1749) (by decide +kernel) fun h =>
  let h0 := neg h (eq3089 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed9489 (r : Model) : Yes (asgn r) (seeds 9489) :=
  moveClause r 9489 (sparseMask 0x1a174b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3090 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed9490 (r : Model) : Yes (asgn r) (seeds 9490) :=
  moveClause r 9490 (sparseMask 0x124174b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3090 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed9491 (r : Model) : Yes (asgn r) (seeds 9491) :=
  moveClause r 9491 (sparseMask 0x20174d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3091 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed9492 (r : Model) : Yes (asgn r) (seeds 9492) :=
  moveClause r 9492 (sparseMask 0x128174d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3091 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed9493 (r : Model) : Yes (asgn r) (seeds 9493) :=
  moveClause r 9493 (sparseMask 0x12c174f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3092 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed9495 (r : Model) : Yes (asgn r) (seeds 9495) :=
  moveClause r 9495 (sparseMask 0x1dd029b060d) (by decide +kernel) fun h =>
  let h0 := neg h (eq776 r) rfl
  let h1 := neg h (eq335 r) rfl
  let h2 := neg h (eq240 r) rfl
  r.q.triangle 5 7 1 h0 h1 h2

theorem seed9497 (r : Model) : Yes (asgn r) (seeds 9497) :=
  moveClause r 9497 (sparseMask 0x381751) (by decide +kernel) fun h =>
  let h0 := neg h (eq3093 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed9498 (r : Model) : Yes (asgn r) (seeds 9498) :=
  moveClause r 9498 (sparseMask 0x4c1753) (by decide +kernel) fun h =>
  let h0 := neg h (eq3094 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed9499 (r : Model) : Yes (asgn r) (seeds 9499) :=
  moveClause r 9499 (sparseMask 0x1241753) (by decide +kernel) fun h =>
  let h0 := neg h (eq3094 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed9500 (r : Model) : Yes (asgn r) (seeds 9500) :=
  moveClause r 9500 (sparseMask 0x1281755) (by decide +kernel) fun h =>
  let h0 := neg h (eq3095 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed9501 (r : Model) : Yes (asgn r) (seeds 9501) :=
  moveClause r 9501 (sparseMask 0x601757) (by decide +kernel) fun h =>
  let h0 := neg h (eq3096 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed9502 (r : Model) : Yes (asgn r) (seeds 9502) :=
  moveClause r 9502 (sparseMask 0x12c1757) (by decide +kernel) fun h =>
  let h0 := neg h (eq3096 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed9505 (r : Model) : Yes (asgn r) (seeds 9505) :=
  moveClause r 9505 (sparseMask 0x901759) (by decide +kernel) fun h =>
  let h0 := neg h (eq3097 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed9506 (r : Model) : Yes (asgn r) (seeds 9506) :=
  moveClause r 9506 (sparseMask 0x175175b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3098 r) rfl
  let h1 := neg h (eq188 r) rfl
  h0.1 h1

theorem seed9507 (r : Model) : Yes (asgn r) (seeds 9507) :=
  moveClause r 9507 (sparseMask 0x98175b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3098 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.1

theorem seed9508 (r : Model) : Yes (asgn r) (seeds 9508) :=
  moveClause r 9508 (sparseMask 0x124175b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3098 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed9509 (r : Model) : Yes (asgn r) (seeds 9509) :=
  moveClause r 9509 (sparseMask 0x9c175d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3099 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed9510 (r : Model) : Yes (asgn r) (seeds 9510) :=
  moveClause r 9510 (sparseMask 0x128175d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3099 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed9511 (r : Model) : Yes (asgn r) (seeds 9511) :=
  moveClause r 9511 (sparseMask 0xa0175f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3100 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.1

theorem seed9512 (r : Model) : Yes (asgn r) (seeds 9512) :=
  moveClause r 9512 (sparseMask 0x12c175f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3100 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed9515 (r : Model) : Yes (asgn r) (seeds 9515) :=
  moveClause r 9515 (sparseMask 0x14b1761) (by decide +kernel) fun h =>
  let h0 := neg h (eq3101 r) rfl
  let h1 := neg h (eq167 r) rfl
  h0.1 h1

theorem seed9516 (r : Model) : Yes (asgn r) (seeds 9516) :=
  moveClause r 9516 (sparseMask 0xca1761) (by decide +kernel) fun h =>
  let h0 := neg h (eq3101 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.1

theorem seed9517 (r : Model) : Yes (asgn r) (seeds 9517) :=
  moveClause r 9517 (sparseMask 0x11c1761) (by decide +kernel) fun h =>
  let h0 := neg h (eq3101 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2.2

theorem seed9518 (r : Model) : Yes (asgn r) (seeds 9518) :=
  moveClause r 9518 (sparseMask 0xd21763) (by decide +kernel) fun h =>
  let h0 := neg h (eq3102 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.1

theorem seed9519 (r : Model) : Yes (asgn r) (seeds 9519) :=
  moveClause r 9519 (sparseMask 0x1241763) (by decide +kernel) fun h =>
  let h0 := neg h (eq3102 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed9520 (r : Model) : Yes (asgn r) (seeds 9520) :=
  moveClause r 9520 (sparseMask 0xd61765) (by decide +kernel) fun h =>
  let h0 := neg h (eq3103 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.1

theorem seed9521 (r : Model) : Yes (asgn r) (seeds 9521) :=
  moveClause r 9521 (sparseMask 0x1281765) (by decide +kernel) fun h =>
  let h0 := neg h (eq3103 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed9522 (r : Model) : Yes (asgn r) (seeds 9522) :=
  moveClause r 9522 (sparseMask 0xda1767) (by decide +kernel) fun h =>
  let h0 := neg h (eq3104 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.1

theorem seed9523 (r : Model) : Yes (asgn r) (seeds 9523) :=
  moveClause r 9523 (sparseMask 0x12c1767) (by decide +kernel) fun h =>
  let h0 := neg h (eq3104 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed9525 (r : Model) : Yes (asgn r) (seeds 9525) :=
  moveClause r 9525 (sparseMask 0x50705b3060d) (by decide +kernel) fun h =>
  let h0 := neg h (eq776 r) rfl
  let h1 := neg h (eq731 r) rfl
  let h2 := neg h (eq645 r) rfl
  r.q.triangle 5 7 4 h0 h1 h2

theorem seed9526 (r : Model) : Yes (asgn r) (seeds 9526) :=
  moveClause r 9526 (sparseMask 0x60d06870771) (by decide +kernel) fun h =>
  let h0 := neg h (eq776 r) rfl
  let h1 := neg h (eq954 r) rfl
  let h2 := neg h (eq837 r) rfl
  r.q.triangle 5 7 6 h0 h1 h2

theorem seed9528 (r : Model) : Yes (asgn r) (seeds 9528) :=
  moveClause r 9528 (sparseMask 0x1241769) (by decide +kernel) fun h =>
  let h0 := neg h (eq3109 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.1

theorem seed9529 (r : Model) : Yes (asgn r) (seeds 9529) :=
  moveClause r 9529 (sparseMask 0x1621769) (by decide +kernel) fun h =>
  let h0 := neg h (eq3109 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.2

theorem seed9530 (r : Model) : Yes (asgn r) (seeds 9530) :=
  moveClause r 9530 (sparseMask 0x128176b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3110 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.1

theorem seed9531 (r : Model) : Yes (asgn r) (seeds 9531) :=
  moveClause r 9531 (sparseMask 0x166176b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3110 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.2

theorem seed9532 (r : Model) : Yes (asgn r) (seeds 9532) :=
  moveClause r 9532 (sparseMask 0x12c176d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3111 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.1

theorem seed9533 (r : Model) : Yes (asgn r) (seeds 9533) :=
  moveClause r 9533 (sparseMask 0x16a176d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3111 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.2

theorem seed9536 (r : Model) : Yes (asgn r) (seeds 9536) :=
  moveClause r 9536 (sparseMask 0x60d06b107b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq776 r) rfl
  let h1 := neg h (eq990 r) rfl
  let h2 := neg h (eq858 r) rfl
  r.q.triangle 5 7 8 h0 h1 h2

theorem seed9538 (r : Model) : Yes (asgn r) (seeds 9538) :=
  moveClause r 9538 (sparseMask 0x179176f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3112 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.1 h1

theorem seed9539 (r : Model) : Yes (asgn r) (seeds 9539) :=
  moveClause r 9539 (sparseMask 0x1a81771) (by decide +kernel) fun h =>
  let h0 := neg h (eq3113 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

end ElevenFiveSAT
