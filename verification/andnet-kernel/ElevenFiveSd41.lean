import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed7380 (r : Model) : Yes (asgn r) (seeds 7380) :=
  moveClause r 7380 (sparseMask 0x9c1207) (by decide +kernel) fun h =>
  let h0 := neg h (eq2332 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed7381 (r : Model) : Yes (asgn r) (seeds 7381) :=
  moveClause r 7381 (sparseMask 0xbc1207) (by decide +kernel) fun h =>
  let h0 := neg h (eq2332 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.2

theorem seed7382 (r : Model) : Yes (asgn r) (seeds 7382) :=
  moveClause r 7382 (sparseMask 0x271209) (by decide +kernel) fun h =>
  let h0 := neg h (eq2333 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed7383 (r : Model) : Yes (asgn r) (seeds 7383) :=
  moveClause r 7383 (sparseMask 0xa01209) (by decide +kernel) fun h =>
  let h0 := neg h (eq2333 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.1

theorem seed7384 (r : Model) : Yes (asgn r) (seeds 7384) :=
  moveClause r 7384 (sparseMask 0xc01209) (by decide +kernel) fun h =>
  let h0 := neg h (eq2333 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.2

theorem seed7386 (r : Model) : Yes (asgn r) (seeds 7386) :=
  moveClause r 7386 (sparseMask 0x22902470461) (by decide +kernel) fun h =>
  let h0 := neg h (eq278 r) rfl
  let h1 := neg h (eq293 r) rfl
  let h2 := neg h (eq562 r) rfl
  r.q.triangle 3 1 4 h0 h1 h2

theorem seed7388 (r : Model) : Yes (asgn r) (seeds 7388) :=
  moveClause r 7388 (sparseMask 0x9120b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2334 r) rfl
  let h1 := neg h (eq6 r) rfl
  h0.1 h1

theorem seed7389 (r : Model) : Yes (asgn r) (seeds 7389) :=
  moveClause r 7389 (sparseMask 0xac120b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2334 r) rfl
  let h1 := pos h (eq87 r) rfl
  h1 h0.2.1

theorem seed7390 (r : Model) : Yes (asgn r) (seeds 7390) :=
  moveClause r 7390 (sparseMask 0x100120b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2334 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2.2

theorem seed7391 (r : Model) : Yes (asgn r) (seeds 7391) :=
  moveClause r 7391 (sparseMask 0xb0120d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2335 r) rfl
  let h1 := pos h (eq89 r) rfl
  h1 h0.2.1

theorem seed7392 (r : Model) : Yes (asgn r) (seeds 7392) :=
  moveClause r 7392 (sparseMask 0x104120d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2335 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.2

theorem seed7393 (r : Model) : Yes (asgn r) (seeds 7393) :=
  moveClause r 7393 (sparseMask 0x15120f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2336 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.1 h1

theorem seed7394 (r : Model) : Yes (asgn r) (seeds 7394) :=
  moveClause r 7394 (sparseMask 0xb4120f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2336 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2.1

theorem seed7395 (r : Model) : Yes (asgn r) (seeds 7395) :=
  moveClause r 7395 (sparseMask 0x108120f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2336 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.2

theorem seed7396 (r : Model) : Yes (asgn r) (seeds 7396) :=
  moveClause r 7396 (sparseMask 0xb81211) (by decide +kernel) fun h =>
  let h0 := neg h (eq2337 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.1

theorem seed7397 (r : Model) : Yes (asgn r) (seeds 7397) :=
  moveClause r 7397 (sparseMask 0x10c1211) (by decide +kernel) fun h =>
  let h0 := neg h (eq2337 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.2

theorem seed7398 (r : Model) : Yes (asgn r) (seeds 7398) :=
  moveClause r 7398 (sparseMask 0x211213) (by decide +kernel) fun h =>
  let h0 := neg h (eq2338 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.1 h1

theorem seed7399 (r : Model) : Yes (asgn r) (seeds 7399) :=
  moveClause r 7399 (sparseMask 0xbc1213) (by decide +kernel) fun h =>
  let h0 := neg h (eq2338 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.1

theorem seed7400 (r : Model) : Yes (asgn r) (seeds 7400) :=
  moveClause r 7400 (sparseMask 0x1101213) (by decide +kernel) fun h =>
  let h0 := neg h (eq2338 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.2

theorem seed7401 (r : Model) : Yes (asgn r) (seeds 7401) :=
  moveClause r 7401 (sparseMask 0x271215) (by decide +kernel) fun h =>
  let h0 := neg h (eq2339 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed7402 (r : Model) : Yes (asgn r) (seeds 7402) :=
  moveClause r 7402 (sparseMask 0xc01215) (by decide +kernel) fun h =>
  let h0 := neg h (eq2339 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.1

theorem seed7403 (r : Model) : Yes (asgn r) (seeds 7403) :=
  moveClause r 7403 (sparseMask 0x1141215) (by decide +kernel) fun h =>
  let h0 := neg h (eq2339 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.2

theorem seed7406 (r : Model) : Yes (asgn r) (seeds 7406) :=
  moveClause r 7406 (sparseMask 0xf1217) (by decide +kernel) fun h =>
  let h0 := neg h (eq2340 r) rfl
  let h1 := neg h (eq9 r) rfl
  h0.1 h1

theorem seed7407 (r : Model) : Yes (asgn r) (seeds 7407) :=
  moveClause r 7407 (sparseMask 0xb01217) (by decide +kernel) fun h =>
  let h0 := neg h (eq2340 r) rfl
  let h1 := pos h (eq89 r) rfl
  h1 h0.2.1

theorem seed7408 (r : Model) : Yes (asgn r) (seeds 7408) :=
  moveClause r 7408 (sparseMask 0x1321217) (by decide +kernel) fun h =>
  let h0 := neg h (eq2340 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.2

theorem seed7409 (r : Model) : Yes (asgn r) (seeds 7409) :=
  moveClause r 7409 (sparseMask 0x151219) (by decide +kernel) fun h =>
  let h0 := neg h (eq2341 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.1 h1

theorem seed7410 (r : Model) : Yes (asgn r) (seeds 7410) :=
  moveClause r 7410 (sparseMask 0xb41219) (by decide +kernel) fun h =>
  let h0 := neg h (eq2341 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2.1

theorem seed7411 (r : Model) : Yes (asgn r) (seeds 7411) :=
  moveClause r 7411 (sparseMask 0x1361219) (by decide +kernel) fun h =>
  let h0 := neg h (eq2341 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.2

theorem seed7412 (r : Model) : Yes (asgn r) (seeds 7412) :=
  moveClause r 7412 (sparseMask 0x1b121b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2342 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed7413 (r : Model) : Yes (asgn r) (seeds 7413) :=
  moveClause r 7413 (sparseMask 0xb8121b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2342 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.1

theorem seed7414 (r : Model) : Yes (asgn r) (seeds 7414) :=
  moveClause r 7414 (sparseMask 0x13a121b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2342 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.2

theorem seed7415 (r : Model) : Yes (asgn r) (seeds 7415) :=
  moveClause r 7415 (sparseMask 0x21121d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2343 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.1 h1

theorem seed7416 (r : Model) : Yes (asgn r) (seeds 7416) :=
  moveClause r 7416 (sparseMask 0xbc121d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2343 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.1

theorem seed7417 (r : Model) : Yes (asgn r) (seeds 7417) :=
  moveClause r 7417 (sparseMask 0x13e121d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2343 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.2

theorem seed7418 (r : Model) : Yes (asgn r) (seeds 7418) :=
  moveClause r 7418 (sparseMask 0x27121f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2344 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed7419 (r : Model) : Yes (asgn r) (seeds 7419) :=
  moveClause r 7419 (sparseMask 0xc0121f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2344 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.1

theorem seed7420 (r : Model) : Yes (asgn r) (seeds 7420) :=
  moveClause r 7420 (sparseMask 0x142121f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2344 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.2

theorem seed7422 (r : Model) : Yes (asgn r) (seeds 7422) :=
  moveClause r 7422 (sparseMask 0x1e302290499) (by decide +kernel) fun h =>
  let h0 := neg h (eq278 r) rfl
  let h1 := neg h (eq243 r) rfl
  let h2 := neg h (eq590 r) rfl
  r.q.triangle 3 1 6 h0 h1 h2

theorem seed7424 (r : Model) : Yes (asgn r) (seeds 7424) :=
  moveClause r 7424 (sparseMask 0x151221) (by decide +kernel) fun h =>
  let h0 := neg h (eq2345 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.1 h1

theorem seed7425 (r : Model) : Yes (asgn r) (seeds 7425) :=
  moveClause r 7425 (sparseMask 0xb41221) (by decide +kernel) fun h =>
  let h0 := neg h (eq2345 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2.1

theorem seed7426 (r : Model) : Yes (asgn r) (seeds 7426) :=
  moveClause r 7426 (sparseMask 0x15e1221) (by decide +kernel) fun h =>
  let h0 := neg h (eq2345 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.2

theorem seed7427 (r : Model) : Yes (asgn r) (seeds 7427) :=
  moveClause r 7427 (sparseMask 0x1b1223) (by decide +kernel) fun h =>
  let h0 := neg h (eq2346 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed7428 (r : Model) : Yes (asgn r) (seeds 7428) :=
  moveClause r 7428 (sparseMask 0xb81223) (by decide +kernel) fun h =>
  let h0 := neg h (eq2346 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.1

theorem seed7429 (r : Model) : Yes (asgn r) (seeds 7429) :=
  moveClause r 7429 (sparseMask 0x1621223) (by decide +kernel) fun h =>
  let h0 := neg h (eq2346 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.2

theorem seed7430 (r : Model) : Yes (asgn r) (seeds 7430) :=
  moveClause r 7430 (sparseMask 0x211225) (by decide +kernel) fun h =>
  let h0 := neg h (eq2347 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.1 h1

theorem seed7431 (r : Model) : Yes (asgn r) (seeds 7431) :=
  moveClause r 7431 (sparseMask 0xbc1225) (by decide +kernel) fun h =>
  let h0 := neg h (eq2347 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.1

theorem seed7432 (r : Model) : Yes (asgn r) (seeds 7432) :=
  moveClause r 7432 (sparseMask 0x1661225) (by decide +kernel) fun h =>
  let h0 := neg h (eq2347 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.2

theorem seed7433 (r : Model) : Yes (asgn r) (seeds 7433) :=
  moveClause r 7433 (sparseMask 0x271227) (by decide +kernel) fun h =>
  let h0 := neg h (eq2348 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed7434 (r : Model) : Yes (asgn r) (seeds 7434) :=
  moveClause r 7434 (sparseMask 0xc01227) (by decide +kernel) fun h =>
  let h0 := neg h (eq2348 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.1

theorem seed7435 (r : Model) : Yes (asgn r) (seeds 7435) :=
  moveClause r 7435 (sparseMask 0x16a1227) (by decide +kernel) fun h =>
  let h0 := neg h (eq2348 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.2

theorem seed7437 (r : Model) : Yes (asgn r) (seeds 7437) :=
  moveClause r 7437 (sparseMask 0x1e9022904b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq278 r) rfl
  let h1 := neg h (eq246 r) rfl
  let h2 := neg h (eq602 r) rfl
  r.q.triangle 3 1 7 h0 h1 h2

theorem seed7439 (r : Model) : Yes (asgn r) (seeds 7439) :=
  moveClause r 7439 (sparseMask 0x1b1229) (by decide +kernel) fun h =>
  let h0 := neg h (eq2349 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed7440 (r : Model) : Yes (asgn r) (seeds 7440) :=
  moveClause r 7440 (sparseMask 0xb81229) (by decide +kernel) fun h =>
  let h0 := neg h (eq2349 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.1

theorem seed7441 (r : Model) : Yes (asgn r) (seeds 7441) :=
  moveClause r 7441 (sparseMask 0x1841229) (by decide +kernel) fun h =>
  let h0 := neg h (eq2349 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed7442 (r : Model) : Yes (asgn r) (seeds 7442) :=
  moveClause r 7442 (sparseMask 0x21122b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2350 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.1 h1

theorem seed7443 (r : Model) : Yes (asgn r) (seeds 7443) :=
  moveClause r 7443 (sparseMask 0xbc122b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2350 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.1

theorem seed7444 (r : Model) : Yes (asgn r) (seeds 7444) :=
  moveClause r 7444 (sparseMask 0x188122b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2350 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed7445 (r : Model) : Yes (asgn r) (seeds 7445) :=
  moveClause r 7445 (sparseMask 0x27122d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2351 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed7446 (r : Model) : Yes (asgn r) (seeds 7446) :=
  moveClause r 7446 (sparseMask 0xc0122d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2351 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.1

theorem seed7447 (r : Model) : Yes (asgn r) (seeds 7447) :=
  moveClause r 7447 (sparseMask 0x18c122d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2351 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed7450 (r : Model) : Yes (asgn r) (seeds 7450) :=
  moveClause r 7450 (sparseMask 0x21122f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2352 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.1 h1

theorem seed7451 (r : Model) : Yes (asgn r) (seeds 7451) :=
  moveClause r 7451 (sparseMask 0xbc122f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2352 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.1

theorem seed7452 (r : Model) : Yes (asgn r) (seeds 7452) :=
  moveClause r 7452 (sparseMask 0x1a4122f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2352 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed7453 (r : Model) : Yes (asgn r) (seeds 7453) :=
  moveClause r 7453 (sparseMask 0x271231) (by decide +kernel) fun h =>
  let h0 := neg h (eq2353 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed7454 (r : Model) : Yes (asgn r) (seeds 7454) :=
  moveClause r 7454 (sparseMask 0xc01231) (by decide +kernel) fun h =>
  let h0 := neg h (eq2353 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.1

theorem seed7455 (r : Model) : Yes (asgn r) (seeds 7455) :=
  moveClause r 7455 (sparseMask 0x1a81231) (by decide +kernel) fun h =>
  let h0 := neg h (eq2353 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed7457 (r : Model) : Yes (asgn r) (seeds 7457) :=
  moveClause r 7457 (sparseMask 0x1f5022904db) (by decide +kernel) fun h =>
  let h0 := neg h (eq278 r) rfl
  let h1 := neg h (eq252 r) rfl
  let h2 := neg h (eq623 r) rfl
  r.q.triangle 3 1 9 h0 h1 h2

theorem seed7459 (r : Model) : Yes (asgn r) (seeds 7459) :=
  moveClause r 7459 (sparseMask 0x271233) (by decide +kernel) fun h =>
  let h0 := neg h (eq2354 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed7460 (r : Model) : Yes (asgn r) (seeds 7460) :=
  moveClause r 7460 (sparseMask 0xc01233) (by decide +kernel) fun h =>
  let h0 := neg h (eq2354 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.1

theorem seed7461 (r : Model) : Yes (asgn r) (seeds 7461) :=
  moveClause r 7461 (sparseMask 0x1be1233) (by decide +kernel) fun h =>
  let h0 := neg h (eq2354 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed7463 (r : Model) : Yes (asgn r) (seeds 7463) :=
  moveClause r 7463 (sparseMask 0x1fb022904eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq278 r) rfl
  let h1 := neg h (eq255 r) rfl
  let h2 := neg h (eq631 r) rfl
  r.q.triangle 3 1 10 h0 h1 h2

theorem seed7467 (r : Model) : Yes (asgn r) (seeds 7467) :=
  moveClause r 7467 (sparseMask 0x81235) (by decide +kernel) fun h =>
  let h0 := neg h (eq2355 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed7468 (r : Model) : Yes (asgn r) (seeds 7468) :=
  moveClause r 7468 (sparseMask 0xe1237) (by decide +kernel) fun h =>
  let h0 := neg h (eq2356 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed7469 (r : Model) : Yes (asgn r) (seeds 7469) :=
  moveClause r 7469 (sparseMask 0xb01237) (by decide +kernel) fun h =>
  let h0 := neg h (eq2356 r) rfl
  let h1 := pos h (eq89 r) rfl
  h1 h0.2.2

theorem seed7470 (r : Model) : Yes (asgn r) (seeds 7470) :=
  moveClause r 7470 (sparseMask 0x141239) (by decide +kernel) fun h =>
  let h0 := neg h (eq2357 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed7471 (r : Model) : Yes (asgn r) (seeds 7471) :=
  moveClause r 7471 (sparseMask 0xb41239) (by decide +kernel) fun h =>
  let h0 := neg h (eq2357 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2.2

theorem seed7472 (r : Model) : Yes (asgn r) (seeds 7472) :=
  moveClause r 7472 (sparseMask 0x7d123b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2358 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed7473 (r : Model) : Yes (asgn r) (seeds 7473) :=
  moveClause r 7473 (sparseMask 0x1a123b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2358 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed7474 (r : Model) : Yes (asgn r) (seeds 7474) :=
  moveClause r 7474 (sparseMask 0xb8123b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2358 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.2

theorem seed7475 (r : Model) : Yes (asgn r) (seeds 7475) :=
  moveClause r 7475 (sparseMask 0x81123d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2359 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed7476 (r : Model) : Yes (asgn r) (seeds 7476) :=
  moveClause r 7476 (sparseMask 0x20123d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2359 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed7477 (r : Model) : Yes (asgn r) (seeds 7477) :=
  moveClause r 7477 (sparseMask 0xbc123d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2359 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.2

theorem seed7478 (r : Model) : Yes (asgn r) (seeds 7478) :=
  moveClause r 7478 (sparseMask 0x85123f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2360 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed7479 (r : Model) : Yes (asgn r) (seeds 7479) :=
  moveClause r 7479 (sparseMask 0x26123f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2360 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.2.1

theorem seed7480 (r : Model) : Yes (asgn r) (seeds 7480) :=
  moveClause r 7480 (sparseMask 0xc0123f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2360 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.2

theorem seed7483 (r : Model) : Yes (asgn r) (seeds 7483) :=
  moveClause r 7483 (sparseMask 0x2e1241) (by decide +kernel) fun h =>
  let h0 := neg h (eq2361 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed7484 (r : Model) : Yes (asgn r) (seeds 7484) :=
  moveClause r 7484 (sparseMask 0x381243) (by decide +kernel) fun h =>
  let h0 := neg h (eq2362 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed7485 (r : Model) : Yes (asgn r) (seeds 7485) :=
  moveClause r 7485 (sparseMask 0x791245) (by decide +kernel) fun h =>
  let h0 := neg h (eq2363 r) rfl
  let h1 := neg h (eq62 r) rfl
  h0.1 h1

theorem seed7486 (r : Model) : Yes (asgn r) (seeds 7486) :=
  moveClause r 7486 (sparseMask 0x421245) (by decide +kernel) fun h =>
  let h0 := neg h (eq2363 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed7487 (r : Model) : Yes (asgn r) (seeds 7487) :=
  moveClause r 7487 (sparseMask 0xb41245) (by decide +kernel) fun h =>
  let h0 := neg h (eq2363 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2.2

theorem seed7488 (r : Model) : Yes (asgn r) (seeds 7488) :=
  moveClause r 7488 (sparseMask 0x7d1247) (by decide +kernel) fun h =>
  let h0 := neg h (eq2364 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed7489 (r : Model) : Yes (asgn r) (seeds 7489) :=
  moveClause r 7489 (sparseMask 0x4c1247) (by decide +kernel) fun h =>
  let h0 := neg h (eq2364 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed7490 (r : Model) : Yes (asgn r) (seeds 7490) :=
  moveClause r 7490 (sparseMask 0xb81247) (by decide +kernel) fun h =>
  let h0 := neg h (eq2364 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.2

theorem seed7491 (r : Model) : Yes (asgn r) (seeds 7491) :=
  moveClause r 7491 (sparseMask 0x811249) (by decide +kernel) fun h =>
  let h0 := neg h (eq2365 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed7492 (r : Model) : Yes (asgn r) (seeds 7492) :=
  moveClause r 7492 (sparseMask 0x561249) (by decide +kernel) fun h =>
  let h0 := neg h (eq2365 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed7493 (r : Model) : Yes (asgn r) (seeds 7493) :=
  moveClause r 7493 (sparseMask 0xbc1249) (by decide +kernel) fun h =>
  let h0 := neg h (eq2365 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.2

theorem seed7494 (r : Model) : Yes (asgn r) (seeds 7494) :=
  moveClause r 7494 (sparseMask 0x85124b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2366 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed7495 (r : Model) : Yes (asgn r) (seeds 7495) :=
  moveClause r 7495 (sparseMask 0x60124b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2366 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed7496 (r : Model) : Yes (asgn r) (seeds 7496) :=
  moveClause r 7496 (sparseMask 0xc0124b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2366 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.2

theorem seed7499 (r : Model) : Yes (asgn r) (seeds 7499) :=
  moveClause r 7499 (sparseMask 0x71124d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2367 r) rfl
  let h1 := neg h (eq58 r) rfl
  h0.1 h1

theorem seed7500 (r : Model) : Yes (asgn r) (seeds 7500) :=
  moveClause r 7500 (sparseMask 0xac124d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2367 r) rfl
  let h1 := pos h (eq87 r) rfl
  h1 h0.2.1

theorem seed7501 (r : Model) : Yes (asgn r) (seeds 7501) :=
  moveClause r 7501 (sparseMask 0x75124f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2368 r) rfl
  let h1 := neg h (eq60 r) rfl
  h0.1 h1

theorem seed7502 (r : Model) : Yes (asgn r) (seeds 7502) :=
  moveClause r 7502 (sparseMask 0xb0124f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2368 r) rfl
  let h1 := pos h (eq89 r) rfl
  h1 h0.2.1

theorem seed7503 (r : Model) : Yes (asgn r) (seeds 7503) :=
  moveClause r 7503 (sparseMask 0x104124f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2368 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.2

theorem seed7504 (r : Model) : Yes (asgn r) (seeds 7504) :=
  moveClause r 7504 (sparseMask 0xb41251) (by decide +kernel) fun h =>
  let h0 := neg h (eq2369 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2.1

theorem seed7505 (r : Model) : Yes (asgn r) (seeds 7505) :=
  moveClause r 7505 (sparseMask 0x1081251) (by decide +kernel) fun h =>
  let h0 := neg h (eq2369 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.2

theorem seed7506 (r : Model) : Yes (asgn r) (seeds 7506) :=
  moveClause r 7506 (sparseMask 0x7d1253) (by decide +kernel) fun h =>
  let h0 := neg h (eq2370 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed7507 (r : Model) : Yes (asgn r) (seeds 7507) :=
  moveClause r 7507 (sparseMask 0xb81253) (by decide +kernel) fun h =>
  let h0 := neg h (eq2370 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.1

theorem seed7508 (r : Model) : Yes (asgn r) (seeds 7508) :=
  moveClause r 7508 (sparseMask 0x10c1253) (by decide +kernel) fun h =>
  let h0 := neg h (eq2370 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.2

theorem seed7509 (r : Model) : Yes (asgn r) (seeds 7509) :=
  moveClause r 7509 (sparseMask 0x811255) (by decide +kernel) fun h =>
  let h0 := neg h (eq2371 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed7510 (r : Model) : Yes (asgn r) (seeds 7510) :=
  moveClause r 7510 (sparseMask 0xbc1255) (by decide +kernel) fun h =>
  let h0 := neg h (eq2371 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.1

theorem seed7511 (r : Model) : Yes (asgn r) (seeds 7511) :=
  moveClause r 7511 (sparseMask 0x1101255) (by decide +kernel) fun h =>
  let h0 := neg h (eq2371 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.2

theorem seed7512 (r : Model) : Yes (asgn r) (seeds 7512) :=
  moveClause r 7512 (sparseMask 0x851257) (by decide +kernel) fun h =>
  let h0 := neg h (eq2372 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed7513 (r : Model) : Yes (asgn r) (seeds 7513) :=
  moveClause r 7513 (sparseMask 0xc01257) (by decide +kernel) fun h =>
  let h0 := neg h (eq2372 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.1

theorem seed7514 (r : Model) : Yes (asgn r) (seeds 7514) :=
  moveClause r 7514 (sparseMask 0x1141257) (by decide +kernel) fun h =>
  let h0 := neg h (eq2372 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.2

theorem seed7516 (r : Model) : Yes (asgn r) (seeds 7516) :=
  moveClause r 7516 (sparseMask 0x2f10337047f) (by decide +kernel) fun h =>
  let h0 := neg h (eq413 r) rfl
  let h1 := neg h (eq378 r) rfl
  let h2 := neg h (eq577 r) rfl
  r.q.triangle 3 2 5 h0 h1 h2

theorem seed7518 (r : Model) : Yes (asgn r) (seeds 7518) :=
  moveClause r 7518 (sparseMask 0x751259) (by decide +kernel) fun h =>
  let h0 := neg h (eq2373 r) rfl
  let h1 := neg h (eq60 r) rfl
  h0.1 h1

theorem seed7519 (r : Model) : Yes (asgn r) (seeds 7519) :=
  moveClause r 7519 (sparseMask 0xb01259) (by decide +kernel) fun h =>
  let h0 := neg h (eq2373 r) rfl
  let h1 := pos h (eq89 r) rfl
  h1 h0.2.1

theorem seed7520 (r : Model) : Yes (asgn r) (seeds 7520) :=
  moveClause r 7520 (sparseMask 0x1321259) (by decide +kernel) fun h =>
  let h0 := neg h (eq2373 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.2

theorem seed7521 (r : Model) : Yes (asgn r) (seeds 7521) :=
  moveClause r 7521 (sparseMask 0x79125b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2374 r) rfl
  let h1 := neg h (eq62 r) rfl
  h0.1 h1

theorem seed7522 (r : Model) : Yes (asgn r) (seeds 7522) :=
  moveClause r 7522 (sparseMask 0xb4125b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2374 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2.1

theorem seed7523 (r : Model) : Yes (asgn r) (seeds 7523) :=
  moveClause r 7523 (sparseMask 0x136125b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2374 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.2

theorem seed7524 (r : Model) : Yes (asgn r) (seeds 7524) :=
  moveClause r 7524 (sparseMask 0x7d125d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2375 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed7525 (r : Model) : Yes (asgn r) (seeds 7525) :=
  moveClause r 7525 (sparseMask 0xb8125d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2375 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.1

theorem seed7526 (r : Model) : Yes (asgn r) (seeds 7526) :=
  moveClause r 7526 (sparseMask 0x13a125d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2375 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.2

theorem seed7527 (r : Model) : Yes (asgn r) (seeds 7527) :=
  moveClause r 7527 (sparseMask 0x81125f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2376 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed7528 (r : Model) : Yes (asgn r) (seeds 7528) :=
  moveClause r 7528 (sparseMask 0xbc125f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2376 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.1

theorem seed7529 (r : Model) : Yes (asgn r) (seeds 7529) :=
  moveClause r 7529 (sparseMask 0x13e125f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2376 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.2

theorem seed7530 (r : Model) : Yes (asgn r) (seeds 7530) :=
  moveClause r 7530 (sparseMask 0x851261) (by decide +kernel) fun h =>
  let h0 := neg h (eq2377 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed7531 (r : Model) : Yes (asgn r) (seeds 7531) :=
  moveClause r 7531 (sparseMask 0xc01261) (by decide +kernel) fun h =>
  let h0 := neg h (eq2377 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.1

theorem seed7532 (r : Model) : Yes (asgn r) (seeds 7532) :=
  moveClause r 7532 (sparseMask 0x1421261) (by decide +kernel) fun h =>
  let h0 := neg h (eq2377 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.2

theorem seed7534 (r : Model) : Yes (asgn r) (seeds 7534) :=
  moveClause r 7534 (sparseMask 0x2f703370499) (by decide +kernel) fun h =>
  let h0 := neg h (eq413 r) rfl
  let h1 := neg h (eq381 r) rfl
  let h2 := neg h (eq590 r) rfl
  r.q.triangle 3 2 6 h0 h1 h2

theorem seed7536 (r : Model) : Yes (asgn r) (seeds 7536) :=
  moveClause r 7536 (sparseMask 0x791263) (by decide +kernel) fun h =>
  let h0 := neg h (eq2378 r) rfl
  let h1 := neg h (eq62 r) rfl
  h0.1 h1

theorem seed7537 (r : Model) : Yes (asgn r) (seeds 7537) :=
  moveClause r 7537 (sparseMask 0xb41263) (by decide +kernel) fun h =>
  let h0 := neg h (eq2378 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2.1

theorem seed7538 (r : Model) : Yes (asgn r) (seeds 7538) :=
  moveClause r 7538 (sparseMask 0x15e1263) (by decide +kernel) fun h =>
  let h0 := neg h (eq2378 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.2

theorem seed7539 (r : Model) : Yes (asgn r) (seeds 7539) :=
  moveClause r 7539 (sparseMask 0x7d1265) (by decide +kernel) fun h =>
  let h0 := neg h (eq2379 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed7540 (r : Model) : Yes (asgn r) (seeds 7540) :=
  moveClause r 7540 (sparseMask 0xb81265) (by decide +kernel) fun h =>
  let h0 := neg h (eq2379 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.1

theorem seed7541 (r : Model) : Yes (asgn r) (seeds 7541) :=
  moveClause r 7541 (sparseMask 0x1621265) (by decide +kernel) fun h =>
  let h0 := neg h (eq2379 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.2

theorem seed7542 (r : Model) : Yes (asgn r) (seeds 7542) :=
  moveClause r 7542 (sparseMask 0x811267) (by decide +kernel) fun h =>
  let h0 := neg h (eq2380 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed7543 (r : Model) : Yes (asgn r) (seeds 7543) :=
  moveClause r 7543 (sparseMask 0xbc1267) (by decide +kernel) fun h =>
  let h0 := neg h (eq2380 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.1

theorem seed7544 (r : Model) : Yes (asgn r) (seeds 7544) :=
  moveClause r 7544 (sparseMask 0x1661267) (by decide +kernel) fun h =>
  let h0 := neg h (eq2380 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.2

theorem seed7545 (r : Model) : Yes (asgn r) (seeds 7545) :=
  moveClause r 7545 (sparseMask 0x851269) (by decide +kernel) fun h =>
  let h0 := neg h (eq2381 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed7546 (r : Model) : Yes (asgn r) (seeds 7546) :=
  moveClause r 7546 (sparseMask 0xc01269) (by decide +kernel) fun h =>
  let h0 := neg h (eq2381 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.1

theorem seed7547 (r : Model) : Yes (asgn r) (seeds 7547) :=
  moveClause r 7547 (sparseMask 0x16a1269) (by decide +kernel) fun h =>
  let h0 := neg h (eq2381 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.2

theorem seed7549 (r : Model) : Yes (asgn r) (seeds 7549) :=
  moveClause r 7549 (sparseMask 0x2fd033704b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq413 r) rfl
  let h1 := neg h (eq384 r) rfl
  let h2 := neg h (eq602 r) rfl
  r.q.triangle 3 2 7 h0 h1 h2

theorem seed7551 (r : Model) : Yes (asgn r) (seeds 7551) :=
  moveClause r 7551 (sparseMask 0x7d126b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2382 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed7552 (r : Model) : Yes (asgn r) (seeds 7552) :=
  moveClause r 7552 (sparseMask 0xb8126b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2382 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.1

theorem seed7553 (r : Model) : Yes (asgn r) (seeds 7553) :=
  moveClause r 7553 (sparseMask 0x184126b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2382 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed7554 (r : Model) : Yes (asgn r) (seeds 7554) :=
  moveClause r 7554 (sparseMask 0x81126d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2383 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed7555 (r : Model) : Yes (asgn r) (seeds 7555) :=
  moveClause r 7555 (sparseMask 0xbc126d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2383 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.1

theorem seed7556 (r : Model) : Yes (asgn r) (seeds 7556) :=
  moveClause r 7556 (sparseMask 0x188126d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2383 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed7557 (r : Model) : Yes (asgn r) (seeds 7557) :=
  moveClause r 7557 (sparseMask 0x85126f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2384 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed7558 (r : Model) : Yes (asgn r) (seeds 7558) :=
  moveClause r 7558 (sparseMask 0xc0126f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2384 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.1

theorem seed7559 (r : Model) : Yes (asgn r) (seeds 7559) :=
  moveClause r 7559 (sparseMask 0x18c126f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2384 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

end ElevenFiveSAT
