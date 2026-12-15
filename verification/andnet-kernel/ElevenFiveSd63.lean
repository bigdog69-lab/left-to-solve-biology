import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed11345 (r : Model) : Yes (asgn r) (seeds 11345) :=
  moveClause r 11345 (sparseMask 0x81bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3727 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed11346 (r : Model) : Yes (asgn r) (seeds 11346) :=
  moveClause r 11346 (sparseMask 0xe1bc9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3728 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed11347 (r : Model) : Yes (asgn r) (seeds 11347) :=
  moveClause r 11347 (sparseMask 0x1a1bcb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3729 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed11348 (r : Model) : Yes (asgn r) (seeds 11348) :=
  moveClause r 11348 (sparseMask 0x201bcd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3730 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed11351 (r : Model) : Yes (asgn r) (seeds 11351) :=
  moveClause r 11351 (sparseMask 0x2e1bcf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3731 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed11352 (r : Model) : Yes (asgn r) (seeds 11352) :=
  moveClause r 11352 (sparseMask 0x381bd1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3732 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed11353 (r : Model) : Yes (asgn r) (seeds 11353) :=
  moveClause r 11353 (sparseMask 0x1761bd3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3733 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11354 (r : Model) : Yes (asgn r) (seeds 11354) :=
  moveClause r 11354 (sparseMask 0x17a1bd5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3734 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed11357 (r : Model) : Yes (asgn r) (seeds 11357) :=
  moveClause r 11357 (sparseMask 0x8c1bd7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3735 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed11358 (r : Model) : Yes (asgn r) (seeds 11358) :=
  moveClause r 11358 (sparseMask 0x901bd9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3736 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed11359 (r : Model) : Yes (asgn r) (seeds 11359) :=
  moveClause r 11359 (sparseMask 0x19d1bdb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3737 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed11360 (r : Model) : Yes (asgn r) (seeds 11360) :=
  moveClause r 11360 (sparseMask 0x1761bdb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3737 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11361 (r : Model) : Yes (asgn r) (seeds 11361) :=
  moveClause r 11361 (sparseMask 0x1b71bdd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3738 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed11362 (r : Model) : Yes (asgn r) (seeds 11362) :=
  moveClause r 11362 (sparseMask 0x9c1bdd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3738 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed11363 (r : Model) : Yes (asgn r) (seeds 11363) :=
  moveClause r 11363 (sparseMask 0x17a1bdd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3738 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed11365 (r : Model) : Yes (asgn r) (seeds 11365) :=
  moveClause r 11365 (sparseMask 0x40b04eb07c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq996 r) rfl
  let h1 := neg h (eq631 r) rfl
  let h2 := neg h (eq519 r) rfl
  r.q.triangle 7 10 3 h0 h1 h2

theorem seed11367 (r : Model) : Yes (asgn r) (seeds 11367) :=
  moveClause r 11367 (sparseMask 0xc61bdf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3739 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.1

theorem seed11368 (r : Model) : Yes (asgn r) (seeds 11368) :=
  moveClause r 11368 (sparseMask 0x14c1be1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3740 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed11369 (r : Model) : Yes (asgn r) (seeds 11369) :=
  moveClause r 11369 (sparseMask 0x1761be3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3741 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11370 (r : Model) : Yes (asgn r) (seeds 11370) :=
  moveClause r 11370 (sparseMask 0xd61be5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3742 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.1

theorem seed11371 (r : Model) : Yes (asgn r) (seeds 11371) :=
  moveClause r 11371 (sparseMask 0x17a1be5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3742 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed11373 (r : Model) : Yes (asgn r) (seeds 11373) :=
  moveClause r 11373 (sparseMask 0x51305ed07c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq996 r) rfl
  let h1 := neg h (eq760 r) rfl
  let h2 := neg h (eq651 r) rfl
  r.q.triangle 7 10 4 h0 h1 h2

theorem seed11375 (r : Model) : Yes (asgn r) (seeds 11375) :=
  moveClause r 11375 (sparseMask 0x1201be7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3743 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed11376 (r : Model) : Yes (asgn r) (seeds 11376) :=
  moveClause r 11376 (sparseMask 0x1041be9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3744 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.1

theorem seed11377 (r : Model) : Yes (asgn r) (seeds 11377) :=
  moveClause r 11377 (sparseMask 0x14c1be9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3744 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed11378 (r : Model) : Yes (asgn r) (seeds 11378) :=
  moveClause r 11378 (sparseMask 0x19d1beb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3745 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed11379 (r : Model) : Yes (asgn r) (seeds 11379) :=
  moveClause r 11379 (sparseMask 0x1761beb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3745 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11380 (r : Model) : Yes (asgn r) (seeds 11380) :=
  moveClause r 11380 (sparseMask 0x1b71bed) (by decide +kernel) fun h =>
  let h0 := neg h (eq3746 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed11381 (r : Model) : Yes (asgn r) (seeds 11381) :=
  moveClause r 11381 (sparseMask 0x1101bed) (by decide +kernel) fun h =>
  let h0 := neg h (eq3746 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.1

theorem seed11384 (r : Model) : Yes (asgn r) (seeds 11384) :=
  moveClause r 11384 (sparseMask 0x1321bef) (by decide +kernel) fun h =>
  let h0 := neg h (eq3747 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.1

theorem seed11385 (r : Model) : Yes (asgn r) (seeds 11385) :=
  moveClause r 11385 (sparseMask 0x1761bf1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3748 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11386 (r : Model) : Yes (asgn r) (seeds 11386) :=
  moveClause r 11386 (sparseMask 0x17a1bf3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3749 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed11389 (r : Model) : Yes (asgn r) (seeds 11389) :=
  moveClause r 11389 (sparseMask 0x1761bf5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3750 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11390 (r : Model) : Yes (asgn r) (seeds 11390) :=
  moveClause r 11390 (sparseMask 0x1b71bf7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3751 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed11391 (r : Model) : Yes (asgn r) (seeds 11391) :=
  moveClause r 11391 (sparseMask 0x1661bf7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3751 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.1

theorem seed11394 (r : Model) : Yes (asgn r) (seeds 11394) :=
  moveClause r 11394 (sparseMask 0x1b71bf9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3752 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed11395 (r : Model) : Yes (asgn r) (seeds 11395) :=
  moveClause r 11395 (sparseMask 0x17a1bf9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3752 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.1

theorem seed11401 (r : Model) : Yes (asgn r) (seeds 11401) :=
  moveClause r 11401 0x5000008 (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq15 r) rfl
  let h2 := pos h (eq3 r) rfl
  h2 ((r.q.mono 8 0 1 h0 (swap r 1 8 h1)))

theorem seed11402 (r : Model) : Yes (asgn r) (seeds 11402) :=
  moveClause r 11402 (sparseMask 0x5001902b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq346 r) rfl
  let h2 := neg h (eq4 r) rfl
  r.q.route 8 0 1 h0 h1 h2

theorem seed11404 (r : Model) : Yes (asgn r) (seeds 11404) :=
  moveClause r 11404 (sparseMask 0x2e1bfb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3753 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed11405 (r : Model) : Yes (asgn r) (seeds 11405) :=
  moveClause r 11405 (sparseMask 0x381bfd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3754 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed11406 (r : Model) : Yes (asgn r) (seeds 11406) :=
  moveClause r 11406 (sparseMask 0x421bff) (by decide +kernel) fun h =>
  let h0 := neg h (eq3755 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed11407 (r : Model) : Yes (asgn r) (seeds 11407) :=
  moveClause r 11407 (sparseMask 0x1761bff) (by decide +kernel) fun h =>
  let h0 := neg h (eq3755 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11408 (r : Model) : Yes (asgn r) (seeds 11408) :=
  moveClause r 11408 (sparseMask 0x571c01) (by decide +kernel) fun h =>
  let h0 := neg h (eq3756 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

theorem seed11409 (r : Model) : Yes (asgn r) (seeds 11409) :=
  moveClause r 11409 (sparseMask 0x561c01) (by decide +kernel) fun h =>
  let h0 := neg h (eq3756 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed11410 (r : Model) : Yes (asgn r) (seeds 11410) :=
  moveClause r 11410 (sparseMask 0x19a1c01) (by decide +kernel) fun h =>
  let h0 := neg h (eq3756 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11411 (r : Model) : Yes (asgn r) (seeds 11411) :=
  moveClause r 11411 (sparseMask 0x611c03) (by decide +kernel) fun h =>
  let h0 := neg h (eq3757 r) rfl
  let h1 := neg h (eq50 r) rfl
  h0.1 h1

theorem seed11412 (r : Model) : Yes (asgn r) (seeds 11412) :=
  moveClause r 11412 (sparseMask 0x601c03) (by decide +kernel) fun h =>
  let h0 := neg h (eq3757 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed11413 (r : Model) : Yes (asgn r) (seeds 11413) :=
  moveClause r 11413 (sparseMask 0x19e1c03) (by decide +kernel) fun h =>
  let h0 := neg h (eq3757 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11415 (r : Model) : Yes (asgn r) (seeds 11415) :=
  moveClause r 11415 (sparseMask 0x19006e007d) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq64 r) rfl
  let h2 := pos h (eq56 r) rfl
  h2 ((r.q.mono 8 0 2 h0 (swap r 2 8 h1)))

theorem seed11416 (r : Model) : Yes (asgn r) (seeds 11416) :=
  moveClause r 11416 (sparseMask 0x19006f03bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq481 r) rfl
  let h2 := neg h (eq57 r) rfl
  r.q.route 8 0 2 h0 h1 h2

theorem seed11418 (r : Model) : Yes (asgn r) (seeds 11418) :=
  moveClause r 11418 (sparseMask 0x2f1c05) (by decide +kernel) fun h =>
  let h0 := neg h (eq3758 r) rfl
  let h1 := neg h (eq25 r) rfl
  h0.1 h1

theorem seed11419 (r : Model) : Yes (asgn r) (seeds 11419) :=
  moveClause r 11419 (sparseMask 0x8c1c05) (by decide +kernel) fun h =>
  let h0 := neg h (eq3758 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed11420 (r : Model) : Yes (asgn r) (seeds 11420) :=
  moveClause r 11420 (sparseMask 0x1241c05) (by decide +kernel) fun h =>
  let h0 := neg h (eq3758 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed11421 (r : Model) : Yes (asgn r) (seeds 11421) :=
  moveClause r 11421 (sparseMask 0x391c07) (by decide +kernel) fun h =>
  let h0 := neg h (eq3759 r) rfl
  let h1 := neg h (eq30 r) rfl
  h0.1 h1

theorem seed11422 (r : Model) : Yes (asgn r) (seeds 11422) :=
  moveClause r 11422 (sparseMask 0x901c07) (by decide +kernel) fun h =>
  let h0 := neg h (eq3759 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed11423 (r : Model) : Yes (asgn r) (seeds 11423) :=
  moveClause r 11423 (sparseMask 0x1501c07) (by decide +kernel) fun h =>
  let h0 := neg h (eq3759 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed11424 (r : Model) : Yes (asgn r) (seeds 11424) :=
  moveClause r 11424 (sparseMask 0x1761c09) (by decide +kernel) fun h =>
  let h0 := neg h (eq3760 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11425 (r : Model) : Yes (asgn r) (seeds 11425) :=
  moveClause r 11425 (sparseMask 0x9c1c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3761 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed11426 (r : Model) : Yes (asgn r) (seeds 11426) :=
  moveClause r 11426 (sparseMask 0x19a1c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3761 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11427 (r : Model) : Yes (asgn r) (seeds 11427) :=
  moveClause r 11427 (sparseMask 0xa01c0d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3762 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.1

theorem seed11428 (r : Model) : Yes (asgn r) (seeds 11428) :=
  moveClause r 11428 (sparseMask 0x19e1c0d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3762 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11430 (r : Model) : Yes (asgn r) (seeds 11430) :=
  moveClause r 11430 (sparseMask 0x1900a800b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq93 r) rfl
  let h2 := pos h (eq85 r) rfl
  h2 ((r.q.mono 8 0 3 h0 (swap r 3 8 h1)))

theorem seed11431 (r : Model) : Yes (asgn r) (seeds 11431) :=
  moveClause r 11431 (sparseMask 0x1900a904c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq613 r) rfl
  let h2 := neg h (eq86 r) rfl
  r.q.route 8 0 3 h0 h1 h2

theorem seed11433 (r : Model) : Yes (asgn r) (seeds 11433) :=
  moveClause r 11433 (sparseMask 0xc61c0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3763 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.1

theorem seed11434 (r : Model) : Yes (asgn r) (seeds 11434) :=
  moveClause r 11434 (sparseMask 0x1241c0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3763 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed11435 (r : Model) : Yes (asgn r) (seeds 11435) :=
  moveClause r 11435 (sparseMask 0x391c11) (by decide +kernel) fun h =>
  let h0 := neg h (eq3764 r) rfl
  let h1 := neg h (eq30 r) rfl
  h0.1 h1

theorem seed11436 (r : Model) : Yes (asgn r) (seeds 11436) :=
  moveClause r 11436 (sparseMask 0xca1c11) (by decide +kernel) fun h =>
  let h0 := neg h (eq3764 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.1

theorem seed11437 (r : Model) : Yes (asgn r) (seeds 11437) :=
  moveClause r 11437 (sparseMask 0x1501c11) (by decide +kernel) fun h =>
  let h0 := neg h (eq3764 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed11438 (r : Model) : Yes (asgn r) (seeds 11438) :=
  moveClause r 11438 (sparseMask 0x431c13) (by decide +kernel) fun h =>
  let h0 := neg h (eq3765 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.1 h1

theorem seed11439 (r : Model) : Yes (asgn r) (seeds 11439) :=
  moveClause r 11439 (sparseMask 0xce1c13) (by decide +kernel) fun h =>
  let h0 := neg h (eq3765 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.1

theorem seed11440 (r : Model) : Yes (asgn r) (seeds 11440) :=
  moveClause r 11440 (sparseMask 0x1761c13) (by decide +kernel) fun h =>
  let h0 := neg h (eq3765 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11441 (r : Model) : Yes (asgn r) (seeds 11441) :=
  moveClause r 11441 (sparseMask 0x571c15) (by decide +kernel) fun h =>
  let h0 := neg h (eq3766 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

theorem seed11442 (r : Model) : Yes (asgn r) (seeds 11442) :=
  moveClause r 11442 (sparseMask 0xd61c15) (by decide +kernel) fun h =>
  let h0 := neg h (eq3766 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.1

theorem seed11443 (r : Model) : Yes (asgn r) (seeds 11443) :=
  moveClause r 11443 (sparseMask 0x19a1c15) (by decide +kernel) fun h =>
  let h0 := neg h (eq3766 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11444 (r : Model) : Yes (asgn r) (seeds 11444) :=
  moveClause r 11444 (sparseMask 0xda1c17) (by decide +kernel) fun h =>
  let h0 := neg h (eq3767 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.1

theorem seed11445 (r : Model) : Yes (asgn r) (seeds 11445) :=
  moveClause r 11445 (sparseMask 0x19e1c17) (by decide +kernel) fun h =>
  let h0 := neg h (eq3767 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11447 (r : Model) : Yes (asgn r) (seeds 11447) :=
  moveClause r 11447 (sparseMask 0x1900e200f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq122 r) rfl
  let h2 := pos h (eq114 r) rfl
  h2 ((r.q.mono 8 0 4 h0 (swap r 4 8 h1)))

theorem seed11448 (r : Model) : Yes (asgn r) (seeds 11448) :=
  moveClause r 11448 (sparseMask 0x1900e305c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq742 r) rfl
  let h2 := neg h (eq115 r) rfl
  r.q.route 8 0 4 h0 h1 h2

theorem seed11450 (r : Model) : Yes (asgn r) (seeds 11450) :=
  moveClause r 11450 (sparseMask 0x1001c19) (by decide +kernel) fun h =>
  let h0 := neg h (eq3768 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2.1

theorem seed11451 (r : Model) : Yes (asgn r) (seeds 11451) :=
  moveClause r 11451 (sparseMask 0x1241c19) (by decide +kernel) fun h =>
  let h0 := neg h (eq3768 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed11452 (r : Model) : Yes (asgn r) (seeds 11452) :=
  moveClause r 11452 (sparseMask 0x391c1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3769 r) rfl
  let h1 := neg h (eq30 r) rfl
  h0.1 h1

theorem seed11453 (r : Model) : Yes (asgn r) (seeds 11453) :=
  moveClause r 11453 (sparseMask 0x1041c1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3769 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.1

theorem seed11454 (r : Model) : Yes (asgn r) (seeds 11454) :=
  moveClause r 11454 (sparseMask 0x1501c1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3769 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed11455 (r : Model) : Yes (asgn r) (seeds 11455) :=
  moveClause r 11455 (sparseMask 0x431c1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3770 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.1 h1

theorem seed11456 (r : Model) : Yes (asgn r) (seeds 11456) :=
  moveClause r 11456 (sparseMask 0x1081c1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3770 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.1

theorem seed11457 (r : Model) : Yes (asgn r) (seeds 11457) :=
  moveClause r 11457 (sparseMask 0x1761c1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3770 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11458 (r : Model) : Yes (asgn r) (seeds 11458) :=
  moveClause r 11458 (sparseMask 0x1101c1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3771 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.1

theorem seed11459 (r : Model) : Yes (asgn r) (seeds 11459) :=
  moveClause r 11459 (sparseMask 0x19a1c1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3771 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11460 (r : Model) : Yes (asgn r) (seeds 11460) :=
  moveClause r 11460 (sparseMask 0x1141c21) (by decide +kernel) fun h =>
  let h0 := neg h (eq3772 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.1

theorem seed11461 (r : Model) : Yes (asgn r) (seeds 11461) :=
  moveClause r 11461 (sparseMask 0x19e1c21) (by decide +kernel) fun h =>
  let h0 := neg h (eq3772 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11463 (r : Model) : Yes (asgn r) (seeds 11463) :=
  moveClause r 11463 (sparseMask 0x1900300123) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq147 r) rfl
  let h2 := pos h (eq25 r) rfl
  h2 ((r.q.mono 8 0 5 h0 (swap r 5 8 h1)))

theorem seed11464 (r : Model) : Yes (asgn r) (seeds 11464) :=
  moveClause r 11464 (sparseMask 0x19011906b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq858 r) rfl
  let h2 := neg h (eq142 r) rfl
  r.q.route 8 0 5 h0 h1 h2

theorem seed11466 (r : Model) : Yes (asgn r) (seeds 11466) :=
  moveClause r 11466 (sparseMask 0x391c23) (by decide +kernel) fun h =>
  let h0 := neg h (eq3773 r) rfl
  let h1 := neg h (eq30 r) rfl
  h0.1 h1

theorem seed11467 (r : Model) : Yes (asgn r) (seeds 11467) :=
  moveClause r 11467 (sparseMask 0x1321c23) (by decide +kernel) fun h =>
  let h0 := neg h (eq3773 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.1

theorem seed11468 (r : Model) : Yes (asgn r) (seeds 11468) :=
  moveClause r 11468 (sparseMask 0x431c25) (by decide +kernel) fun h =>
  let h0 := neg h (eq3774 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.1 h1

theorem seed11469 (r : Model) : Yes (asgn r) (seeds 11469) :=
  moveClause r 11469 (sparseMask 0x1361c25) (by decide +kernel) fun h =>
  let h0 := neg h (eq3774 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.1

theorem seed11470 (r : Model) : Yes (asgn r) (seeds 11470) :=
  moveClause r 11470 (sparseMask 0x1761c25) (by decide +kernel) fun h =>
  let h0 := neg h (eq3774 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11471 (r : Model) : Yes (asgn r) (seeds 11471) :=
  moveClause r 11471 (sparseMask 0x13e1c27) (by decide +kernel) fun h =>
  let h0 := neg h (eq3775 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.1

theorem seed11472 (r : Model) : Yes (asgn r) (seeds 11472) :=
  moveClause r 11472 (sparseMask 0x19a1c27) (by decide +kernel) fun h =>
  let h0 := neg h (eq3775 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11473 (r : Model) : Yes (asgn r) (seeds 11473) :=
  moveClause r 11473 (sparseMask 0x1421c29) (by decide +kernel) fun h =>
  let h0 := neg h (eq3776 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.1

theorem seed11474 (r : Model) : Yes (asgn r) (seeds 11474) :=
  moveClause r 11474 (sparseMask 0x19e1c29) (by decide +kernel) fun h =>
  let h0 := neg h (eq3776 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11476 (r : Model) : Yes (asgn r) (seeds 11476) :=
  moveClause r 11476 (sparseMask 0x19003a014f) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq169 r) rfl
  let h2 := pos h (eq30 r) rfl
  h2 ((r.q.mono 8 0 6 h0 (swap r 6 8 h1)))

theorem seed11477 (r : Model) : Yes (asgn r) (seeds 11477) :=
  moveClause r 11477 (sparseMask 0x1901470783) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq963 r) rfl
  let h2 := neg h (eq165 r) rfl
  r.q.route 8 0 6 h0 h1 h2

theorem seed11479 (r : Model) : Yes (asgn r) (seeds 11479) :=
  moveClause r 11479 (sparseMask 0x431c2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3777 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.1 h1

theorem seed11480 (r : Model) : Yes (asgn r) (seeds 11480) :=
  moveClause r 11480 (sparseMask 0x15e1c2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3777 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.1

theorem seed11481 (r : Model) : Yes (asgn r) (seeds 11481) :=
  moveClause r 11481 (sparseMask 0x1761c2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3777 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11482 (r : Model) : Yes (asgn r) (seeds 11482) :=
  moveClause r 11482 (sparseMask 0x1661c2d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3778 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.1

theorem seed11483 (r : Model) : Yes (asgn r) (seeds 11483) :=
  moveClause r 11483 (sparseMask 0x19a1c2d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3778 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11484 (r : Model) : Yes (asgn r) (seeds 11484) :=
  moveClause r 11484 (sparseMask 0x16a1c2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3779 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.1

theorem seed11485 (r : Model) : Yes (asgn r) (seeds 11485) :=
  moveClause r 11485 (sparseMask 0x19e1c2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3779 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11487 (r : Model) : Yes (asgn r) (seeds 11487) :=
  moveClause r 11487 (sparseMask 0x1900440175) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq188 r) rfl
  let h2 := pos h (eq35 r) rfl
  h2 ((r.q.mono 8 0 7 h0 (swap r 7 8 h1)))

theorem seed11488 (r : Model) : Yes (asgn r) (seeds 11488) :=
  moveClause r 11488 (sparseMask 0x19016f083f) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1057 r) rfl
  let h2 := neg h (eq185 r) rfl
  r.q.route 8 0 7 h0 h1 h2

theorem seed11490 (r : Model) : Yes (asgn r) (seeds 11490) :=
  moveClause r 11490 (sparseMask 0x571c31) (by decide +kernel) fun h =>
  let h0 := neg h (eq3780 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

theorem seed11491 (r : Model) : Yes (asgn r) (seeds 11491) :=
  moveClause r 11491 (sparseMask 0x1881c31) (by decide +kernel) fun h =>
  let h0 := neg h (eq3780 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.1

theorem seed11492 (r : Model) : Yes (asgn r) (seeds 11492) :=
  moveClause r 11492 (sparseMask 0x19a1c31) (by decide +kernel) fun h =>
  let h0 := neg h (eq3780 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11493 (r : Model) : Yes (asgn r) (seeds 11493) :=
  moveClause r 11493 (sparseMask 0x18c1c33) (by decide +kernel) fun h =>
  let h0 := neg h (eq3781 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.1

theorem seed11494 (r : Model) : Yes (asgn r) (seeds 11494) :=
  moveClause r 11494 (sparseMask 0x19e1c33) (by decide +kernel) fun h =>
  let h0 := neg h (eq3781 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11496 (r : Model) : Yes (asgn r) (seeds 11496) :=
  moveClause r 11496 (sparseMask 0x1900580199) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq206 r) rfl
  let h2 := pos h (eq45 r) rfl
  h2 ((r.q.mono 8 0 9 h0 h1))

theorem seed11498 (r : Model) : Yes (asgn r) (seeds 11498) :=
  moveClause r 11498 (sparseMask 0x611c35) (by decide +kernel) fun h =>
  let h0 := neg h (eq3782 r) rfl
  let h1 := neg h (eq50 r) rfl
  h0.1 h1

theorem seed11499 (r : Model) : Yes (asgn r) (seeds 11499) :=
  moveClause r 11499 (sparseMask 0x19e1c35) (by decide +kernel) fun h =>
  let h0 := neg h (eq3782 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.1

theorem seed11500 (r : Model) : Yes (asgn r) (seeds 11500) :=
  moveClause r 11500 (sparseMask 0x1be1c35) (by decide +kernel) fun h =>
  let h0 := neg h (eq3782 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed11502 (r : Model) : Yes (asgn r) (seeds 11502) :=
  moveClause r 11502 (sparseMask 0x190062019d) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq208 r) rfl
  let h2 := pos h (eq50 r) rfl
  h2 ((r.q.mono 8 0 10 h0 h1))

theorem seed11505 (r : Model) : Yes (asgn r) (seeds 11505) :=
  moveClause r 11505 (sparseMask 0x1004b0191) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq202 r) rfl
  let h2 := neg h (eq2 r) rfl
  r.q.route 8 1 0 h0 h1 h2

theorem seed11507 (r : Model) : Yes (asgn r) (seeds 11507) :=
  moveClause r 11507 (sparseMask 0x81c37) (by decide +kernel) fun h =>
  let h0 := neg h (eq3783 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed11508 (r : Model) : Yes (asgn r) (seeds 11508) :=
  moveClause r 11508 (sparseMask 0xe1c39) (by decide +kernel) fun h =>
  let h0 := neg h (eq3784 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed11509 (r : Model) : Yes (asgn r) (seeds 11509) :=
  moveClause r 11509 (sparseMask 0x141c3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3785 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed11510 (r : Model) : Yes (asgn r) (seeds 11510) :=
  moveClause r 11510 (sparseMask 0x201c3d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3786 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed11511 (r : Model) : Yes (asgn r) (seeds 11511) :=
  moveClause r 11511 (sparseMask 0x19a1c3d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3786 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11512 (r : Model) : Yes (asgn r) (seeds 11512) :=
  moveClause r 11512 (sparseMask 0x261c3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3787 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.2.1

theorem seed11513 (r : Model) : Yes (asgn r) (seeds 11513) :=
  moveClause r 11513 (sparseMask 0x19e1c3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3787 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11515 (r : Model) : Yes (asgn r) (seeds 11515) :=
  moveClause r 11515 (sparseMask 0x4b007d0206) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq64 r) rfl
  let h2 := pos h (eq260 r) rfl
  h2 ((r.q.mono 8 1 2 h0 (swap r 2 8 h1)))

theorem seed11516 (r : Model) : Yes (asgn r) (seeds 11516) :=
  moveClause r 11516 (sparseMask 0x4b020703bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq481 r) rfl
  let h2 := neg h (eq261 r) rfl
  r.q.route 8 1 2 h0 h1 h2

theorem seed11518 (r : Model) : Yes (asgn r) (seeds 11518) :=
  moveClause r 11518 (sparseMask 0x8c1c41) (by decide +kernel) fun h =>
  let h0 := neg h (eq3788 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed11519 (r : Model) : Yes (asgn r) (seeds 11519) :=
  moveClause r 11519 (sparseMask 0x901c43) (by decide +kernel) fun h =>
  let h0 := neg h (eq3789 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

end ElevenFiveSAT
