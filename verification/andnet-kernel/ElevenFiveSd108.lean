import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed19440 (r : Model) : Yes (asgn r) (seeds 19440) :=
  moveClause r 19440 (sparseMask 0xaaf29cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5633 r) rfl
  let h1 := neg h (eq1369 r) rfl
  h0.2.2 h1

theorem seed19441 (r : Model) : Yes (asgn r) (seeds 19441) :=
  moveClause r 19441 (sparseMask 0xab00b7229ce29d0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5633 r) rfl
  let h1 := pos h (eq5632 r) rfl
  let h2 := pos h (eq1466 r) rfl
  let h3 := pos h (eq1369 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19442 (r : Model) : Yes (asgn r) (seeds 19442) :=
  moveClause r 19442 (sparseMask 0xf929d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5634 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed19443 (r : Model) : Yes (asgn r) (seeds 19443) :=
  moveClause r 19443 (sparseMask 0x8529d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5634 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.2 h1

theorem seed19444 (r : Model) : Yes (asgn r) (seeds 19444) :=
  moveClause r 19444 (sparseMask 0x8600fa29d2) (by decide +kernel) fun h =>
  let h0 := pos h (eq5634 r) rfl
  let h1 := pos h (eq126 r) rfl
  let h2 := pos h (eq68 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19445 (r : Model) : Yes (asgn r) (seeds 19445) :=
  moveClause r 19445 (sparseMask 0x29d129d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5635 r) rfl
  let h1 := neg h (eq5634 r) rfl
  h0.1 h1

theorem seed19446 (r : Model) : Yes (asgn r) (seeds 19446) :=
  moveClause r 19446 (sparseMask 0xb7529d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5635 r) rfl
  let h1 := neg h (eq1468 r) rfl
  h0.2.1 h1

theorem seed19447 (r : Model) : Yes (asgn r) (seeds 19447) :=
  moveClause r 19447 (sparseMask 0xab329d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5635 r) rfl
  let h1 := neg h (eq1371 r) rfl
  h0.2.2 h1

theorem seed19448 (r : Model) : Yes (asgn r) (seeds 19448) :=
  moveClause r 19448 (sparseMask 0xab40b7629d229d4) (by decide +kernel) fun h =>
  let h0 := pos h (eq5635 r) rfl
  let h1 := pos h (eq5634 r) rfl
  let h2 := pos h (eq1468 r) rfl
  let h3 := pos h (eq1371 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19450 (r : Model) : Yes (asgn r) (seeds 19450) :=
  moveClause r 19450 (sparseMask 0x6d29d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5636 r) rfl
  let h1 := neg h (eq56 r) rfl
  h0.1 h1

theorem seed19451 (r : Model) : Yes (asgn r) (seeds 19451) :=
  moveClause r 19451 (sparseMask 0x30006e29d6) (by decide +kernel) fun h =>
  let h0 := pos h (eq5636 r) rfl
  let h1 := pos h (eq56 r) rfl
  let h2 := pos h (eq25 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19452 (r : Model) : Yes (asgn r) (seeds 19452) :=
  moveClause r 19452 (sparseMask 0x29d529d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5637 r) rfl
  let h1 := neg h (eq5636 r) rfl
  h0.1 h1

theorem seed19453 (r : Model) : Yes (asgn r) (seeds 19453) :=
  moveClause r 19453 (sparseMask 0x9d129d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5637 r) rfl
  let h1 := neg h (eq1258 r) rfl
  h0.2.1 h1

theorem seed19454 (r : Model) : Yes (asgn r) (seeds 19454) :=
  moveClause r 19454 (sparseMask 0x3329d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5637 r) rfl
  let h1 := neg h (eq27 r) rfl
  h0.2.2 h1

theorem seed19455 (r : Model) : Yes (asgn r) (seeds 19455) :=
  moveClause r 19455 (sparseMask 0x3409d229d629d8) (by decide +kernel) fun h =>
  let h0 := pos h (eq5637 r) rfl
  let h1 := pos h (eq5636 r) rfl
  let h2 := pos h (eq1258 r) rfl
  let h3 := pos h (eq27 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19456 (r : Model) : Yes (asgn r) (seeds 19456) :=
  moveClause r 19456 (sparseMask 0x20529d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5638 r) rfl
  let h1 := neg h (eq260 r) rfl
  h0.1 h1

theorem seed19457 (r : Model) : Yes (asgn r) (seeds 19457) :=
  moveClause r 19457 (sparseMask 0x929d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5638 r) rfl
  let h1 := neg h (eq6 r) rfl
  h0.2 h1

theorem seed19458 (r : Model) : Yes (asgn r) (seeds 19458) :=
  moveClause r 19458 (sparseMask 0xa020629da) (by decide +kernel) fun h =>
  let h0 := pos h (eq5638 r) rfl
  let h1 := pos h (eq260 r) rfl
  let h2 := pos h (eq6 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19459 (r : Model) : Yes (asgn r) (seeds 19459) :=
  moveClause r 19459 (sparseMask 0x29d929db) (by decide +kernel) fun h =>
  let h0 := neg h (eq5639 r) rfl
  let h1 := neg h (eq5638 r) rfl
  h0.1 h1

theorem seed19460 (r : Model) : Yes (asgn r) (seeds 19460) :=
  moveClause r 19460 (sparseMask 0xa5f29db) (by decide +kernel) fun h =>
  let h0 := neg h (eq5639 r) rfl
  let h1 := neg h (eq1329 r) rfl
  h0.2.1 h1

theorem seed19461 (r : Model) : Yes (asgn r) (seeds 19461) :=
  moveClause r 19461 (sparseMask 0x1df29db) (by decide +kernel) fun h =>
  let h0 := neg h (eq5639 r) rfl
  let h1 := neg h (eq241 r) rfl
  h0.2.2 h1

theorem seed19462 (r : Model) : Yes (asgn r) (seeds 19462) :=
  moveClause r 19462 (sparseMask 0x1e00a6029da29dc) (by decide +kernel) fun h =>
  let h0 := pos h (eq5639 r) rfl
  let h1 := pos h (eq5638 r) rfl
  let h2 := pos h (eq1329 r) rfl
  let h3 := pos h (eq241 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19463 (r : Model) : Yes (asgn r) (seeds 19463) :=
  moveClause r 19463 (sparseMask 0x33529dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq5640 r) rfl
  let h1 := neg h (eq412 r) rfl
  h0.1 h1

theorem seed19464 (r : Model) : Yes (asgn r) (seeds 19464) :=
  moveClause r 19464 (sparseMask 0xac033629de) (by decide +kernel) fun h =>
  let h0 := pos h (eq5640 r) rfl
  let h1 := pos h (eq412 r) rfl
  let h2 := pos h (eq87 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19465 (r : Model) : Yes (asgn r) (seeds 19465) :=
  moveClause r 19465 (sparseMask 0x29dd29df) (by decide +kernel) fun h =>
  let h0 := neg h (eq5641 r) rfl
  let h1 := neg h (eq5640 r) rfl
  h0.1 h1

theorem seed19466 (r : Model) : Yes (asgn r) (seeds 19466) :=
  moveClause r 19466 (sparseMask 0xa6d29df) (by decide +kernel) fun h =>
  let h0 := neg h (eq5641 r) rfl
  let h1 := neg h (eq1336 r) rfl
  h0.2.1 h1

theorem seed19467 (r : Model) : Yes (asgn r) (seeds 19467) :=
  moveClause r 19467 (sparseMask 0x40129df) (by decide +kernel) fun h =>
  let h0 := neg h (eq5641 r) rfl
  let h1 := neg h (eq514 r) rfl
  h0.2.2 h1

theorem seed19468 (r : Model) : Yes (asgn r) (seeds 19468) :=
  moveClause r 19468 (sparseMask 0x4020a6e29de29e0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5641 r) rfl
  let h1 := pos h (eq5640 r) rfl
  let h2 := pos h (eq1336 r) rfl
  let h3 := pos h (eq514 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19469 (r : Model) : Yes (asgn r) (seeds 19469) :=
  moveClause r 19469 (sparseMask 0x35729e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5642 r) rfl
  let h1 := neg h (eq429 r) rfl
  h0.1 h1

theorem seed19470 (r : Model) : Yes (asgn r) (seeds 19470) :=
  moveClause r 19470 (sparseMask 0xe6035829e2) (by decide +kernel) fun h =>
  let h0 := pos h (eq5642 r) rfl
  let h1 := pos h (eq429 r) rfl
  let h2 := pos h (eq116 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19471 (r : Model) : Yes (asgn r) (seeds 19471) :=
  moveClause r 19471 (sparseMask 0x29e129e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5643 r) rfl
  let h1 := neg h (eq5642 r) rfl
  h0.1 h1

theorem seed19472 (r : Model) : Yes (asgn r) (seeds 19472) :=
  moveClause r 19472 (sparseMask 0xa7d29e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5643 r) rfl
  let h1 := neg h (eq1344 r) rfl
  h0.2.1 h1

theorem seed19473 (r : Model) : Yes (asgn r) (seeds 19473) :=
  moveClause r 19473 (sparseMask 0x50929e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5643 r) rfl
  let h1 := neg h (eq646 r) rfl
  h0.2.2 h1

theorem seed19474 (r : Model) : Yes (asgn r) (seeds 19474) :=
  moveClause r 19474 (sparseMask 0x50a0a7e29e229e4) (by decide +kernel) fun h =>
  let h0 := pos h (eq5643 r) rfl
  let h1 := pos h (eq5642 r) rfl
  let h2 := pos h (eq1344 r) rfl
  let h3 := pos h (eq646 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19475 (r : Model) : Yes (asgn r) (seeds 19475) :=
  moveClause r 19475 (sparseMask 0x11b29e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5644 r) rfl
  let h1 := neg h (eq143 r) rfl
  h0.1 h1

theorem seed19476 (r : Model) : Yes (asgn r) (seeds 19476) :=
  moveClause r 19476 (sparseMask 0x7529e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5644 r) rfl
  let h1 := neg h (eq60 r) rfl
  h0.2 h1

theorem seed19477 (r : Model) : Yes (asgn r) (seeds 19477) :=
  moveClause r 19477 (sparseMask 0x76011c29e6) (by decide +kernel) fun h =>
  let h0 := pos h (eq5644 r) rfl
  let h1 := pos h (eq143 r) rfl
  let h2 := pos h (eq60 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19478 (r : Model) : Yes (asgn r) (seeds 19478) :=
  moveClause r 19478 (sparseMask 0x29e529e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5645 r) rfl
  let h1 := neg h (eq5644 r) rfl
  h0.1 h1

theorem seed19479 (r : Model) : Yes (asgn r) (seeds 19479) :=
  moveClause r 19479 (sparseMask 0xa9729e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5645 r) rfl
  let h1 := neg h (eq1357 r) rfl
  h0.2.1 h1

theorem seed19480 (r : Model) : Yes (asgn r) (seeds 19480) :=
  moveClause r 19480 (sparseMask 0x6e729e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5645 r) rfl
  let h1 := neg h (eq885 r) rfl
  h0.2.2 h1

theorem seed19481 (r : Model) : Yes (asgn r) (seeds 19481) :=
  moveClause r 19481 (sparseMask 0x6e80a9829e629e8) (by decide +kernel) fun h =>
  let h0 := pos h (eq5645 r) rfl
  let h1 := pos h (eq5644 r) rfl
  let h2 := pos h (eq1357 r) rfl
  let h3 := pos h (eq885 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19482 (r : Model) : Yes (asgn r) (seeds 19482) :=
  moveClause r 19482 (sparseMask 0x11f29e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5646 r) rfl
  let h1 := neg h (eq145 r) rfl
  h0.1 h1

theorem seed19483 (r : Model) : Yes (asgn r) (seeds 19483) :=
  moveClause r 19483 (sparseMask 0x7929e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5646 r) rfl
  let h1 := neg h (eq62 r) rfl
  h0.2 h1

theorem seed19484 (r : Model) : Yes (asgn r) (seeds 19484) :=
  moveClause r 19484 (sparseMask 0x7a012029ea) (by decide +kernel) fun h =>
  let h0 := pos h (eq5646 r) rfl
  let h1 := pos h (eq145 r) rfl
  let h2 := pos h (eq62 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19485 (r : Model) : Yes (asgn r) (seeds 19485) :=
  moveClause r 19485 (sparseMask 0x29e929eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5647 r) rfl
  let h1 := neg h (eq5646 r) rfl
  h0.1 h1

theorem seed19486 (r : Model) : Yes (asgn r) (seeds 19486) :=
  moveClause r 19486 (sparseMask 0xaa129eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5647 r) rfl
  let h1 := neg h (eq1362 r) rfl
  h0.2.1 h1

theorem seed19487 (r : Model) : Yes (asgn r) (seeds 19487) :=
  moveClause r 19487 (sparseMask 0x7b129eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5647 r) rfl
  let h1 := neg h (eq986 r) rfl
  h0.2.2 h1

theorem seed19488 (r : Model) : Yes (asgn r) (seeds 19488) :=
  moveClause r 19488 (sparseMask 0x7b20aa229ea29ec) (by decide +kernel) fun h =>
  let h0 := pos h (eq5647 r) rfl
  let h1 := pos h (eq5646 r) rfl
  let h2 := pos h (eq1362 r) rfl
  let h3 := pos h (eq986 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19489 (r : Model) : Yes (asgn r) (seeds 19489) :=
  moveClause r 19489 (sparseMask 0x12329ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq5648 r) rfl
  let h1 := neg h (eq147 r) rfl
  h0.1 h1

theorem seed19490 (r : Model) : Yes (asgn r) (seeds 19490) :=
  moveClause r 19490 (sparseMask 0x7d29ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq5648 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.2 h1

theorem seed19491 (r : Model) : Yes (asgn r) (seeds 19491) :=
  moveClause r 19491 (sparseMask 0x7e012429ee) (by decide +kernel) fun h =>
  let h0 := pos h (eq5648 r) rfl
  let h1 := pos h (eq147 r) rfl
  let h2 := pos h (eq64 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19492 (r : Model) : Yes (asgn r) (seeds 19492) :=
  moveClause r 19492 (sparseMask 0x29ed29ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq5649 r) rfl
  let h1 := neg h (eq5648 r) rfl
  h0.1 h1

theorem seed19493 (r : Model) : Yes (asgn r) (seeds 19493) :=
  moveClause r 19493 (sparseMask 0xaa929ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq5649 r) rfl
  let h1 := neg h (eq1366 r) rfl
  h0.2.1 h1

theorem seed19494 (r : Model) : Yes (asgn r) (seeds 19494) :=
  moveClause r 19494 (sparseMask 0x86529ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq5649 r) rfl
  let h1 := neg h (eq1076 r) rfl
  h0.2.2 h1

theorem seed19495 (r : Model) : Yes (asgn r) (seeds 19495) :=
  moveClause r 19495 (sparseMask 0x8660aaa29ee29f0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5649 r) rfl
  let h1 := pos h (eq5648 r) rfl
  let h2 := pos h (eq1366 r) rfl
  let h3 := pos h (eq1076 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19496 (r : Model) : Yes (asgn r) (seeds 19496) :=
  moveClause r 19496 (sparseMask 0x12729f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5650 r) rfl
  let h1 := neg h (eq149 r) rfl
  h0.1 h1

theorem seed19497 (r : Model) : Yes (asgn r) (seeds 19497) :=
  moveClause r 19497 (sparseMask 0x8129f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5650 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.2 h1

theorem seed19498 (r : Model) : Yes (asgn r) (seeds 19498) :=
  moveClause r 19498 (sparseMask 0x82012829f2) (by decide +kernel) fun h =>
  let h0 := pos h (eq5650 r) rfl
  let h1 := pos h (eq149 r) rfl
  let h2 := pos h (eq66 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19499 (r : Model) : Yes (asgn r) (seeds 19499) :=
  moveClause r 19499 (sparseMask 0x29f129f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5651 r) rfl
  let h1 := neg h (eq5650 r) rfl
  h0.1 h1

theorem seed19500 (r : Model) : Yes (asgn r) (seeds 19500) :=
  moveClause r 19500 (sparseMask 0xaaf29f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5651 r) rfl
  let h1 := neg h (eq1369 r) rfl
  h0.2.1 h1

theorem seed19501 (r : Model) : Yes (asgn r) (seeds 19501) :=
  moveClause r 19501 (sparseMask 0x8fd29f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5651 r) rfl
  let h1 := neg h (eq1152 r) rfl
  h0.2.2 h1

theorem seed19502 (r : Model) : Yes (asgn r) (seeds 19502) :=
  moveClause r 19502 (sparseMask 0x8fe0ab029f229f4) (by decide +kernel) fun h =>
  let h0 := pos h (eq5651 r) rfl
  let h1 := pos h (eq5650 r) rfl
  let h2 := pos h (eq1369 r) rfl
  let h3 := pos h (eq1152 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19503 (r : Model) : Yes (asgn r) (seeds 19503) :=
  moveClause r 19503 (sparseMask 0x12b29f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5652 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed19504 (r : Model) : Yes (asgn r) (seeds 19504) :=
  moveClause r 19504 (sparseMask 0x8529f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5652 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.2 h1

theorem seed19505 (r : Model) : Yes (asgn r) (seeds 19505) :=
  moveClause r 19505 (sparseMask 0x86012c29f6) (by decide +kernel) fun h =>
  let h0 := pos h (eq5652 r) rfl
  let h1 := pos h (eq151 r) rfl
  let h2 := pos h (eq68 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19506 (r : Model) : Yes (asgn r) (seeds 19506) :=
  moveClause r 19506 (sparseMask 0x29f529f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5653 r) rfl
  let h1 := neg h (eq5652 r) rfl
  h0.1 h1

theorem seed19507 (r : Model) : Yes (asgn r) (seeds 19507) :=
  moveClause r 19507 (sparseMask 0xab329f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5653 r) rfl
  let h1 := neg h (eq1371 r) rfl
  h0.2.1 h1

theorem seed19508 (r : Model) : Yes (asgn r) (seeds 19508) :=
  moveClause r 19508 (sparseMask 0x97129f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5653 r) rfl
  let h1 := neg h (eq1210 r) rfl
  h0.2.2 h1

theorem seed19509 (r : Model) : Yes (asgn r) (seeds 19509) :=
  moveClause r 19509 (sparseMask 0x9720ab429f629f8) (by decide +kernel) fun h =>
  let h0 := pos h (eq5653 r) rfl
  let h1 := pos h (eq5652 r) rfl
  let h2 := pos h (eq1371 r) rfl
  let h3 := pos h (eq1210 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19511 (r : Model) : Yes (asgn r) (seeds 19511) :=
  moveClause r 19511 (sparseMask 0x6d29f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5654 r) rfl
  let h1 := neg h (eq56 r) rfl
  h0.1 h1

theorem seed19512 (r : Model) : Yes (asgn r) (seeds 19512) :=
  moveClause r 19512 (sparseMask 0x9d129fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5655 r) rfl
  let h1 := neg h (eq1258 r) rfl
  h0.2.1 h1

theorem seed19513 (r : Model) : Yes (asgn r) (seeds 19513) :=
  moveClause r 19513 (sparseMask 0x3d29fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5655 r) rfl
  let h1 := neg h (eq32 r) rfl
  h0.2.2 h1

theorem seed19514 (r : Model) : Yes (asgn r) (seeds 19514) :=
  moveClause r 19514 (sparseMask 0x3e09d229fa29fc) (by decide +kernel) fun h =>
  let h0 := pos h (eq5655 r) rfl
  let h1 := pos h (eq5654 r) rfl
  let h2 := pos h (eq1258 r) rfl
  let h3 := pos h (eq32 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19515 (r : Model) : Yes (asgn r) (seeds 19515) :=
  moveClause r 19515 (sparseMask 0x20529fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq5656 r) rfl
  let h1 := neg h (eq260 r) rfl
  h0.1 h1

theorem seed19516 (r : Model) : Yes (asgn r) (seeds 19516) :=
  moveClause r 19516 (sparseMask 0x10020629fe) (by decide +kernel) fun h =>
  let h0 := pos h (eq5656 r) rfl
  let h1 := pos h (eq260 r) rfl
  let h2 := pos h (eq9 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19517 (r : Model) : Yes (asgn r) (seeds 19517) :=
  moveClause r 19517 (sparseMask 0x29fd29ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq5657 r) rfl
  let h1 := neg h (eq5656 r) rfl
  h0.1 h1

theorem seed19518 (r : Model) : Yes (asgn r) (seeds 19518) :=
  moveClause r 19518 (sparseMask 0xa5f29ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq5657 r) rfl
  let h1 := neg h (eq1329 r) rfl
  h0.2.1 h1

theorem seed19519 (r : Model) : Yes (asgn r) (seeds 19519) :=
  moveClause r 19519 (sparseMask 0x1e529ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq5657 r) rfl
  let h1 := neg h (eq244 r) rfl
  h0.2.2 h1

theorem seed19520 (r : Model) : Yes (asgn r) (seeds 19520) :=
  moveClause r 19520 (sparseMask 0x1e60a6029fe2a00) (by decide +kernel) fun h =>
  let h0 := pos h (eq5657 r) rfl
  let h1 := pos h (eq5656 r) rfl
  let h2 := pos h (eq1329 r) rfl
  let h3 := pos h (eq244 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19521 (r : Model) : Yes (asgn r) (seeds 19521) :=
  moveClause r 19521 (sparseMask 0x3352a01) (by decide +kernel) fun h =>
  let h0 := neg h (eq5658 r) rfl
  let h1 := neg h (eq412 r) rfl
  h0.1 h1

theorem seed19522 (r : Model) : Yes (asgn r) (seeds 19522) :=
  moveClause r 19522 (sparseMask 0xb003362a02) (by decide +kernel) fun h =>
  let h0 := pos h (eq5658 r) rfl
  let h1 := pos h (eq412 r) rfl
  let h2 := pos h (eq89 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19523 (r : Model) : Yes (asgn r) (seeds 19523) :=
  moveClause r 19523 (sparseMask 0x2a012a03) (by decide +kernel) fun h =>
  let h0 := neg h (eq5659 r) rfl
  let h1 := neg h (eq5658 r) rfl
  h0.1 h1

theorem seed19524 (r : Model) : Yes (asgn r) (seeds 19524) :=
  moveClause r 19524 (sparseMask 0xa6d2a03) (by decide +kernel) fun h =>
  let h0 := neg h (eq5659 r) rfl
  let h1 := neg h (eq1336 r) rfl
  h0.2.1 h1

theorem seed19525 (r : Model) : Yes (asgn r) (seeds 19525) :=
  moveClause r 19525 (sparseMask 0x4072a03) (by decide +kernel) fun h =>
  let h0 := neg h (eq5659 r) rfl
  let h1 := neg h (eq517 r) rfl
  h0.2.2 h1

theorem seed19526 (r : Model) : Yes (asgn r) (seeds 19526) :=
  moveClause r 19526 (sparseMask 0x4080a6e2a022a04) (by decide +kernel) fun h =>
  let h0 := pos h (eq5659 r) rfl
  let h1 := pos h (eq5658 r) rfl
  let h2 := pos h (eq1336 r) rfl
  let h3 := pos h (eq517 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19527 (r : Model) : Yes (asgn r) (seeds 19527) :=
  moveClause r 19527 (sparseMask 0x3572a05) (by decide +kernel) fun h =>
  let h0 := neg h (eq5660 r) rfl
  let h1 := neg h (eq429 r) rfl
  h0.1 h1

theorem seed19528 (r : Model) : Yes (asgn r) (seeds 19528) :=
  moveClause r 19528 (sparseMask 0xea03582a06) (by decide +kernel) fun h =>
  let h0 := pos h (eq5660 r) rfl
  let h1 := pos h (eq429 r) rfl
  let h2 := pos h (eq118 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19529 (r : Model) : Yes (asgn r) (seeds 19529) :=
  moveClause r 19529 (sparseMask 0x2a052a07) (by decide +kernel) fun h =>
  let h0 := neg h (eq5661 r) rfl
  let h1 := neg h (eq5660 r) rfl
  h0.1 h1

theorem seed19530 (r : Model) : Yes (asgn r) (seeds 19530) :=
  moveClause r 19530 (sparseMask 0xa7d2a07) (by decide +kernel) fun h =>
  let h0 := neg h (eq5661 r) rfl
  let h1 := neg h (eq1344 r) rfl
  h0.2.1 h1

theorem seed19531 (r : Model) : Yes (asgn r) (seeds 19531) :=
  moveClause r 19531 (sparseMask 0x50f2a07) (by decide +kernel) fun h =>
  let h0 := neg h (eq5661 r) rfl
  let h1 := neg h (eq649 r) rfl
  h0.2.2 h1

theorem seed19532 (r : Model) : Yes (asgn r) (seeds 19532) :=
  moveClause r 19532 (sparseMask 0x5100a7e2a062a08) (by decide +kernel) fun h =>
  let h0 := pos h (eq5661 r) rfl
  let h1 := pos h (eq5660 r) rfl
  let h2 := pos h (eq1344 r) rfl
  let h3 := pos h (eq649 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19533 (r : Model) : Yes (asgn r) (seeds 19533) :=
  moveClause r 19533 (sparseMask 0x11b2a09) (by decide +kernel) fun h =>
  let h0 := neg h (eq5662 r) rfl
  let h1 := neg h (eq143 r) rfl
  h0.1 h1

theorem seed19534 (r : Model) : Yes (asgn r) (seeds 19534) :=
  moveClause r 19534 (sparseMask 0x712a09) (by decide +kernel) fun h =>
  let h0 := neg h (eq5662 r) rfl
  let h1 := neg h (eq58 r) rfl
  h0.2 h1

theorem seed19535 (r : Model) : Yes (asgn r) (seeds 19535) :=
  moveClause r 19535 (sparseMask 0x72011c2a0a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5662 r) rfl
  let h1 := pos h (eq143 r) rfl
  let h2 := pos h (eq58 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19536 (r : Model) : Yes (asgn r) (seeds 19536) :=
  moveClause r 19536 (sparseMask 0x2a092a0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5663 r) rfl
  let h1 := neg h (eq5662 r) rfl
  h0.1 h1

theorem seed19537 (r : Model) : Yes (asgn r) (seeds 19537) :=
  moveClause r 19537 (sparseMask 0xa8b2a0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5663 r) rfl
  let h1 := neg h (eq1351 r) rfl
  h0.2.1 h1

theorem seed19538 (r : Model) : Yes (asgn r) (seeds 19538) :=
  moveClause r 19538 (sparseMask 0x6092a0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5663 r) rfl
  let h1 := neg h (eq774 r) rfl
  h0.2.2 h1

theorem seed19539 (r : Model) : Yes (asgn r) (seeds 19539) :=
  moveClause r 19539 (sparseMask 0x60a0a8c2a0a2a0c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5663 r) rfl
  let h1 := pos h (eq5662 r) rfl
  let h2 := pos h (eq1351 r) rfl
  let h3 := pos h (eq774 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19540 (r : Model) : Yes (asgn r) (seeds 19540) :=
  moveClause r 19540 (sparseMask 0x792a0d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5664 r) rfl
  let h1 := neg h (eq62 r) rfl
  h0.2 h1

theorem seed19541 (r : Model) : Yes (asgn r) (seeds 19541) :=
  moveClause r 19541 (sparseMask 0x7a014c2a0e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5664 r) rfl
  let h1 := pos h (eq167 r) rfl
  let h2 := pos h (eq62 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19542 (r : Model) : Yes (asgn r) (seeds 19542) :=
  moveClause r 19542 (sparseMask 0x2a0d2a0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5665 r) rfl
  let h1 := neg h (eq5664 r) rfl
  h0.1 h1

theorem seed19543 (r : Model) : Yes (asgn r) (seeds 19543) :=
  moveClause r 19543 (sparseMask 0xaa12a0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5665 r) rfl
  let h1 := neg h (eq1362 r) rfl
  h0.2.1 h1

theorem seed19544 (r : Model) : Yes (asgn r) (seeds 19544) :=
  moveClause r 19544 (sparseMask 0x7b52a0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5665 r) rfl
  let h1 := neg h (eq988 r) rfl
  h0.2.2 h1

theorem seed19545 (r : Model) : Yes (asgn r) (seeds 19545) :=
  moveClause r 19545 (sparseMask 0x7b60aa22a0e2a10) (by decide +kernel) fun h =>
  let h0 := pos h (eq5665 r) rfl
  let h1 := pos h (eq5664 r) rfl
  let h2 := pos h (eq1362 r) rfl
  let h3 := pos h (eq988 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19546 (r : Model) : Yes (asgn r) (seeds 19546) :=
  moveClause r 19546 (sparseMask 0x14f2a11) (by decide +kernel) fun h =>
  let h0 := neg h (eq5666 r) rfl
  let h1 := neg h (eq169 r) rfl
  h0.1 h1

theorem seed19547 (r : Model) : Yes (asgn r) (seeds 19547) :=
  moveClause r 19547 (sparseMask 0x7e01502a12) (by decide +kernel) fun h =>
  let h0 := pos h (eq5666 r) rfl
  let h1 := pos h (eq169 r) rfl
  let h2 := pos h (eq64 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19548 (r : Model) : Yes (asgn r) (seeds 19548) :=
  moveClause r 19548 (sparseMask 0x2a112a13) (by decide +kernel) fun h =>
  let h0 := neg h (eq5667 r) rfl
  let h1 := neg h (eq5666 r) rfl
  h0.1 h1

theorem seed19549 (r : Model) : Yes (asgn r) (seeds 19549) :=
  moveClause r 19549 (sparseMask 0xaa92a13) (by decide +kernel) fun h =>
  let h0 := neg h (eq5667 r) rfl
  let h1 := neg h (eq1366 r) rfl
  h0.2.1 h1

theorem seed19550 (r : Model) : Yes (asgn r) (seeds 19550) :=
  moveClause r 19550 (sparseMask 0x8692a13) (by decide +kernel) fun h =>
  let h0 := neg h (eq5667 r) rfl
  let h1 := neg h (eq1078 r) rfl
  h0.2.2 h1

theorem seed19551 (r : Model) : Yes (asgn r) (seeds 19551) :=
  moveClause r 19551 (sparseMask 0x86a0aaa2a122a14) (by decide +kernel) fun h =>
  let h0 := pos h (eq5667 r) rfl
  let h1 := pos h (eq5666 r) rfl
  let h2 := pos h (eq1366 r) rfl
  let h3 := pos h (eq1078 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19552 (r : Model) : Yes (asgn r) (seeds 19552) :=
  moveClause r 19552 (sparseMask 0x1532a15) (by decide +kernel) fun h =>
  let h0 := neg h (eq5668 r) rfl
  let h1 := neg h (eq171 r) rfl
  h0.1 h1

theorem seed19553 (r : Model) : Yes (asgn r) (seeds 19553) :=
  moveClause r 19553 (sparseMask 0x812a15) (by decide +kernel) fun h =>
  let h0 := neg h (eq5668 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.2 h1

theorem seed19554 (r : Model) : Yes (asgn r) (seeds 19554) :=
  moveClause r 19554 (sparseMask 0x8201542a16) (by decide +kernel) fun h =>
  let h0 := pos h (eq5668 r) rfl
  let h1 := pos h (eq171 r) rfl
  let h2 := pos h (eq66 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19555 (r : Model) : Yes (asgn r) (seeds 19555) :=
  moveClause r 19555 (sparseMask 0x2a152a17) (by decide +kernel) fun h =>
  let h0 := neg h (eq5669 r) rfl
  let h1 := neg h (eq5668 r) rfl
  h0.1 h1

theorem seed19556 (r : Model) : Yes (asgn r) (seeds 19556) :=
  moveClause r 19556 (sparseMask 0xaaf2a17) (by decide +kernel) fun h =>
  let h0 := neg h (eq5669 r) rfl
  let h1 := neg h (eq1369 r) rfl
  h0.2.1 h1

theorem seed19557 (r : Model) : Yes (asgn r) (seeds 19557) :=
  moveClause r 19557 (sparseMask 0x9012a17) (by decide +kernel) fun h =>
  let h0 := neg h (eq5669 r) rfl
  let h1 := neg h (eq1154 r) rfl
  h0.2.2 h1

theorem seed19558 (r : Model) : Yes (asgn r) (seeds 19558) :=
  moveClause r 19558 (sparseMask 0x9020ab02a162a18) (by decide +kernel) fun h =>
  let h0 := pos h (eq5669 r) rfl
  let h1 := pos h (eq5668 r) rfl
  let h2 := pos h (eq1369 r) rfl
  let h3 := pos h (eq1154 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19559 (r : Model) : Yes (asgn r) (seeds 19559) :=
  moveClause r 19559 (sparseMask 0x1572a19) (by decide +kernel) fun h =>
  let h0 := neg h (eq5670 r) rfl
  let h1 := neg h (eq173 r) rfl
  h0.1 h1

theorem seed19560 (r : Model) : Yes (asgn r) (seeds 19560) :=
  moveClause r 19560 (sparseMask 0x852a19) (by decide +kernel) fun h =>
  let h0 := neg h (eq5670 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.2 h1

theorem seed19561 (r : Model) : Yes (asgn r) (seeds 19561) :=
  moveClause r 19561 (sparseMask 0x8601582a1a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5670 r) rfl
  let h1 := pos h (eq173 r) rfl
  let h2 := pos h (eq68 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19562 (r : Model) : Yes (asgn r) (seeds 19562) :=
  moveClause r 19562 (sparseMask 0x2a192a1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5671 r) rfl
  let h1 := neg h (eq5670 r) rfl
  h0.1 h1

theorem seed19563 (r : Model) : Yes (asgn r) (seeds 19563) :=
  moveClause r 19563 (sparseMask 0xab32a1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5671 r) rfl
  let h1 := neg h (eq1371 r) rfl
  h0.2.1 h1

theorem seed19564 (r : Model) : Yes (asgn r) (seeds 19564) :=
  moveClause r 19564 (sparseMask 0x9752a1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5671 r) rfl
  let h1 := neg h (eq1212 r) rfl
  h0.2.2 h1

theorem seed19565 (r : Model) : Yes (asgn r) (seeds 19565) :=
  moveClause r 19565 (sparseMask 0x9760ab42a1a2a1c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5671 r) rfl
  let h1 := pos h (eq5670 r) rfl
  let h2 := pos h (eq1371 r) rfl
  let h3 := pos h (eq1212 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19567 (r : Model) : Yes (asgn r) (seeds 19567) :=
  moveClause r 19567 (sparseMask 0x6d2a1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5672 r) rfl
  let h1 := neg h (eq56 r) rfl
  h0.1 h1

theorem seed19568 (r : Model) : Yes (asgn r) (seeds 19568) :=
  moveClause r 19568 (sparseMask 0x9d12a1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5673 r) rfl
  let h1 := neg h (eq1258 r) rfl
  h0.2.1 h1

theorem seed19569 (r : Model) : Yes (asgn r) (seeds 19569) :=
  moveClause r 19569 (sparseMask 0x472a1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5673 r) rfl
  let h1 := neg h (eq37 r) rfl
  h0.2.2 h1

theorem seed19570 (r : Model) : Yes (asgn r) (seeds 19570) :=
  moveClause r 19570 (sparseMask 0x4809d22a1e2a20) (by decide +kernel) fun h =>
  let h0 := pos h (eq5673 r) rfl
  let h1 := pos h (eq5672 r) rfl
  let h2 := pos h (eq1258 r) rfl
  let h3 := pos h (eq37 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19571 (r : Model) : Yes (asgn r) (seeds 19571) :=
  moveClause r 19571 (sparseMask 0x2052a21) (by decide +kernel) fun h =>
  let h0 := neg h (eq5674 r) rfl
  let h1 := neg h (eq260 r) rfl
  h0.1 h1

theorem seed19572 (r : Model) : Yes (asgn r) (seeds 19572) :=
  moveClause r 19572 (sparseMask 0x1602062a22) (by decide +kernel) fun h =>
  let h0 := pos h (eq5674 r) rfl
  let h1 := pos h (eq260 r) rfl
  let h2 := pos h (eq12 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19573 (r : Model) : Yes (asgn r) (seeds 19573) :=
  moveClause r 19573 (sparseMask 0x2a212a23) (by decide +kernel) fun h =>
  let h0 := neg h (eq5675 r) rfl
  let h1 := neg h (eq5674 r) rfl
  h0.1 h1

theorem seed19574 (r : Model) : Yes (asgn r) (seeds 19574) :=
  moveClause r 19574 (sparseMask 0xa5f2a23) (by decide +kernel) fun h =>
  let h0 := neg h (eq5675 r) rfl
  let h1 := neg h (eq1329 r) rfl
  h0.2.1 h1

theorem seed19575 (r : Model) : Yes (asgn r) (seeds 19575) :=
  moveClause r 19575 (sparseMask 0x1eb2a23) (by decide +kernel) fun h =>
  let h0 := neg h (eq5675 r) rfl
  let h1 := neg h (eq247 r) rfl
  h0.2.2 h1

theorem seed19576 (r : Model) : Yes (asgn r) (seeds 19576) :=
  moveClause r 19576 (sparseMask 0x1ec0a602a222a24) (by decide +kernel) fun h =>
  let h0 := pos h (eq5675 r) rfl
  let h1 := pos h (eq5674 r) rfl
  let h2 := pos h (eq1329 r) rfl
  let h3 := pos h (eq247 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19577 (r : Model) : Yes (asgn r) (seeds 19577) :=
  moveClause r 19577 (sparseMask 0x3352a25) (by decide +kernel) fun h =>
  let h0 := neg h (eq5676 r) rfl
  let h1 := neg h (eq412 r) rfl
  h0.1 h1

theorem seed19578 (r : Model) : Yes (asgn r) (seeds 19578) :=
  moveClause r 19578 (sparseMask 0xb403362a26) (by decide +kernel) fun h =>
  let h0 := pos h (eq5676 r) rfl
  let h1 := pos h (eq412 r) rfl
  let h2 := pos h (eq91 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19579 (r : Model) : Yes (asgn r) (seeds 19579) :=
  moveClause r 19579 (sparseMask 0x2a252a27) (by decide +kernel) fun h =>
  let h0 := neg h (eq5677 r) rfl
  let h1 := neg h (eq5676 r) rfl
  h0.1 h1

theorem seed19580 (r : Model) : Yes (asgn r) (seeds 19580) :=
  moveClause r 19580 (sparseMask 0xa6d2a27) (by decide +kernel) fun h =>
  let h0 := neg h (eq5677 r) rfl
  let h1 := neg h (eq1336 r) rfl
  h0.2.1 h1

theorem seed19581 (r : Model) : Yes (asgn r) (seeds 19581) :=
  moveClause r 19581 (sparseMask 0x40d2a27) (by decide +kernel) fun h =>
  let h0 := neg h (eq5677 r) rfl
  let h1 := neg h (eq520 r) rfl
  h0.2.2 h1

theorem seed19582 (r : Model) : Yes (asgn r) (seeds 19582) :=
  moveClause r 19582 (sparseMask 0x40e0a6e2a262a28) (by decide +kernel) fun h =>
  let h0 := pos h (eq5677 r) rfl
  let h1 := pos h (eq5676 r) rfl
  let h2 := pos h (eq1336 r) rfl
  let h3 := pos h (eq520 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19583 (r : Model) : Yes (asgn r) (seeds 19583) :=
  moveClause r 19583 (sparseMask 0x3572a29) (by decide +kernel) fun h =>
  let h0 := neg h (eq5678 r) rfl
  let h1 := neg h (eq429 r) rfl
  h0.1 h1

theorem seed19584 (r : Model) : Yes (asgn r) (seeds 19584) :=
  moveClause r 19584 (sparseMask 0xed2a29) (by decide +kernel) fun h =>
  let h0 := neg h (eq5678 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.2 h1

theorem seed19585 (r : Model) : Yes (asgn r) (seeds 19585) :=
  moveClause r 19585 (sparseMask 0xee03582a2a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5678 r) rfl
  let h1 := pos h (eq429 r) rfl
  let h2 := pos h (eq120 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19586 (r : Model) : Yes (asgn r) (seeds 19586) :=
  moveClause r 19586 (sparseMask 0x2a292a2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5679 r) rfl
  let h1 := neg h (eq5678 r) rfl
  h0.1 h1

theorem seed19587 (r : Model) : Yes (asgn r) (seeds 19587) :=
  moveClause r 19587 (sparseMask 0xa7d2a2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5679 r) rfl
  let h1 := neg h (eq1344 r) rfl
  h0.2.1 h1

theorem seed19588 (r : Model) : Yes (asgn r) (seeds 19588) :=
  moveClause r 19588 (sparseMask 0x5152a2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5679 r) rfl
  let h1 := neg h (eq652 r) rfl
  h0.2.2 h1

theorem seed19589 (r : Model) : Yes (asgn r) (seeds 19589) :=
  moveClause r 19589 (sparseMask 0x5160a7e2a2a2a2c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5679 r) rfl
  let h1 := pos h (eq5678 r) rfl
  let h2 := pos h (eq1344 r) rfl
  let h3 := pos h (eq652 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19590 (r : Model) : Yes (asgn r) (seeds 19590) :=
  moveClause r 19590 (sparseMask 0x11f2a2d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5680 r) rfl
  let h1 := neg h (eq145 r) rfl
  h0.1 h1

theorem seed19591 (r : Model) : Yes (asgn r) (seeds 19591) :=
  moveClause r 19591 (sparseMask 0x712a2d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5680 r) rfl
  let h1 := neg h (eq58 r) rfl
  h0.2 h1

theorem seed19592 (r : Model) : Yes (asgn r) (seeds 19592) :=
  moveClause r 19592 (sparseMask 0x7201202a2e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5680 r) rfl
  let h1 := pos h (eq145 r) rfl
  let h2 := pos h (eq58 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19593 (r : Model) : Yes (asgn r) (seeds 19593) :=
  moveClause r 19593 (sparseMask 0x2a2d2a2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5681 r) rfl
  let h1 := neg h (eq5680 r) rfl
  h0.1 h1

theorem seed19594 (r : Model) : Yes (asgn r) (seeds 19594) :=
  moveClause r 19594 (sparseMask 0xa8b2a2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5681 r) rfl
  let h1 := neg h (eq1351 r) rfl
  h0.2.1 h1

theorem seed19595 (r : Model) : Yes (asgn r) (seeds 19595) :=
  moveClause r 19595 (sparseMask 0x60f2a2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5681 r) rfl
  let h1 := neg h (eq777 r) rfl
  h0.2.2 h1

theorem seed19596 (r : Model) : Yes (asgn r) (seeds 19596) :=
  moveClause r 19596 (sparseMask 0x6100a8c2a2e2a30) (by decide +kernel) fun h =>
  let h0 := pos h (eq5681 r) rfl
  let h1 := pos h (eq5680 r) rfl
  let h2 := pos h (eq1351 r) rfl
  let h3 := pos h (eq777 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19597 (r : Model) : Yes (asgn r) (seeds 19597) :=
  moveClause r 19597 (sparseMask 0x14b2a31) (by decide +kernel) fun h =>
  let h0 := neg h (eq5682 r) rfl
  let h1 := neg h (eq167 r) rfl
  h0.1 h1

theorem seed19598 (r : Model) : Yes (asgn r) (seeds 19598) :=
  moveClause r 19598 (sparseMask 0x752a31) (by decide +kernel) fun h =>
  let h0 := neg h (eq5682 r) rfl
  let h1 := neg h (eq60 r) rfl
  h0.2 h1

theorem seed19599 (r : Model) : Yes (asgn r) (seeds 19599) :=
  moveClause r 19599 (sparseMask 0x76014c2a32) (by decide +kernel) fun h =>
  let h0 := pos h (eq5682 r) rfl
  let h1 := pos h (eq167 r) rfl
  let h2 := pos h (eq60 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19600 (r : Model) : Yes (asgn r) (seeds 19600) :=
  moveClause r 19600 (sparseMask 0x2a312a33) (by decide +kernel) fun h =>
  let h0 := neg h (eq5683 r) rfl
  let h1 := neg h (eq5682 r) rfl
  h0.1 h1

theorem seed19601 (r : Model) : Yes (asgn r) (seeds 19601) :=
  moveClause r 19601 (sparseMask 0xa972a33) (by decide +kernel) fun h =>
  let h0 := neg h (eq5683 r) rfl
  let h1 := neg h (eq1357 r) rfl
  h0.2.1 h1

theorem seed19602 (r : Model) : Yes (asgn r) (seeds 19602) :=
  moveClause r 19602 (sparseMask 0x6ed2a33) (by decide +kernel) fun h =>
  let h0 := neg h (eq5683 r) rfl
  let h1 := neg h (eq888 r) rfl
  h0.2.2 h1

theorem seed19603 (r : Model) : Yes (asgn r) (seeds 19603) :=
  moveClause r 19603 (sparseMask 0x6ee0a982a322a34) (by decide +kernel) fun h =>
  let h0 := pos h (eq5683 r) rfl
  let h1 := pos h (eq5682 r) rfl
  let h2 := pos h (eq1357 r) rfl
  let h3 := pos h (eq888 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19604 (r : Model) : Yes (asgn r) (seeds 19604) :=
  moveClause r 19604 (sparseMask 0x7d2a35) (by decide +kernel) fun h =>
  let h0 := neg h (eq5684 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.2 h1

theorem seed19605 (r : Model) : Yes (asgn r) (seeds 19605) :=
  moveClause r 19605 (sparseMask 0x7e01762a36) (by decide +kernel) fun h =>
  let h0 := pos h (eq5684 r) rfl
  let h1 := pos h (eq188 r) rfl
  let h2 := pos h (eq64 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19606 (r : Model) : Yes (asgn r) (seeds 19606) :=
  moveClause r 19606 (sparseMask 0x2a352a37) (by decide +kernel) fun h =>
  let h0 := neg h (eq5685 r) rfl
  let h1 := neg h (eq5684 r) rfl
  h0.1 h1

theorem seed19607 (r : Model) : Yes (asgn r) (seeds 19607) :=
  moveClause r 19607 (sparseMask 0xaa92a37) (by decide +kernel) fun h =>
  let h0 := neg h (eq5685 r) rfl
  let h1 := neg h (eq1366 r) rfl
  h0.2.1 h1

theorem seed19608 (r : Model) : Yes (asgn r) (seeds 19608) :=
  moveClause r 19608 (sparseMask 0x86d2a37) (by decide +kernel) fun h =>
  let h0 := neg h (eq5685 r) rfl
  let h1 := neg h (eq1080 r) rfl
  h0.2.2 h1

theorem seed19609 (r : Model) : Yes (asgn r) (seeds 19609) :=
  moveClause r 19609 (sparseMask 0x86e0aaa2a362a38) (by decide +kernel) fun h =>
  let h0 := pos h (eq5685 r) rfl
  let h1 := pos h (eq5684 r) rfl
  let h2 := pos h (eq1366 r) rfl
  let h3 := pos h (eq1080 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19610 (r : Model) : Yes (asgn r) (seeds 19610) :=
  moveClause r 19610 (sparseMask 0x1792a39) (by decide +kernel) fun h =>
  let h0 := neg h (eq5686 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.1 h1

theorem seed19611 (r : Model) : Yes (asgn r) (seeds 19611) :=
  moveClause r 19611 (sparseMask 0x812a39) (by decide +kernel) fun h =>
  let h0 := neg h (eq5686 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.2 h1

theorem seed19612 (r : Model) : Yes (asgn r) (seeds 19612) :=
  moveClause r 19612 (sparseMask 0x82017a2a3a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5686 r) rfl
  let h1 := pos h (eq190 r) rfl
  let h2 := pos h (eq66 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19613 (r : Model) : Yes (asgn r) (seeds 19613) :=
  moveClause r 19613 (sparseMask 0x2a392a3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5687 r) rfl
  let h1 := neg h (eq5686 r) rfl
  h0.1 h1

theorem seed19614 (r : Model) : Yes (asgn r) (seeds 19614) :=
  moveClause r 19614 (sparseMask 0xaaf2a3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5687 r) rfl
  let h1 := neg h (eq1369 r) rfl
  h0.2.1 h1

theorem seed19615 (r : Model) : Yes (asgn r) (seeds 19615) :=
  moveClause r 19615 (sparseMask 0x9052a3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5687 r) rfl
  let h1 := neg h (eq1156 r) rfl
  h0.2.2 h1

theorem seed19616 (r : Model) : Yes (asgn r) (seeds 19616) :=
  moveClause r 19616 (sparseMask 0x9060ab02a3a2a3c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5687 r) rfl
  let h1 := pos h (eq5686 r) rfl
  let h2 := pos h (eq1369 r) rfl
  let h3 := pos h (eq1156 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19617 (r : Model) : Yes (asgn r) (seeds 19617) :=
  moveClause r 19617 (sparseMask 0x17d2a3d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5688 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed19618 (r : Model) : Yes (asgn r) (seeds 19618) :=
  moveClause r 19618 (sparseMask 0x852a3d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5688 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.2 h1

theorem seed19619 (r : Model) : Yes (asgn r) (seeds 19619) :=
  moveClause r 19619 (sparseMask 0x86017e2a3e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5688 r) rfl
  let h1 := pos h (eq192 r) rfl
  let h2 := pos h (eq68 r) rfl
  h0 ⟨h1,h2⟩

end ElevenFiveSAT
