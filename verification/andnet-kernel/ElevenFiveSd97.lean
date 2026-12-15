import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed17460 (r : Model) : Yes (asgn r) (seeds 17460) :=
  moveClause r 17460 (sparseMask 0x1fd24a924d2) (by decide +kernel) fun h =>
  let h0 := pos h (eq4956 r) rfl
  let h1 := neg h (eq256 r) rfl
  let h2 := neg h (eq4936 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17461 (r : Model) : Yes (asgn r) (seeds 17461) :=
  moveClause r 17461 (sparseMask 0x249824c024c224c424c624c824ca24cc24ce24d024d2) (by decide +kernel) fun h =>
  let h0 := pos h (eq4927 r) rfl
  let h1 := pos h (eq4947 r) rfl
  let h2 := pos h (eq4948 r) rfl
  let h3 := pos h (eq4949 r) rfl
  let h4 := pos h (eq4950 r) rfl
  let h5 := pos h (eq4951 r) rfl
  let h6 := pos h (eq4952 r) rfl
  let h7 := pos h (eq4953 r) rfl
  let h8 := pos h (eq4954 r) rfl
  let h9 := pos h (eq4955 r) rfl
  let h10 := pos h (eq4956 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 3 (by decide)).2.2.2.2 1 (by decide) h0
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1 ⟨⟨b.2,b.1⟩,t⟩
    · exact r.q.gir 1 b.1
    · exact h2 ⟨⟨b.2,(swap r 2 1 b.1)⟩,t⟩
    · exact h3 ⟨⟨b.2,(swap r 3 1 b.1)⟩,t⟩
    · exact h4 ⟨⟨b.2,(swap r 4 1 b.1)⟩,t⟩
    · exact h5 ⟨⟨b.2,(swap r 5 1 b.1)⟩,t⟩
    · exact h6 ⟨⟨b.2,(swap r 6 1 b.1)⟩,t⟩
    · exact h7 ⟨⟨b.2,(swap r 7 1 b.1)⟩,t⟩
    · exact h8 ⟨⟨b.2,(swap r 8 1 b.1)⟩,t⟩
    · exact h9 ⟨⟨b.2,(swap r 9 1 b.1)⟩,t⟩
    · exact h10 ⟨⟨b.2,(swap r 10 1 b.1)⟩,t⟩

theorem seed17462 (r : Model) : Yes (asgn r) (seeds 17462) :=
  moveClause r 17462 (sparseMask 0x324952497) (by decide +kernel) fun h =>
  let h0 := neg h (eq4927 r) rfl
  let h1 := neg h (eq4926 r) rfl
  let h2 := neg h (eq3 r) rfl
  (r.wit 3 (by decide)).1 1 0 h0 h1 (swap r 0 1 h2)

theorem seed17463 (r : Model) : Yes (asgn r) (seeds 17463) :=
  moveClause r 17463 (sparseMask 0xa6d2499) (by decide +kernel) fun h =>
  let h0 := neg h (eq4928 r) rfl
  let h1 := neg h (eq1336 r) rfl
  (r.wit 3 (by decide)).2.2.2.1 2 h0 ⟨h1.2,h1.1⟩

theorem seed17464 (r : Model) : Yes (asgn r) (seeds 17464) :=
  moveClause r 17464 (sparseMask 0xa5e24d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4957 r) rfl
  let h1 := pos h (eq1328 r) rfl
  h1 h0.1

theorem seed17465 (r : Model) : Yes (asgn r) (seeds 17465) :=
  moveClause r 17465 (sparseMask 0x249624d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4957 r) rfl
  let h1 := pos h (eq4926 r) rfl
  h1 h0.2

theorem seed17466 (r : Model) : Yes (asgn r) (seeds 17466) :=
  moveClause r 17466 (sparseMask 0xa5d249524d4) (by decide +kernel) fun h =>
  let h0 := pos h (eq4957 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq4926 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17467 (r : Model) : Yes (asgn r) (seeds 17467) :=
  moveClause r 17467 (sparseMask 0x9e424d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4958 r) rfl
  let h1 := pos h (eq1267 r) rfl
  h1 h0.1

theorem seed17468 (r : Model) : Yes (asgn r) (seeds 17468) :=
  moveClause r 17468 (sparseMask 0x249824d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4958 r) rfl
  let h1 := pos h (eq4927 r) rfl
  h1 h0.2

theorem seed17469 (r : Model) : Yes (asgn r) (seeds 17469) :=
  moveClause r 17469 (sparseMask 0x9e3249724d6) (by decide +kernel) fun h =>
  let h0 := pos h (eq4958 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq4927 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17470 (r : Model) : Yes (asgn r) (seeds 17470) :=
  moveClause r 17470 (sparseMask 0x249c24d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4959 r) rfl
  let h1 := pos h (eq4929 r) rfl
  h1 h0.2

theorem seed17471 (r : Model) : Yes (asgn r) (seeds 17471) :=
  moveClause r 17471 (sparseMask 0xb3424d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4960 r) rfl
  let h1 := pos h (eq1435 r) rfl
  h1 h0.1

theorem seed17472 (r : Model) : Yes (asgn r) (seeds 17472) :=
  moveClause r 17472 (sparseMask 0x249e24d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4960 r) rfl
  let h1 := pos h (eq4930 r) rfl
  h1 h0.2

theorem seed17473 (r : Model) : Yes (asgn r) (seeds 17473) :=
  moveClause r 17473 (sparseMask 0xb33249d24da) (by decide +kernel) fun h =>
  let h0 := pos h (eq4960 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq4930 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17474 (r : Model) : Yes (asgn r) (seeds 17474) :=
  moveClause r 17474 (sparseMask 0x2f424db) (by decide +kernel) fun h =>
  let h0 := neg h (eq4961 r) rfl
  let h1 := pos h (eq379 r) rfl
  h1 h0.1

theorem seed17475 (r : Model) : Yes (asgn r) (seeds 17475) :=
  moveClause r 17475 (sparseMask 0x24a024db) (by decide +kernel) fun h =>
  let h0 := neg h (eq4961 r) rfl
  let h1 := pos h (eq4931 r) rfl
  h1 h0.2

theorem seed17476 (r : Model) : Yes (asgn r) (seeds 17476) :=
  moveClause r 17476 (sparseMask 0x2f3249f24dc) (by decide +kernel) fun h =>
  let h0 := pos h (eq4961 r) rfl
  let h1 := neg h (eq379 r) rfl
  let h2 := neg h (eq4931 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17477 (r : Model) : Yes (asgn r) (seeds 17477) :=
  moveClause r 17477 (sparseMask 0x2fa24dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4962 r) rfl
  let h1 := pos h (eq382 r) rfl
  h1 h0.1

theorem seed17478 (r : Model) : Yes (asgn r) (seeds 17478) :=
  moveClause r 17478 (sparseMask 0x24a224dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4962 r) rfl
  let h1 := pos h (eq4932 r) rfl
  h1 h0.2

theorem seed17479 (r : Model) : Yes (asgn r) (seeds 17479) :=
  moveClause r 17479 (sparseMask 0x2f924a124de) (by decide +kernel) fun h =>
  let h0 := pos h (eq4962 r) rfl
  let h1 := neg h (eq382 r) rfl
  let h2 := neg h (eq4932 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17480 (r : Model) : Yes (asgn r) (seeds 17480) :=
  moveClause r 17480 (sparseMask 0x30024df) (by decide +kernel) fun h =>
  let h0 := neg h (eq4963 r) rfl
  let h1 := pos h (eq385 r) rfl
  h1 h0.1

theorem seed17481 (r : Model) : Yes (asgn r) (seeds 17481) :=
  moveClause r 17481 (sparseMask 0x24a424df) (by decide +kernel) fun h =>
  let h0 := neg h (eq4963 r) rfl
  let h1 := pos h (eq4933 r) rfl
  h1 h0.2

theorem seed17482 (r : Model) : Yes (asgn r) (seeds 17482) :=
  moveClause r 17482 (sparseMask 0x2ff24a324e0) (by decide +kernel) fun h =>
  let h0 := pos h (eq4963 r) rfl
  let h1 := neg h (eq385 r) rfl
  let h2 := neg h (eq4933 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17483 (r : Model) : Yes (asgn r) (seeds 17483) :=
  moveClause r 17483 (sparseMask 0x30624e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4964 r) rfl
  let h1 := pos h (eq388 r) rfl
  h1 h0.1

theorem seed17484 (r : Model) : Yes (asgn r) (seeds 17484) :=
  moveClause r 17484 (sparseMask 0x24a624e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4964 r) rfl
  let h1 := pos h (eq4934 r) rfl
  h1 h0.2

theorem seed17485 (r : Model) : Yes (asgn r) (seeds 17485) :=
  moveClause r 17485 (sparseMask 0x30524a524e2) (by decide +kernel) fun h =>
  let h0 := pos h (eq4964 r) rfl
  let h1 := neg h (eq388 r) rfl
  let h2 := neg h (eq4934 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17486 (r : Model) : Yes (asgn r) (seeds 17486) :=
  moveClause r 17486 (sparseMask 0x30c24e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4965 r) rfl
  let h1 := pos h (eq391 r) rfl
  h1 h0.1

theorem seed17487 (r : Model) : Yes (asgn r) (seeds 17487) :=
  moveClause r 17487 (sparseMask 0x24a824e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4965 r) rfl
  let h1 := pos h (eq4935 r) rfl
  h1 h0.2

theorem seed17488 (r : Model) : Yes (asgn r) (seeds 17488) :=
  moveClause r 17488 (sparseMask 0x30b24a724e4) (by decide +kernel) fun h =>
  let h0 := pos h (eq4965 r) rfl
  let h1 := neg h (eq391 r) rfl
  let h2 := neg h (eq4935 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17489 (r : Model) : Yes (asgn r) (seeds 17489) :=
  moveClause r 17489 (sparseMask 0x31224e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4966 r) rfl
  let h1 := pos h (eq394 r) rfl
  h1 h0.1

theorem seed17490 (r : Model) : Yes (asgn r) (seeds 17490) :=
  moveClause r 17490 (sparseMask 0x24aa24e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4966 r) rfl
  let h1 := pos h (eq4936 r) rfl
  h1 h0.2

theorem seed17491 (r : Model) : Yes (asgn r) (seeds 17491) :=
  moveClause r 17491 (sparseMask 0x31124a924e6) (by decide +kernel) fun h =>
  let h0 := pos h (eq4966 r) rfl
  let h1 := neg h (eq394 r) rfl
  let h2 := neg h (eq4936 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17492 (r : Model) : Yes (asgn r) (seeds 17492) :=
  moveClause r 17492 (sparseMask 0x249a24d424d624d824da24dc24de24e024e224e424e6) (by decide +kernel) fun h =>
  let h0 := pos h (eq4928 r) rfl
  let h1 := pos h (eq4957 r) rfl
  let h2 := pos h (eq4958 r) rfl
  let h3 := pos h (eq4959 r) rfl
  let h4 := pos h (eq4960 r) rfl
  let h5 := pos h (eq4961 r) rfl
  let h6 := pos h (eq4962 r) rfl
  let h7 := pos h (eq4963 r) rfl
  let h8 := pos h (eq4964 r) rfl
  let h9 := pos h (eq4965 r) rfl
  let h10 := pos h (eq4966 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 3 (by decide)).2.2.2.2 2 (by decide) h0
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1 ⟨⟨b.2,b.1⟩,t⟩
    · exact h2 ⟨⟨b.2,b.1⟩,t⟩
    · exact r.q.gir 2 b.1
    · exact h3 ⟨⟨b.2,(swap r 3 2 b.1)⟩,t⟩
    · exact h4 ⟨⟨b.2,(swap r 4 2 b.1)⟩,t⟩
    · exact h5 ⟨⟨b.2,(swap r 5 2 b.1)⟩,t⟩
    · exact h6 ⟨⟨b.2,(swap r 6 2 b.1)⟩,t⟩
    · exact h7 ⟨⟨b.2,(swap r 7 2 b.1)⟩,t⟩
    · exact h8 ⟨⟨b.2,(swap r 8 2 b.1)⟩,t⟩
    · exact h9 ⟨⟨b.2,(swap r 9 2 b.1)⟩,t⟩
    · exact h10 ⟨⟨b.2,(swap r 10 2 b.1)⟩,t⟩

theorem seed17493 (r : Model) : Yes (asgn r) (seeds 17493) :=
  moveClause r 17493 (sparseMask 0x6d24952499) (by decide +kernel) fun h =>
  let h0 := neg h (eq4928 r) rfl
  let h1 := neg h (eq4926 r) rfl
  let h2 := neg h (eq56 r) rfl
  (r.wit 3 (by decide)).1 2 0 h0 h1 (swap r 0 2 h2)

theorem seed17494 (r : Model) : Yes (asgn r) (seeds 17494) :=
  moveClause r 17494 (sparseMask 0x20524972499) (by decide +kernel) fun h =>
  let h0 := neg h (eq4928 r) rfl
  let h1 := neg h (eq4927 r) rfl
  let h2 := neg h (eq260 r) rfl
  (r.wit 3 (by decide)).1 2 1 h0 h1 (swap r 1 2 h2)

theorem seed17495 (r : Model) : Yes (asgn r) (seeds 17495) :=
  moveClause r 17495 (sparseMask 0xb41249d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4930 r) rfl
  let h1 := neg h (eq1442 r) rfl
  (r.wit 3 (by decide)).2.2.2.1 4 h0 ⟨(swap r 3 4 h1.2),h1.1⟩

theorem seed17496 (r : Model) : Yes (asgn r) (seeds 17496) :=
  moveClause r 17496 (sparseMask 0xb2424e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4967 r) rfl
  let h1 := pos h (eq1427 r) rfl
  h1 h0.1

theorem seed17497 (r : Model) : Yes (asgn r) (seeds 17497) :=
  moveClause r 17497 (sparseMask 0x249624e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4967 r) rfl
  let h1 := pos h (eq4926 r) rfl
  h1 h0.2

theorem seed17498 (r : Model) : Yes (asgn r) (seeds 17498) :=
  moveClause r 17498 (sparseMask 0xb23249524e8) (by decide +kernel) fun h =>
  let h0 := pos h (eq4967 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq4926 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17499 (r : Model) : Yes (asgn r) (seeds 17499) :=
  moveClause r 17499 (sparseMask 0xa0e24e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4968 r) rfl
  let h1 := pos h (eq1288 r) rfl
  h1 h0.1

theorem seed17500 (r : Model) : Yes (asgn r) (seeds 17500) :=
  moveClause r 17500 (sparseMask 0x249824e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4968 r) rfl
  let h1 := pos h (eq4927 r) rfl
  h1 h0.2

theorem seed17501 (r : Model) : Yes (asgn r) (seeds 17501) :=
  moveClause r 17501 (sparseMask 0xa0d249724ea) (by decide +kernel) fun h =>
  let h0 := pos h (eq4968 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq4927 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17502 (r : Model) : Yes (asgn r) (seeds 17502) :=
  moveClause r 17502 (sparseMask 0xa7e24eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4969 r) rfl
  let h1 := pos h (eq1344 r) rfl
  h1 h0.1

theorem seed17503 (r : Model) : Yes (asgn r) (seeds 17503) :=
  moveClause r 17503 (sparseMask 0x249a24eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4969 r) rfl
  let h1 := pos h (eq4928 r) rfl
  h1 h0.2

theorem seed17504 (r : Model) : Yes (asgn r) (seeds 17504) :=
  moveClause r 17504 (sparseMask 0xa7d249924ec) (by decide +kernel) fun h =>
  let h0 := pos h (eq4969 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq4928 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17505 (r : Model) : Yes (asgn r) (seeds 17505) :=
  moveClause r 17505 (sparseMask 0x249c24ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq4970 r) rfl
  let h1 := pos h (eq4929 r) rfl
  h1 h0.2

theorem seed17506 (r : Model) : Yes (asgn r) (seeds 17506) :=
  moveClause r 17506 (sparseMask 0x50a24ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq4971 r) rfl
  let h1 := pos h (eq646 r) rfl
  h1 h0.1

theorem seed17507 (r : Model) : Yes (asgn r) (seeds 17507) :=
  moveClause r 17507 (sparseMask 0x24a024ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq4971 r) rfl
  let h1 := pos h (eq4931 r) rfl
  h1 h0.2

theorem seed17508 (r : Model) : Yes (asgn r) (seeds 17508) :=
  moveClause r 17508 (sparseMask 0x51024f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4972 r) rfl
  let h1 := pos h (eq649 r) rfl
  h1 h0.1

theorem seed17509 (r : Model) : Yes (asgn r) (seeds 17509) :=
  moveClause r 17509 (sparseMask 0x24a224f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4972 r) rfl
  let h1 := pos h (eq4932 r) rfl
  h1 h0.2

theorem seed17510 (r : Model) : Yes (asgn r) (seeds 17510) :=
  moveClause r 17510 (sparseMask 0x50f24a124f2) (by decide +kernel) fun h =>
  let h0 := pos h (eq4972 r) rfl
  let h1 := neg h (eq649 r) rfl
  let h2 := neg h (eq4932 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17511 (r : Model) : Yes (asgn r) (seeds 17511) :=
  moveClause r 17511 (sparseMask 0x51624f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4973 r) rfl
  let h1 := pos h (eq652 r) rfl
  h1 h0.1

theorem seed17512 (r : Model) : Yes (asgn r) (seeds 17512) :=
  moveClause r 17512 (sparseMask 0x24a424f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4973 r) rfl
  let h1 := pos h (eq4933 r) rfl
  h1 h0.2

theorem seed17513 (r : Model) : Yes (asgn r) (seeds 17513) :=
  moveClause r 17513 (sparseMask 0x51524a324f4) (by decide +kernel) fun h =>
  let h0 := pos h (eq4973 r) rfl
  let h1 := neg h (eq652 r) rfl
  let h2 := neg h (eq4933 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17514 (r : Model) : Yes (asgn r) (seeds 17514) :=
  moveClause r 17514 (sparseMask 0x51c24f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4974 r) rfl
  let h1 := pos h (eq655 r) rfl
  h1 h0.1

theorem seed17515 (r : Model) : Yes (asgn r) (seeds 17515) :=
  moveClause r 17515 (sparseMask 0x24a624f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4974 r) rfl
  let h1 := pos h (eq4934 r) rfl
  h1 h0.2

theorem seed17516 (r : Model) : Yes (asgn r) (seeds 17516) :=
  moveClause r 17516 (sparseMask 0x51b24a524f6) (by decide +kernel) fun h =>
  let h0 := pos h (eq4974 r) rfl
  let h1 := neg h (eq655 r) rfl
  let h2 := neg h (eq4934 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17517 (r : Model) : Yes (asgn r) (seeds 17517) :=
  moveClause r 17517 (sparseMask 0x52224f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4975 r) rfl
  let h1 := pos h (eq658 r) rfl
  h1 h0.1

theorem seed17518 (r : Model) : Yes (asgn r) (seeds 17518) :=
  moveClause r 17518 (sparseMask 0x24a824f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4975 r) rfl
  let h1 := pos h (eq4935 r) rfl
  h1 h0.2

theorem seed17519 (r : Model) : Yes (asgn r) (seeds 17519) :=
  moveClause r 17519 (sparseMask 0x52124a724f8) (by decide +kernel) fun h =>
  let h0 := pos h (eq4975 r) rfl
  let h1 := neg h (eq658 r) rfl
  let h2 := neg h (eq4935 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17520 (r : Model) : Yes (asgn r) (seeds 17520) :=
  moveClause r 17520 (sparseMask 0x52824f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4976 r) rfl
  let h1 := pos h (eq661 r) rfl
  h1 h0.1

theorem seed17521 (r : Model) : Yes (asgn r) (seeds 17521) :=
  moveClause r 17521 (sparseMask 0x24aa24f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4976 r) rfl
  let h1 := pos h (eq4936 r) rfl
  h1 h0.2

theorem seed17522 (r : Model) : Yes (asgn r) (seeds 17522) :=
  moveClause r 17522 (sparseMask 0x52724a924fa) (by decide +kernel) fun h =>
  let h0 := pos h (eq4976 r) rfl
  let h1 := neg h (eq661 r) rfl
  let h2 := neg h (eq4936 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17523 (r : Model) : Yes (asgn r) (seeds 17523) :=
  moveClause r 17523 (sparseMask 0x249e24e824ea24ec24ee24f024f224f424f624f824fa) (by decide +kernel) fun h =>
  let h0 := pos h (eq4930 r) rfl
  let h1 := pos h (eq4967 r) rfl
  let h2 := pos h (eq4968 r) rfl
  let h3 := pos h (eq4969 r) rfl
  let h4 := pos h (eq4970 r) rfl
  let h5 := pos h (eq4971 r) rfl
  let h6 := pos h (eq4972 r) rfl
  let h7 := pos h (eq4973 r) rfl
  let h8 := pos h (eq4974 r) rfl
  let h9 := pos h (eq4975 r) rfl
  let h10 := pos h (eq4976 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 3 (by decide)).2.2.2.2 4 (by decide) h0
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1 ⟨⟨b.2,b.1⟩,t⟩
    · exact h2 ⟨⟨b.2,b.1⟩,t⟩
    · exact h3 ⟨⟨b.2,b.1⟩,t⟩
    · exact h4 ⟨⟨b.2,b.1⟩,t⟩
    · exact r.q.gir 4 b.1
    · exact h5 ⟨⟨b.2,(swap r 5 4 b.1)⟩,t⟩
    · exact h6 ⟨⟨b.2,(swap r 6 4 b.1)⟩,t⟩
    · exact h7 ⟨⟨b.2,(swap r 7 4 b.1)⟩,t⟩
    · exact h8 ⟨⟨b.2,(swap r 8 4 b.1)⟩,t⟩
    · exact h9 ⟨⟨b.2,(swap r 9 4 b.1)⟩,t⟩
    · exact h10 ⟨⟨b.2,(swap r 10 4 b.1)⟩,t⟩

theorem seed17524 (r : Model) : Yes (asgn r) (seeds 17524) :=
  moveClause r 17524 (sparseMask 0xe12495249d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4930 r) rfl
  let h1 := neg h (eq4926 r) rfl
  let h2 := neg h (eq114 r) rfl
  (r.wit 3 (by decide)).1 4 0 h0 h1 (swap r 0 4 h2)

theorem seed17525 (r : Model) : Yes (asgn r) (seeds 17525) :=
  moveClause r 17525 (sparseMask 0x2492497249d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4930 r) rfl
  let h1 := neg h (eq4927 r) rfl
  let h2 := neg h (eq294 r) rfl
  (r.wit 3 (by decide)).1 4 1 h0 h1 (swap r 1 4 h2)

theorem seed17526 (r : Model) : Yes (asgn r) (seeds 17526) :=
  moveClause r 17526 (sparseMask 0x3572499249d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4930 r) rfl
  let h1 := neg h (eq4928 r) rfl
  let h2 := neg h (eq429 r) rfl
  (r.wit 3 (by decide)).1 4 2 h0 h1 (swap r 2 4 h2)

theorem seed17527 (r : Model) : Yes (asgn r) (seeds 17527) :=
  moveClause r 17527 (sparseMask 0x401249f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4931 r) rfl
  let h1 := neg h (eq514 r) rfl
  (r.wit 3 (by decide)).2.2.2.1 5 h0 ⟨(swap r 3 5 h1.2),h1.1⟩

theorem seed17528 (r : Model) : Yes (asgn r) (seeds 17528) :=
  moveClause r 17528 (sparseMask 0xc524a0) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := pos h (eq4931 r) rfl
  h1 ((r.wit 3 (by decide)).2.2.1 5 h0)

theorem seed17529 (r : Model) : Yes (asgn r) (seeds 17529) :=
  moveClause r 17529 (sparseMask 0xb8224fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4977 r) rfl
  let h1 := pos h (eq1474 r) rfl
  h1 h0.1

theorem seed17530 (r : Model) : Yes (asgn r) (seeds 17530) :=
  moveClause r 17530 (sparseMask 0x249624fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4977 r) rfl
  let h1 := pos h (eq4926 r) rfl
  h1 h0.2

theorem seed17531 (r : Model) : Yes (asgn r) (seeds 17531) :=
  moveClause r 17531 (sparseMask 0xb81249524fc) (by decide +kernel) fun h =>
  let h0 := pos h (eq4977 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq4926 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17532 (r : Model) : Yes (asgn r) (seeds 17532) :=
  moveClause r 17532 (sparseMask 0xa1e24fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4978 r) rfl
  let h1 := pos h (eq1296 r) rfl
  h1 h0.1

theorem seed17533 (r : Model) : Yes (asgn r) (seeds 17533) :=
  moveClause r 17533 (sparseMask 0x249824fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4978 r) rfl
  let h1 := pos h (eq4927 r) rfl
  h1 h0.2

theorem seed17534 (r : Model) : Yes (asgn r) (seeds 17534) :=
  moveClause r 17534 (sparseMask 0xa1d249724fe) (by decide +kernel) fun h =>
  let h0 := pos h (eq4978 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq4927 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17535 (r : Model) : Yes (asgn r) (seeds 17535) :=
  moveClause r 17535 (sparseMask 0xa8c24ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq4979 r) rfl
  let h1 := pos h (eq1351 r) rfl
  h1 h0.1

theorem seed17536 (r : Model) : Yes (asgn r) (seeds 17536) :=
  moveClause r 17536 (sparseMask 0x249a24ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq4979 r) rfl
  let h1 := pos h (eq4928 r) rfl
  h1 h0.2

theorem seed17537 (r : Model) : Yes (asgn r) (seeds 17537) :=
  moveClause r 17537 (sparseMask 0xa8b24992500) (by decide +kernel) fun h =>
  let h0 := pos h (eq4979 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq4928 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17538 (r : Model) : Yes (asgn r) (seeds 17538) :=
  moveClause r 17538 (sparseMask 0x249c2501) (by decide +kernel) fun h =>
  let h0 := neg h (eq4980 r) rfl
  let h1 := pos h (eq4929 r) rfl
  h1 h0.2

theorem seed17539 (r : Model) : Yes (asgn r) (seeds 17539) :=
  moveClause r 17539 (sparseMask 0xb4e2503) (by decide +kernel) fun h =>
  let h0 := neg h (eq4981 r) rfl
  let h1 := pos h (eq1448 r) rfl
  h1 h0.1

theorem seed17540 (r : Model) : Yes (asgn r) (seeds 17540) :=
  moveClause r 17540 (sparseMask 0x249e2503) (by decide +kernel) fun h =>
  let h0 := neg h (eq4981 r) rfl
  let h1 := pos h (eq4930 r) rfl
  h1 h0.2

theorem seed17541 (r : Model) : Yes (asgn r) (seeds 17541) :=
  moveClause r 17541 (sparseMask 0xb4d249d2504) (by decide +kernel) fun h =>
  let h0 := pos h (eq4981 r) rfl
  let h1 := neg h (eq1448 r) rfl
  let h2 := neg h (eq4930 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17542 (r : Model) : Yes (asgn r) (seeds 17542) :=
  moveClause r 17542 (sparseMask 0x60a2505) (by decide +kernel) fun h =>
  let h0 := neg h (eq4982 r) rfl
  let h1 := pos h (eq774 r) rfl
  h1 h0.1

theorem seed17543 (r : Model) : Yes (asgn r) (seeds 17543) :=
  moveClause r 17543 (sparseMask 0x24a22505) (by decide +kernel) fun h =>
  let h0 := neg h (eq4982 r) rfl
  let h1 := pos h (eq4932 r) rfl
  h1 h0.2

theorem seed17544 (r : Model) : Yes (asgn r) (seeds 17544) :=
  moveClause r 17544 (sparseMask 0x60924a12506) (by decide +kernel) fun h =>
  let h0 := pos h (eq4982 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq4932 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17545 (r : Model) : Yes (asgn r) (seeds 17545) :=
  moveClause r 17545 (sparseMask 0x6102507) (by decide +kernel) fun h =>
  let h0 := neg h (eq4983 r) rfl
  let h1 := pos h (eq777 r) rfl
  h1 h0.1

theorem seed17546 (r : Model) : Yes (asgn r) (seeds 17546) :=
  moveClause r 17546 (sparseMask 0x24a42507) (by decide +kernel) fun h =>
  let h0 := neg h (eq4983 r) rfl
  let h1 := pos h (eq4933 r) rfl
  h1 h0.2

theorem seed17547 (r : Model) : Yes (asgn r) (seeds 17547) :=
  moveClause r 17547 (sparseMask 0x60f24a32508) (by decide +kernel) fun h =>
  let h0 := pos h (eq4983 r) rfl
  let h1 := neg h (eq777 r) rfl
  let h2 := neg h (eq4933 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17548 (r : Model) : Yes (asgn r) (seeds 17548) :=
  moveClause r 17548 (sparseMask 0x6162509) (by decide +kernel) fun h =>
  let h0 := neg h (eq4984 r) rfl
  let h1 := pos h (eq780 r) rfl
  h1 h0.1

theorem seed17549 (r : Model) : Yes (asgn r) (seeds 17549) :=
  moveClause r 17549 (sparseMask 0x24a62509) (by decide +kernel) fun h =>
  let h0 := neg h (eq4984 r) rfl
  let h1 := pos h (eq4934 r) rfl
  h1 h0.2

theorem seed17550 (r : Model) : Yes (asgn r) (seeds 17550) :=
  moveClause r 17550 (sparseMask 0x61524a5250a) (by decide +kernel) fun h =>
  let h0 := pos h (eq4984 r) rfl
  let h1 := neg h (eq780 r) rfl
  let h2 := neg h (eq4934 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17551 (r : Model) : Yes (asgn r) (seeds 17551) :=
  moveClause r 17551 (sparseMask 0x61c250b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4985 r) rfl
  let h1 := pos h (eq783 r) rfl
  h1 h0.1

theorem seed17552 (r : Model) : Yes (asgn r) (seeds 17552) :=
  moveClause r 17552 (sparseMask 0x24a8250b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4985 r) rfl
  let h1 := pos h (eq4935 r) rfl
  h1 h0.2

theorem seed17553 (r : Model) : Yes (asgn r) (seeds 17553) :=
  moveClause r 17553 (sparseMask 0x61b24a7250c) (by decide +kernel) fun h =>
  let h0 := pos h (eq4985 r) rfl
  let h1 := neg h (eq783 r) rfl
  let h2 := neg h (eq4935 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17554 (r : Model) : Yes (asgn r) (seeds 17554) :=
  moveClause r 17554 (sparseMask 0x622250d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4986 r) rfl
  let h1 := pos h (eq786 r) rfl
  h1 h0.1

theorem seed17555 (r : Model) : Yes (asgn r) (seeds 17555) :=
  moveClause r 17555 (sparseMask 0x24aa250d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4986 r) rfl
  let h1 := pos h (eq4936 r) rfl
  h1 h0.2

theorem seed17556 (r : Model) : Yes (asgn r) (seeds 17556) :=
  moveClause r 17556 (sparseMask 0x62124a9250e) (by decide +kernel) fun h =>
  let h0 := pos h (eq4986 r) rfl
  let h1 := neg h (eq786 r) rfl
  let h2 := neg h (eq4936 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17557 (r : Model) : Yes (asgn r) (seeds 17557) :=
  moveClause r 17557 (sparseMask 0x24a024fc24fe25002502250425062508250a250c250e) (by decide +kernel) fun h =>
  let h0 := pos h (eq4931 r) rfl
  let h1 := pos h (eq4977 r) rfl
  let h2 := pos h (eq4978 r) rfl
  let h3 := pos h (eq4979 r) rfl
  let h4 := pos h (eq4980 r) rfl
  let h5 := pos h (eq4981 r) rfl
  let h6 := pos h (eq4982 r) rfl
  let h7 := pos h (eq4983 r) rfl
  let h8 := pos h (eq4984 r) rfl
  let h9 := pos h (eq4985 r) rfl
  let h10 := pos h (eq4986 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 3 (by decide)).2.2.2.2 5 (by decide) h0
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1 ⟨⟨b.2,b.1⟩,t⟩
    · exact h2 ⟨⟨b.2,b.1⟩,t⟩
    · exact h3 ⟨⟨b.2,b.1⟩,t⟩
    · exact h4 ⟨⟨b.2,b.1⟩,t⟩
    · exact h5 ⟨⟨b.2,b.1⟩,t⟩
    · exact r.q.gir 5 b.1
    · exact h6 ⟨⟨b.2,(swap r 6 5 b.1)⟩,t⟩
    · exact h7 ⟨⟨b.2,(swap r 7 5 b.1)⟩,t⟩
    · exact h8 ⟨⟨b.2,(swap r 8 5 b.1)⟩,t⟩
    · exact h9 ⟨⟨b.2,(swap r 9 5 b.1)⟩,t⟩
    · exact h10 ⟨⟨b.2,(swap r 10 5 b.1)⟩,t⟩

theorem seed17558 (r : Model) : Yes (asgn r) (seeds 17558) :=
  moveClause r 17558 (sparseMask 0x2f2495249f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4931 r) rfl
  let h1 := neg h (eq4926 r) rfl
  let h2 := neg h (eq25 r) rfl
  (r.wit 3 (by decide)).1 5 0 h0 h1 (swap r 0 5 h2)

theorem seed17559 (r : Model) : Yes (asgn r) (seeds 17559) :=
  moveClause r 17559 (sparseMask 0x92497249f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4931 r) rfl
  let h1 := neg h (eq4927 r) rfl
  let h2 := neg h (eq6 r) rfl
  (r.wit 3 (by decide)).1 5 1 h0 h1 (swap r 1 5 h2)

theorem seed17560 (r : Model) : Yes (asgn r) (seeds 17560) :=
  moveClause r 17560 (sparseMask 0x712499249f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4931 r) rfl
  let h1 := neg h (eq4928 r) rfl
  let h2 := neg h (eq58 r) rfl
  (r.wit 3 (by decide)).1 5 2 h0 h1 (swap r 2 5 h2)

theorem seed17561 (r : Model) : Yes (asgn r) (seeds 17561) :=
  moveClause r 17561 (sparseMask 0xe5249d249f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4931 r) rfl
  let h1 := neg h (eq4930 r) rfl
  let h2 := neg h (eq116 r) rfl
  (r.wit 3 (by decide)).1 5 4 h0 h1 (swap r 4 5 h2)

theorem seed17562 (r : Model) : Yes (asgn r) (seeds 17562) :=
  moveClause r 17562 (sparseMask 0x40724a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4932 r) rfl
  let h1 := neg h (eq517 r) rfl
  (r.wit 3 (by decide)).2.2.2.1 6 h0 ⟨(swap r 3 6 h1.2),h1.1⟩

theorem seed17563 (r : Model) : Yes (asgn r) (seeds 17563) :=
  moveClause r 17563 (sparseMask 0xc924a2) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := pos h (eq4932 r) rfl
  h1 ((r.wit 3 (by decide)).2.2.1 6 h0)

theorem seed17564 (r : Model) : Yes (asgn r) (seeds 17564) :=
  moveClause r 17564 (sparseMask 0xbc8250f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4987 r) rfl
  let h1 := pos h (eq1509 r) rfl
  h1 h0.1

theorem seed17565 (r : Model) : Yes (asgn r) (seeds 17565) :=
  moveClause r 17565 (sparseMask 0x2496250f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4987 r) rfl
  let h1 := pos h (eq4926 r) rfl
  h1 h0.2

theorem seed17566 (r : Model) : Yes (asgn r) (seeds 17566) :=
  moveClause r 17566 (sparseMask 0xbc724952510) (by decide +kernel) fun h =>
  let h0 := pos h (eq4987 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq4926 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17567 (r : Model) : Yes (asgn r) (seeds 17567) :=
  moveClause r 17567 (sparseMask 0xa2c2511) (by decide +kernel) fun h =>
  let h0 := neg h (eq4988 r) rfl
  let h1 := pos h (eq1303 r) rfl
  h1 h0.1

theorem seed17568 (r : Model) : Yes (asgn r) (seeds 17568) :=
  moveClause r 17568 (sparseMask 0x24982511) (by decide +kernel) fun h =>
  let h0 := neg h (eq4988 r) rfl
  let h1 := pos h (eq4927 r) rfl
  h1 h0.2

theorem seed17569 (r : Model) : Yes (asgn r) (seeds 17569) :=
  moveClause r 17569 (sparseMask 0xa2b24972512) (by decide +kernel) fun h =>
  let h0 := pos h (eq4988 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq4927 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17570 (r : Model) : Yes (asgn r) (seeds 17570) :=
  moveClause r 17570 (sparseMask 0xa982513) (by decide +kernel) fun h =>
  let h0 := neg h (eq4989 r) rfl
  let h1 := pos h (eq1357 r) rfl
  h1 h0.1

theorem seed17571 (r : Model) : Yes (asgn r) (seeds 17571) :=
  moveClause r 17571 (sparseMask 0x249a2513) (by decide +kernel) fun h =>
  let h0 := neg h (eq4989 r) rfl
  let h1 := pos h (eq4928 r) rfl
  h1 h0.2

theorem seed17572 (r : Model) : Yes (asgn r) (seeds 17572) :=
  moveClause r 17572 (sparseMask 0xa9724992514) (by decide +kernel) fun h =>
  let h0 := pos h (eq4989 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq4928 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17573 (r : Model) : Yes (asgn r) (seeds 17573) :=
  moveClause r 17573 (sparseMask 0x249c2515) (by decide +kernel) fun h =>
  let h0 := neg h (eq4990 r) rfl
  let h1 := pos h (eq4929 r) rfl
  h1 h0.2

theorem seed17574 (r : Model) : Yes (asgn r) (seeds 17574) :=
  moveClause r 17574 (sparseMask 0xb5a2517) (by decide +kernel) fun h =>
  let h0 := neg h (eq4991 r) rfl
  let h1 := pos h (eq1454 r) rfl
  h1 h0.1

theorem seed17575 (r : Model) : Yes (asgn r) (seeds 17575) :=
  moveClause r 17575 (sparseMask 0x249e2517) (by decide +kernel) fun h =>
  let h0 := neg h (eq4991 r) rfl
  let h1 := pos h (eq4930 r) rfl
  h1 h0.2

theorem seed17576 (r : Model) : Yes (asgn r) (seeds 17576) :=
  moveClause r 17576 (sparseMask 0xb59249d2518) (by decide +kernel) fun h =>
  let h0 := pos h (eq4991 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq4930 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17577 (r : Model) : Yes (asgn r) (seeds 17577) :=
  moveClause r 17577 (sparseMask 0x6e82519) (by decide +kernel) fun h =>
  let h0 := neg h (eq4992 r) rfl
  let h1 := pos h (eq885 r) rfl
  h1 h0.1

theorem seed17578 (r : Model) : Yes (asgn r) (seeds 17578) :=
  moveClause r 17578 (sparseMask 0x24a02519) (by decide +kernel) fun h =>
  let h0 := neg h (eq4992 r) rfl
  let h1 := pos h (eq4931 r) rfl
  h1 h0.2

theorem seed17579 (r : Model) : Yes (asgn r) (seeds 17579) :=
  moveClause r 17579 (sparseMask 0x6e7249f251a) (by decide +kernel) fun h =>
  let h0 := pos h (eq4992 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq4931 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17580 (r : Model) : Yes (asgn r) (seeds 17580) :=
  moveClause r 17580 (sparseMask 0x6ee251b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4993 r) rfl
  let h1 := pos h (eq888 r) rfl
  h1 h0.1

theorem seed17581 (r : Model) : Yes (asgn r) (seeds 17581) :=
  moveClause r 17581 (sparseMask 0x24a4251b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4993 r) rfl
  let h1 := pos h (eq4933 r) rfl
  h1 h0.2

theorem seed17582 (r : Model) : Yes (asgn r) (seeds 17582) :=
  moveClause r 17582 (sparseMask 0x6ed24a3251c) (by decide +kernel) fun h =>
  let h0 := pos h (eq4993 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq4933 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17583 (r : Model) : Yes (asgn r) (seeds 17583) :=
  moveClause r 17583 (sparseMask 0x6f4251d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4994 r) rfl
  let h1 := pos h (eq891 r) rfl
  h1 h0.1

theorem seed17584 (r : Model) : Yes (asgn r) (seeds 17584) :=
  moveClause r 17584 (sparseMask 0x24a6251d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4994 r) rfl
  let h1 := pos h (eq4934 r) rfl
  h1 h0.2

theorem seed17585 (r : Model) : Yes (asgn r) (seeds 17585) :=
  moveClause r 17585 (sparseMask 0x6f324a5251e) (by decide +kernel) fun h =>
  let h0 := pos h (eq4994 r) rfl
  let h1 := neg h (eq891 r) rfl
  let h2 := neg h (eq4934 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17586 (r : Model) : Yes (asgn r) (seeds 17586) :=
  moveClause r 17586 (sparseMask 0x6fa251f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4995 r) rfl
  let h1 := pos h (eq894 r) rfl
  h1 h0.1

theorem seed17587 (r : Model) : Yes (asgn r) (seeds 17587) :=
  moveClause r 17587 (sparseMask 0x24a8251f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4995 r) rfl
  let h1 := pos h (eq4935 r) rfl
  h1 h0.2

theorem seed17588 (r : Model) : Yes (asgn r) (seeds 17588) :=
  moveClause r 17588 (sparseMask 0x6f924a72520) (by decide +kernel) fun h =>
  let h0 := pos h (eq4995 r) rfl
  let h1 := neg h (eq894 r) rfl
  let h2 := neg h (eq4935 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17589 (r : Model) : Yes (asgn r) (seeds 17589) :=
  moveClause r 17589 (sparseMask 0x7002521) (by decide +kernel) fun h =>
  let h0 := neg h (eq4996 r) rfl
  let h1 := pos h (eq897 r) rfl
  h1 h0.1

theorem seed17590 (r : Model) : Yes (asgn r) (seeds 17590) :=
  moveClause r 17590 (sparseMask 0x24aa2521) (by decide +kernel) fun h =>
  let h0 := neg h (eq4996 r) rfl
  let h1 := pos h (eq4936 r) rfl
  h1 h0.2

theorem seed17591 (r : Model) : Yes (asgn r) (seeds 17591) :=
  moveClause r 17591 (sparseMask 0x6ff24a92522) (by decide +kernel) fun h =>
  let h0 := pos h (eq4996 r) rfl
  let h1 := neg h (eq897 r) rfl
  let h2 := neg h (eq4936 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17592 (r : Model) : Yes (asgn r) (seeds 17592) :=
  moveClause r 17592 (sparseMask 0x24a225102512251425162518251a251c251e25202522) (by decide +kernel) fun h =>
  let h0 := pos h (eq4932 r) rfl
  let h1 := pos h (eq4987 r) rfl
  let h2 := pos h (eq4988 r) rfl
  let h3 := pos h (eq4989 r) rfl
  let h4 := pos h (eq4990 r) rfl
  let h5 := pos h (eq4991 r) rfl
  let h6 := pos h (eq4992 r) rfl
  let h7 := pos h (eq4993 r) rfl
  let h8 := pos h (eq4994 r) rfl
  let h9 := pos h (eq4995 r) rfl
  let h10 := pos h (eq4996 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 3 (by decide)).2.2.2.2 6 (by decide) h0
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1 ⟨⟨b.2,b.1⟩,t⟩
    · exact h2 ⟨⟨b.2,b.1⟩,t⟩
    · exact h3 ⟨⟨b.2,b.1⟩,t⟩
    · exact h4 ⟨⟨b.2,b.1⟩,t⟩
    · exact h5 ⟨⟨b.2,b.1⟩,t⟩
    · exact h6 ⟨⟨b.2,b.1⟩,t⟩
    · exact r.q.gir 6 b.1
    · exact h7 ⟨⟨b.2,(swap r 7 6 b.1)⟩,t⟩
    · exact h8 ⟨⟨b.2,(swap r 8 6 b.1)⟩,t⟩
    · exact h9 ⟨⟨b.2,(swap r 9 6 b.1)⟩,t⟩
    · exact h10 ⟨⟨b.2,(swap r 10 6 b.1)⟩,t⟩

theorem seed17593 (r : Model) : Yes (asgn r) (seeds 17593) :=
  moveClause r 17593 (sparseMask 0x39249524a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4932 r) rfl
  let h1 := neg h (eq4926 r) rfl
  let h2 := neg h (eq30 r) rfl
  (r.wit 3 (by decide)).1 6 0 h0 h1 (swap r 0 6 h2)

theorem seed17594 (r : Model) : Yes (asgn r) (seeds 17594) :=
  moveClause r 17594 (sparseMask 0xf249724a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4932 r) rfl
  let h1 := neg h (eq4927 r) rfl
  let h2 := neg h (eq9 r) rfl
  (r.wit 3 (by decide)).1 6 1 h0 h1 (swap r 1 6 h2)

theorem seed17595 (r : Model) : Yes (asgn r) (seeds 17595) :=
  moveClause r 17595 (sparseMask 0x75249924a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4932 r) rfl
  let h1 := neg h (eq4928 r) rfl
  let h2 := neg h (eq60 r) rfl
  (r.wit 3 (by decide)).1 6 2 h0 h1 (swap r 2 6 h2)

theorem seed17596 (r : Model) : Yes (asgn r) (seeds 17596) :=
  moveClause r 17596 (sparseMask 0xe9249d24a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4932 r) rfl
  let h1 := neg h (eq4930 r) rfl
  let h2 := neg h (eq118 r) rfl
  (r.wit 3 (by decide)).1 6 4 h0 h1 (swap r 4 6 h2)

theorem seed17597 (r : Model) : Yes (asgn r) (seeds 17597) :=
  moveClause r 17597 (sparseMask 0x11b249f24a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4932 r) rfl
  let h1 := neg h (eq4931 r) rfl
  let h2 := neg h (eq143 r) rfl
  (r.wit 3 (by decide)).1 6 5 h0 h1 (swap r 5 6 h2)

theorem seed17598 (r : Model) : Yes (asgn r) (seeds 17598) :=
  moveClause r 17598 (sparseMask 0x40d24a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4933 r) rfl
  let h1 := neg h (eq520 r) rfl
  (r.wit 3 (by decide)).2.2.2.1 7 h0 ⟨(swap r 3 7 h1.2),h1.1⟩

theorem seed17599 (r : Model) : Yes (asgn r) (seeds 17599) :=
  moveClause r 17599 (sparseMask 0xcd24a4) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := pos h (eq4933 r) rfl
  h1 ((r.wit 3 (by decide)).2.2.1 7 h0)

theorem seed17600 (r : Model) : Yes (asgn r) (seeds 17600) :=
  moveClause r 17600 (sparseMask 0xc0c2523) (by decide +kernel) fun h =>
  let h0 := neg h (eq4997 r) rfl
  let h1 := pos h (eq1543 r) rfl
  h1 h0.1

theorem seed17601 (r : Model) : Yes (asgn r) (seeds 17601) :=
  moveClause r 17601 (sparseMask 0x24962523) (by decide +kernel) fun h =>
  let h0 := neg h (eq4997 r) rfl
  let h1 := pos h (eq4926 r) rfl
  h1 h0.2

theorem seed17602 (r : Model) : Yes (asgn r) (seeds 17602) :=
  moveClause r 17602 (sparseMask 0xc0b24952524) (by decide +kernel) fun h =>
  let h0 := pos h (eq4997 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq4926 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17603 (r : Model) : Yes (asgn r) (seeds 17603) :=
  moveClause r 17603 (sparseMask 0xa382525) (by decide +kernel) fun h =>
  let h0 := neg h (eq4998 r) rfl
  let h1 := pos h (eq1309 r) rfl
  h1 h0.1

theorem seed17604 (r : Model) : Yes (asgn r) (seeds 17604) :=
  moveClause r 17604 (sparseMask 0x24982525) (by decide +kernel) fun h =>
  let h0 := neg h (eq4998 r) rfl
  let h1 := pos h (eq4927 r) rfl
  h1 h0.2

theorem seed17605 (r : Model) : Yes (asgn r) (seeds 17605) :=
  moveClause r 17605 (sparseMask 0xa3724972526) (by decide +kernel) fun h =>
  let h0 := pos h (eq4998 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq4927 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17606 (r : Model) : Yes (asgn r) (seeds 17606) :=
  moveClause r 17606 (sparseMask 0xaa22527) (by decide +kernel) fun h =>
  let h0 := neg h (eq4999 r) rfl
  let h1 := pos h (eq1362 r) rfl
  h1 h0.1

theorem seed17607 (r : Model) : Yes (asgn r) (seeds 17607) :=
  moveClause r 17607 (sparseMask 0x249a2527) (by decide +kernel) fun h =>
  let h0 := neg h (eq4999 r) rfl
  let h1 := pos h (eq4928 r) rfl
  h1 h0.2

theorem seed17608 (r : Model) : Yes (asgn r) (seeds 17608) :=
  moveClause r 17608 (sparseMask 0xaa124992528) (by decide +kernel) fun h =>
  let h0 := pos h (eq4999 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq4928 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17609 (r : Model) : Yes (asgn r) (seeds 17609) :=
  moveClause r 17609 (sparseMask 0x249c2529) (by decide +kernel) fun h =>
  let h0 := neg h (eq5000 r) rfl
  let h1 := pos h (eq4929 r) rfl
  h1 h0.2

theorem seed17610 (r : Model) : Yes (asgn r) (seeds 17610) :=
  moveClause r 17610 (sparseMask 0xb64252b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5001 r) rfl
  let h1 := pos h (eq1459 r) rfl
  h1 h0.1

theorem seed17611 (r : Model) : Yes (asgn r) (seeds 17611) :=
  moveClause r 17611 (sparseMask 0x249e252b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5001 r) rfl
  let h1 := pos h (eq4930 r) rfl
  h1 h0.2

theorem seed17612 (r : Model) : Yes (asgn r) (seeds 17612) :=
  moveClause r 17612 (sparseMask 0xb63249d252c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5001 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq4930 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17613 (r : Model) : Yes (asgn r) (seeds 17613) :=
  moveClause r 17613 (sparseMask 0x7b2252d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5002 r) rfl
  let h1 := pos h (eq986 r) rfl
  h1 h0.1

theorem seed17614 (r : Model) : Yes (asgn r) (seeds 17614) :=
  moveClause r 17614 (sparseMask 0x24a0252d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5002 r) rfl
  let h1 := pos h (eq4931 r) rfl
  h1 h0.2

theorem seed17615 (r : Model) : Yes (asgn r) (seeds 17615) :=
  moveClause r 17615 (sparseMask 0x7b1249f252e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5002 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq4931 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17616 (r : Model) : Yes (asgn r) (seeds 17616) :=
  moveClause r 17616 (sparseMask 0x7b6252f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5003 r) rfl
  let h1 := pos h (eq988 r) rfl
  h1 h0.1

theorem seed17617 (r : Model) : Yes (asgn r) (seeds 17617) :=
  moveClause r 17617 (sparseMask 0x24a2252f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5003 r) rfl
  let h1 := pos h (eq4932 r) rfl
  h1 h0.2

theorem seed17618 (r : Model) : Yes (asgn r) (seeds 17618) :=
  moveClause r 17618 (sparseMask 0x7b524a12530) (by decide +kernel) fun h =>
  let h0 := pos h (eq5003 r) rfl
  let h1 := neg h (eq988 r) rfl
  let h2 := neg h (eq4932 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17619 (r : Model) : Yes (asgn r) (seeds 17619) :=
  moveClause r 17619 (sparseMask 0x7bc2531) (by decide +kernel) fun h =>
  let h0 := neg h (eq5004 r) rfl
  let h1 := pos h (eq991 r) rfl
  h1 h0.1

theorem seed17620 (r : Model) : Yes (asgn r) (seeds 17620) :=
  moveClause r 17620 (sparseMask 0x24a62531) (by decide +kernel) fun h =>
  let h0 := neg h (eq5004 r) rfl
  let h1 := pos h (eq4934 r) rfl
  h1 h0.2

theorem seed17621 (r : Model) : Yes (asgn r) (seeds 17621) :=
  moveClause r 17621 (sparseMask 0x7bb24a52532) (by decide +kernel) fun h =>
  let h0 := pos h (eq5004 r) rfl
  let h1 := neg h (eq991 r) rfl
  let h2 := neg h (eq4934 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17622 (r : Model) : Yes (asgn r) (seeds 17622) :=
  moveClause r 17622 (sparseMask 0x7c22533) (by decide +kernel) fun h =>
  let h0 := neg h (eq5005 r) rfl
  let h1 := pos h (eq994 r) rfl
  h1 h0.1

theorem seed17623 (r : Model) : Yes (asgn r) (seeds 17623) :=
  moveClause r 17623 (sparseMask 0x24a82533) (by decide +kernel) fun h =>
  let h0 := neg h (eq5005 r) rfl
  let h1 := pos h (eq4935 r) rfl
  h1 h0.2

theorem seed17624 (r : Model) : Yes (asgn r) (seeds 17624) :=
  moveClause r 17624 (sparseMask 0x7c124a72534) (by decide +kernel) fun h =>
  let h0 := pos h (eq5005 r) rfl
  let h1 := neg h (eq994 r) rfl
  let h2 := neg h (eq4935 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17625 (r : Model) : Yes (asgn r) (seeds 17625) :=
  moveClause r 17625 (sparseMask 0x7c82535) (by decide +kernel) fun h =>
  let h0 := neg h (eq5006 r) rfl
  let h1 := pos h (eq997 r) rfl
  h1 h0.1

theorem seed17626 (r : Model) : Yes (asgn r) (seeds 17626) :=
  moveClause r 17626 (sparseMask 0x24aa2535) (by decide +kernel) fun h =>
  let h0 := neg h (eq5006 r) rfl
  let h1 := pos h (eq4936 r) rfl
  h1 h0.2

theorem seed17627 (r : Model) : Yes (asgn r) (seeds 17627) :=
  moveClause r 17627 (sparseMask 0x7c724a92536) (by decide +kernel) fun h =>
  let h0 := pos h (eq5006 r) rfl
  let h1 := neg h (eq997 r) rfl
  let h2 := neg h (eq4936 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17628 (r : Model) : Yes (asgn r) (seeds 17628) :=
  moveClause r 17628 (sparseMask 0x24a4252425262528252a252c252e2530253225342536) (by decide +kernel) fun h =>
  let h0 := pos h (eq4933 r) rfl
  let h1 := pos h (eq4997 r) rfl
  let h2 := pos h (eq4998 r) rfl
  let h3 := pos h (eq4999 r) rfl
  let h4 := pos h (eq5000 r) rfl
  let h5 := pos h (eq5001 r) rfl
  let h6 := pos h (eq5002 r) rfl
  let h7 := pos h (eq5003 r) rfl
  let h8 := pos h (eq5004 r) rfl
  let h9 := pos h (eq5005 r) rfl
  let h10 := pos h (eq5006 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 3 (by decide)).2.2.2.2 7 (by decide) h0
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1 ⟨⟨b.2,b.1⟩,t⟩
    · exact h2 ⟨⟨b.2,b.1⟩,t⟩
    · exact h3 ⟨⟨b.2,b.1⟩,t⟩
    · exact h4 ⟨⟨b.2,b.1⟩,t⟩
    · exact h5 ⟨⟨b.2,b.1⟩,t⟩
    · exact h6 ⟨⟨b.2,b.1⟩,t⟩
    · exact h7 ⟨⟨b.2,b.1⟩,t⟩
    · exact r.q.gir 7 b.1
    · exact h8 ⟨⟨b.2,(swap r 8 7 b.1)⟩,t⟩
    · exact h9 ⟨⟨b.2,(swap r 9 7 b.1)⟩,t⟩
    · exact h10 ⟨⟨b.2,(swap r 10 7 b.1)⟩,t⟩

theorem seed17629 (r : Model) : Yes (asgn r) (seeds 17629) :=
  moveClause r 17629 (sparseMask 0x43249524a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4933 r) rfl
  let h1 := neg h (eq4926 r) rfl
  let h2 := neg h (eq35 r) rfl
  (r.wit 3 (by decide)).1 7 0 h0 h1 (swap r 0 7 h2)

theorem seed17630 (r : Model) : Yes (asgn r) (seeds 17630) :=
  moveClause r 17630 (sparseMask 0x15249724a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4933 r) rfl
  let h1 := neg h (eq4927 r) rfl
  let h2 := neg h (eq12 r) rfl
  (r.wit 3 (by decide)).1 7 1 h0 h1 (swap r 1 7 h2)

theorem seed17631 (r : Model) : Yes (asgn r) (seeds 17631) :=
  moveClause r 17631 (sparseMask 0x79249924a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4933 r) rfl
  let h1 := neg h (eq4928 r) rfl
  let h2 := neg h (eq62 r) rfl
  (r.wit 3 (by decide)).1 7 2 h0 h1 (swap r 2 7 h2)

theorem seed17632 (r : Model) : Yes (asgn r) (seeds 17632) :=
  moveClause r 17632 (sparseMask 0xed249d24a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4933 r) rfl
  let h1 := neg h (eq4930 r) rfl
  let h2 := neg h (eq120 r) rfl
  (r.wit 3 (by decide)).1 7 4 h0 h1 (swap r 4 7 h2)

theorem seed17633 (r : Model) : Yes (asgn r) (seeds 17633) :=
  moveClause r 17633 (sparseMask 0x11f249f24a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4933 r) rfl
  let h1 := neg h (eq4931 r) rfl
  let h2 := neg h (eq145 r) rfl
  (r.wit 3 (by decide)).1 7 5 h0 h1 (swap r 5 7 h2)

theorem seed17634 (r : Model) : Yes (asgn r) (seeds 17634) :=
  moveClause r 17634 (sparseMask 0x14b24a124a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4933 r) rfl
  let h1 := neg h (eq4932 r) rfl
  let h2 := neg h (eq167 r) rfl
  (r.wit 3 (by decide)).1 7 6 h0 h1 (swap r 6 7 h2)

theorem seed17635 (r : Model) : Yes (asgn r) (seeds 17635) :=
  moveClause r 17635 (sparseMask 0x41324a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4934 r) rfl
  let h1 := neg h (eq523 r) rfl
  (r.wit 3 (by decide)).2.2.2.1 8 h0 ⟨(swap r 3 8 h1.2),h1.1⟩

theorem seed17636 (r : Model) : Yes (asgn r) (seeds 17636) :=
  moveClause r 17636 (sparseMask 0xd124a6) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := pos h (eq4934 r) rfl
  h1 ((r.wit 3 (by decide)).2.2.1 8 h0)

theorem seed17637 (r : Model) : Yes (asgn r) (seeds 17637) :=
  moveClause r 17637 (sparseMask 0xc4e2537) (by decide +kernel) fun h =>
  let h0 := neg h (eq5007 r) rfl
  let h1 := pos h (eq1576 r) rfl
  h1 h0.1

theorem seed17638 (r : Model) : Yes (asgn r) (seeds 17638) :=
  moveClause r 17638 (sparseMask 0x24962537) (by decide +kernel) fun h =>
  let h0 := neg h (eq5007 r) rfl
  let h1 := pos h (eq4926 r) rfl
  h1 h0.2

theorem seed17639 (r : Model) : Yes (asgn r) (seeds 17639) :=
  moveClause r 17639 (sparseMask 0xc4d24952538) (by decide +kernel) fun h =>
  let h0 := pos h (eq5007 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq4926 r) rfl
  h0 ⟨h1,h2⟩

end ElevenFiveSAT
