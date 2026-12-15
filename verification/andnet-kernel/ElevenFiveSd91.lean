import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed16380 (r : Model) : Yes (asgn r) (seeds 16380) :=
  moveClause r 16380 (sparseMask 0x22022229) (by decide +kernel) fun h =>
  let h0 := neg h (eq4616 r) rfl
  let h1 := pos h (eq4596 r) rfl
  h1 h0.2

theorem seed16381 (r : Model) : Yes (asgn r) (seeds 16381) :=
  moveClause r 16381 (sparseMask 0xad12201222a) (by decide +kernel) fun h =>
  let h0 := pos h (eq4616 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq4596 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16382 (r : Model) : Yes (asgn r) (seeds 16382) :=
  moveClause r 16382 (sparseMask 0xb34222b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4617 r) rfl
  let h1 := pos h (eq1435 r) rfl
  h1 h0.1

theorem seed16383 (r : Model) : Yes (asgn r) (seeds 16383) :=
  moveClause r 16383 (sparseMask 0x2204222b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4617 r) rfl
  let h1 := pos h (eq4597 r) rfl
  h1 h0.2

theorem seed16384 (r : Model) : Yes (asgn r) (seeds 16384) :=
  moveClause r 16384 (sparseMask 0xb332203222c) (by decide +kernel) fun h =>
  let h0 := pos h (eq4617 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq4597 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16385 (r : Model) : Yes (asgn r) (seeds 16385) :=
  moveClause r 16385 (sparseMask 0x2f4222d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4618 r) rfl
  let h1 := pos h (eq379 r) rfl
  h1 h0.1

theorem seed16386 (r : Model) : Yes (asgn r) (seeds 16386) :=
  moveClause r 16386 (sparseMask 0x2206222d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4618 r) rfl
  let h1 := pos h (eq4598 r) rfl
  h1 h0.2

theorem seed16387 (r : Model) : Yes (asgn r) (seeds 16387) :=
  moveClause r 16387 (sparseMask 0x2f32205222e) (by decide +kernel) fun h =>
  let h0 := pos h (eq4618 r) rfl
  let h1 := neg h (eq379 r) rfl
  let h2 := neg h (eq4598 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16388 (r : Model) : Yes (asgn r) (seeds 16388) :=
  moveClause r 16388 (sparseMask 0x2fa222f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4619 r) rfl
  let h1 := pos h (eq382 r) rfl
  h1 h0.1

theorem seed16389 (r : Model) : Yes (asgn r) (seeds 16389) :=
  moveClause r 16389 (sparseMask 0x2208222f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4619 r) rfl
  let h1 := pos h (eq4599 r) rfl
  h1 h0.2

theorem seed16390 (r : Model) : Yes (asgn r) (seeds 16390) :=
  moveClause r 16390 (sparseMask 0x2f922072230) (by decide +kernel) fun h =>
  let h0 := pos h (eq4619 r) rfl
  let h1 := neg h (eq382 r) rfl
  let h2 := neg h (eq4599 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16391 (r : Model) : Yes (asgn r) (seeds 16391) :=
  moveClause r 16391 (sparseMask 0x3002231) (by decide +kernel) fun h =>
  let h0 := neg h (eq4620 r) rfl
  let h1 := pos h (eq385 r) rfl
  h1 h0.1

theorem seed16392 (r : Model) : Yes (asgn r) (seeds 16392) :=
  moveClause r 16392 (sparseMask 0x220a2231) (by decide +kernel) fun h =>
  let h0 := neg h (eq4620 r) rfl
  let h1 := pos h (eq4600 r) rfl
  h1 h0.2

theorem seed16393 (r : Model) : Yes (asgn r) (seeds 16393) :=
  moveClause r 16393 (sparseMask 0x2ff22092232) (by decide +kernel) fun h =>
  let h0 := pos h (eq4620 r) rfl
  let h1 := neg h (eq385 r) rfl
  let h2 := neg h (eq4600 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16394 (r : Model) : Yes (asgn r) (seeds 16394) :=
  moveClause r 16394 (sparseMask 0x3062233) (by decide +kernel) fun h =>
  let h0 := neg h (eq4621 r) rfl
  let h1 := pos h (eq388 r) rfl
  h1 h0.1

theorem seed16395 (r : Model) : Yes (asgn r) (seeds 16395) :=
  moveClause r 16395 (sparseMask 0x220c2233) (by decide +kernel) fun h =>
  let h0 := neg h (eq4621 r) rfl
  let h1 := pos h (eq4601 r) rfl
  h1 h0.2

theorem seed16396 (r : Model) : Yes (asgn r) (seeds 16396) :=
  moveClause r 16396 (sparseMask 0x305220b2234) (by decide +kernel) fun h =>
  let h0 := pos h (eq4621 r) rfl
  let h1 := neg h (eq388 r) rfl
  let h2 := neg h (eq4601 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16397 (r : Model) : Yes (asgn r) (seeds 16397) :=
  moveClause r 16397 (sparseMask 0x30c2235) (by decide +kernel) fun h =>
  let h0 := neg h (eq4622 r) rfl
  let h1 := pos h (eq391 r) rfl
  h1 h0.1

theorem seed16398 (r : Model) : Yes (asgn r) (seeds 16398) :=
  moveClause r 16398 (sparseMask 0x220e2235) (by decide +kernel) fun h =>
  let h0 := neg h (eq4622 r) rfl
  let h1 := pos h (eq4602 r) rfl
  h1 h0.2

theorem seed16399 (r : Model) : Yes (asgn r) (seeds 16399) :=
  moveClause r 16399 (sparseMask 0x30b220d2236) (by decide +kernel) fun h =>
  let h0 := pos h (eq4622 r) rfl
  let h1 := neg h (eq391 r) rfl
  let h2 := neg h (eq4602 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16400 (r : Model) : Yes (asgn r) (seeds 16400) :=
  moveClause r 16400 (sparseMask 0x3122237) (by decide +kernel) fun h =>
  let h0 := neg h (eq4623 r) rfl
  let h1 := pos h (eq394 r) rfl
  h1 h0.1

theorem seed16401 (r : Model) : Yes (asgn r) (seeds 16401) :=
  moveClause r 16401 (sparseMask 0x22102237) (by decide +kernel) fun h =>
  let h0 := neg h (eq4623 r) rfl
  let h1 := pos h (eq4603 r) rfl
  h1 h0.2

theorem seed16402 (r : Model) : Yes (asgn r) (seeds 16402) :=
  moveClause r 16402 (sparseMask 0x311220f2238) (by decide +kernel) fun h =>
  let h0 := pos h (eq4623 r) rfl
  let h1 := neg h (eq394 r) rfl
  let h2 := neg h (eq4603 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16403 (r : Model) : Yes (asgn r) (seeds 16403) :=
  moveClause r 16403 (sparseMask 0x220022262228222a222c222e22302232223422362238) (by decide +kernel) fun h =>
  let h0 := pos h (eq4595 r) rfl
  let h1 := pos h (eq4614 r) rfl
  let h2 := pos h (eq4615 r) rfl
  let h3 := pos h (eq4616 r) rfl
  let h4 := pos h (eq4617 r) rfl
  let h5 := pos h (eq4618 r) rfl
  let h6 := pos h (eq4619 r) rfl
  let h7 := pos h (eq4620 r) rfl
  let h8 := pos h (eq4621 r) rfl
  let h9 := pos h (eq4622 r) rfl
  let h10 := pos h (eq4623 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 0 (by decide)).2.2.2.2 2 (by decide) h0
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

theorem seed16404 (r : Model) : Yes (asgn r) (seeds 16404) :=
  moveClause r 16404 (sparseMask 0x20521fd21ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq4595 r) rfl
  let h1 := neg h (eq4594 r) rfl
  let h2 := neg h (eq260 r) rfl
  (r.wit 0 (by decide)).1 2 1 h0 h1 (swap r 1 2 h2)

theorem seed16405 (r : Model) : Yes (asgn r) (seeds 16405) :=
  moveClause r 16405 (sparseMask 0x9e92201) (by decide +kernel) fun h =>
  let h0 := neg h (eq4596 r) rfl
  let h1 := neg h (eq1270 r) rfl
  (r.wit 0 (by decide)).2.2.2.1 3 h0 ⟨(swap r 0 3 h1.2),h1.1⟩

theorem seed16406 (r : Model) : Yes (asgn r) (seeds 16406) :=
  moveClause r 16406 (sparseMask 0x21fc2239) (by decide +kernel) fun h =>
  let h0 := neg h (eq4624 r) rfl
  let h1 := pos h (eq4593 r) rfl
  h1 h0.2

theorem seed16407 (r : Model) : Yes (asgn r) (seeds 16407) :=
  moveClause r 16407 (sparseMask 0x9fa223b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4625 r) rfl
  let h1 := pos h (eq1278 r) rfl
  h1 h0.1

theorem seed16408 (r : Model) : Yes (asgn r) (seeds 16408) :=
  moveClause r 16408 (sparseMask 0x21fe223b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4625 r) rfl
  let h1 := pos h (eq4594 r) rfl
  h1 h0.2

theorem seed16409 (r : Model) : Yes (asgn r) (seeds 16409) :=
  moveClause r 16409 (sparseMask 0x9f921fd223c) (by decide +kernel) fun h =>
  let h0 := pos h (eq4625 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq4594 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16410 (r : Model) : Yes (asgn r) (seeds 16410) :=
  moveClause r 16410 (sparseMask 0xa6e223d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4626 r) rfl
  let h1 := pos h (eq1336 r) rfl
  h1 h0.1

theorem seed16411 (r : Model) : Yes (asgn r) (seeds 16411) :=
  moveClause r 16411 (sparseMask 0x2200223d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4626 r) rfl
  let h1 := pos h (eq4595 r) rfl
  h1 h0.2

theorem seed16412 (r : Model) : Yes (asgn r) (seeds 16412) :=
  moveClause r 16412 (sparseMask 0xa6d21ff223e) (by decide +kernel) fun h =>
  let h0 := pos h (eq4626 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq4595 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16413 (r : Model) : Yes (asgn r) (seeds 16413) :=
  moveClause r 16413 (sparseMask 0xb42223f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4627 r) rfl
  let h1 := pos h (eq1442 r) rfl
  h1 h0.1

theorem seed16414 (r : Model) : Yes (asgn r) (seeds 16414) :=
  moveClause r 16414 (sparseMask 0x2204223f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4627 r) rfl
  let h1 := pos h (eq4597 r) rfl
  h1 h0.2

theorem seed16415 (r : Model) : Yes (asgn r) (seeds 16415) :=
  moveClause r 16415 (sparseMask 0xb4122032240) (by decide +kernel) fun h =>
  let h0 := pos h (eq4627 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq4597 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16416 (r : Model) : Yes (asgn r) (seeds 16416) :=
  moveClause r 16416 (sparseMask 0x4022241) (by decide +kernel) fun h =>
  let h0 := neg h (eq4628 r) rfl
  let h1 := pos h (eq514 r) rfl
  h1 h0.1

theorem seed16417 (r : Model) : Yes (asgn r) (seeds 16417) :=
  moveClause r 16417 (sparseMask 0x22062241) (by decide +kernel) fun h =>
  let h0 := neg h (eq4628 r) rfl
  let h1 := pos h (eq4598 r) rfl
  h1 h0.2

theorem seed16418 (r : Model) : Yes (asgn r) (seeds 16418) :=
  moveClause r 16418 (sparseMask 0x40122052242) (by decide +kernel) fun h =>
  let h0 := pos h (eq4628 r) rfl
  let h1 := neg h (eq514 r) rfl
  let h2 := neg h (eq4598 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16419 (r : Model) : Yes (asgn r) (seeds 16419) :=
  moveClause r 16419 (sparseMask 0x4082243) (by decide +kernel) fun h =>
  let h0 := neg h (eq4629 r) rfl
  let h1 := pos h (eq517 r) rfl
  h1 h0.1

theorem seed16420 (r : Model) : Yes (asgn r) (seeds 16420) :=
  moveClause r 16420 (sparseMask 0x22082243) (by decide +kernel) fun h =>
  let h0 := neg h (eq4629 r) rfl
  let h1 := pos h (eq4599 r) rfl
  h1 h0.2

theorem seed16421 (r : Model) : Yes (asgn r) (seeds 16421) :=
  moveClause r 16421 (sparseMask 0x40722072244) (by decide +kernel) fun h =>
  let h0 := pos h (eq4629 r) rfl
  let h1 := neg h (eq517 r) rfl
  let h2 := neg h (eq4599 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16422 (r : Model) : Yes (asgn r) (seeds 16422) :=
  moveClause r 16422 (sparseMask 0x40e2245) (by decide +kernel) fun h =>
  let h0 := neg h (eq4630 r) rfl
  let h1 := pos h (eq520 r) rfl
  h1 h0.1

theorem seed16423 (r : Model) : Yes (asgn r) (seeds 16423) :=
  moveClause r 16423 (sparseMask 0x220a2245) (by decide +kernel) fun h =>
  let h0 := neg h (eq4630 r) rfl
  let h1 := pos h (eq4600 r) rfl
  h1 h0.2

theorem seed16424 (r : Model) : Yes (asgn r) (seeds 16424) :=
  moveClause r 16424 (sparseMask 0x40d22092246) (by decide +kernel) fun h =>
  let h0 := pos h (eq4630 r) rfl
  let h1 := neg h (eq520 r) rfl
  let h2 := neg h (eq4600 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16425 (r : Model) : Yes (asgn r) (seeds 16425) :=
  moveClause r 16425 (sparseMask 0x4142247) (by decide +kernel) fun h =>
  let h0 := neg h (eq4631 r) rfl
  let h1 := pos h (eq523 r) rfl
  h1 h0.1

theorem seed16426 (r : Model) : Yes (asgn r) (seeds 16426) :=
  moveClause r 16426 (sparseMask 0x220c2247) (by decide +kernel) fun h =>
  let h0 := neg h (eq4631 r) rfl
  let h1 := pos h (eq4601 r) rfl
  h1 h0.2

theorem seed16427 (r : Model) : Yes (asgn r) (seeds 16427) :=
  moveClause r 16427 (sparseMask 0x413220b2248) (by decide +kernel) fun h =>
  let h0 := pos h (eq4631 r) rfl
  let h1 := neg h (eq523 r) rfl
  let h2 := neg h (eq4601 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16428 (r : Model) : Yes (asgn r) (seeds 16428) :=
  moveClause r 16428 (sparseMask 0x41a2249) (by decide +kernel) fun h =>
  let h0 := neg h (eq4632 r) rfl
  let h1 := pos h (eq526 r) rfl
  h1 h0.1

theorem seed16429 (r : Model) : Yes (asgn r) (seeds 16429) :=
  moveClause r 16429 (sparseMask 0x220e2249) (by decide +kernel) fun h =>
  let h0 := neg h (eq4632 r) rfl
  let h1 := pos h (eq4602 r) rfl
  h1 h0.2

theorem seed16430 (r : Model) : Yes (asgn r) (seeds 16430) :=
  moveClause r 16430 (sparseMask 0x419220d224a) (by decide +kernel) fun h =>
  let h0 := pos h (eq4632 r) rfl
  let h1 := neg h (eq526 r) rfl
  let h2 := neg h (eq4602 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16431 (r : Model) : Yes (asgn r) (seeds 16431) :=
  moveClause r 16431 (sparseMask 0x420224b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4633 r) rfl
  let h1 := pos h (eq529 r) rfl
  h1 h0.1

theorem seed16432 (r : Model) : Yes (asgn r) (seeds 16432) :=
  moveClause r 16432 (sparseMask 0x2210224b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4633 r) rfl
  let h1 := pos h (eq4603 r) rfl
  h1 h0.2

theorem seed16433 (r : Model) : Yes (asgn r) (seeds 16433) :=
  moveClause r 16433 (sparseMask 0x41f220f224c) (by decide +kernel) fun h =>
  let h0 := pos h (eq4633 r) rfl
  let h1 := neg h (eq529 r) rfl
  let h2 := neg h (eq4603 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16434 (r : Model) : Yes (asgn r) (seeds 16434) :=
  moveClause r 16434 (sparseMask 0x2202223a223c223e22402242224422462248224a224c) (by decide +kernel) fun h =>
  let h0 := pos h (eq4596 r) rfl
  let h1 := pos h (eq4624 r) rfl
  let h2 := pos h (eq4625 r) rfl
  let h3 := pos h (eq4626 r) rfl
  let h4 := pos h (eq4627 r) rfl
  let h5 := pos h (eq4628 r) rfl
  let h6 := pos h (eq4629 r) rfl
  let h7 := pos h (eq4630 r) rfl
  let h8 := pos h (eq4631 r) rfl
  let h9 := pos h (eq4632 r) rfl
  let h10 := pos h (eq4633 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 0 (by decide)).2.2.2.2 3 (by decide) h0
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1 ⟨⟨b.2,b.1⟩,t⟩
    · exact h2 ⟨⟨b.2,b.1⟩,t⟩
    · exact h3 ⟨⟨b.2,b.1⟩,t⟩
    · exact r.q.gir 3 b.1
    · exact h4 ⟨⟨b.2,(swap r 4 3 b.1)⟩,t⟩
    · exact h5 ⟨⟨b.2,(swap r 5 3 b.1)⟩,t⟩
    · exact h6 ⟨⟨b.2,(swap r 6 3 b.1)⟩,t⟩
    · exact h7 ⟨⟨b.2,(swap r 7 3 b.1)⟩,t⟩
    · exact h8 ⟨⟨b.2,(swap r 8 3 b.1)⟩,t⟩
    · exact h9 ⟨⟨b.2,(swap r 9 3 b.1)⟩,t⟩
    · exact h10 ⟨⟨b.2,(swap r 10 3 b.1)⟩,t⟩

theorem seed16435 (r : Model) : Yes (asgn r) (seeds 16435) :=
  moveClause r 16435 (sparseMask 0x22721fd2201) (by decide +kernel) fun h =>
  let h0 := neg h (eq4596 r) rfl
  let h1 := neg h (eq4594 r) rfl
  let h2 := neg h (eq277 r) rfl
  (r.wit 0 (by decide)).1 3 1 h0 h1 (swap r 1 3 h2)

theorem seed16436 (r : Model) : Yes (asgn r) (seeds 16436) :=
  moveClause r 16436 (sparseMask 0x33521ff2201) (by decide +kernel) fun h =>
  let h0 := neg h (eq4596 r) rfl
  let h1 := neg h (eq4595 r) rfl
  let h2 := neg h (eq412 r) rfl
  (r.wit 0 (by decide)).1 3 2 h0 h1 (swap r 2 3 h2)

theorem seed16437 (r : Model) : Yes (asgn r) (seeds 16437) :=
  moveClause r 16437 (sparseMask 0x9fd2203) (by decide +kernel) fun h =>
  let h0 := neg h (eq4597 r) rfl
  let h1 := neg h (eq1280 r) rfl
  (r.wit 0 (by decide)).2.2.2.1 4 h0 ⟨(swap r 0 4 h1.2),h1.1⟩

theorem seed16438 (r : Model) : Yes (asgn r) (seeds 16438) :=
  moveClause r 16438 (sparseMask 0x21fc224d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4634 r) rfl
  let h1 := pos h (eq4593 r) rfl
  h1 h0.2

theorem seed16439 (r : Model) : Yes (asgn r) (seeds 16439) :=
  moveClause r 16439 (sparseMask 0xa0e224f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4635 r) rfl
  let h1 := pos h (eq1288 r) rfl
  h1 h0.1

theorem seed16440 (r : Model) : Yes (asgn r) (seeds 16440) :=
  moveClause r 16440 (sparseMask 0x21fe224f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4635 r) rfl
  let h1 := pos h (eq4594 r) rfl
  h1 h0.2

theorem seed16441 (r : Model) : Yes (asgn r) (seeds 16441) :=
  moveClause r 16441 (sparseMask 0xa0d21fd2250) (by decide +kernel) fun h =>
  let h0 := pos h (eq4635 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq4594 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16442 (r : Model) : Yes (asgn r) (seeds 16442) :=
  moveClause r 16442 (sparseMask 0xa7e2251) (by decide +kernel) fun h =>
  let h0 := neg h (eq4636 r) rfl
  let h1 := pos h (eq1344 r) rfl
  h1 h0.1

theorem seed16443 (r : Model) : Yes (asgn r) (seeds 16443) :=
  moveClause r 16443 (sparseMask 0x22002251) (by decide +kernel) fun h =>
  let h0 := neg h (eq4636 r) rfl
  let h1 := pos h (eq4595 r) rfl
  h1 h0.2

theorem seed16444 (r : Model) : Yes (asgn r) (seeds 16444) :=
  moveClause r 16444 (sparseMask 0xa7d21ff2252) (by decide +kernel) fun h =>
  let h0 := pos h (eq4636 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq4595 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16445 (r : Model) : Yes (asgn r) (seeds 16445) :=
  moveClause r 16445 (sparseMask 0xae02253) (by decide +kernel) fun h =>
  let h0 := neg h (eq4637 r) rfl
  let h1 := pos h (eq1393 r) rfl
  h1 h0.1

theorem seed16446 (r : Model) : Yes (asgn r) (seeds 16446) :=
  moveClause r 16446 (sparseMask 0x22022253) (by decide +kernel) fun h =>
  let h0 := neg h (eq4637 r) rfl
  let h1 := pos h (eq4596 r) rfl
  h1 h0.2

theorem seed16447 (r : Model) : Yes (asgn r) (seeds 16447) :=
  moveClause r 16447 (sparseMask 0xadf22012254) (by decide +kernel) fun h =>
  let h0 := pos h (eq4637 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq4596 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16448 (r : Model) : Yes (asgn r) (seeds 16448) :=
  moveClause r 16448 (sparseMask 0x50a2255) (by decide +kernel) fun h =>
  let h0 := neg h (eq4638 r) rfl
  let h1 := pos h (eq646 r) rfl
  h1 h0.1

theorem seed16449 (r : Model) : Yes (asgn r) (seeds 16449) :=
  moveClause r 16449 (sparseMask 0x22062255) (by decide +kernel) fun h =>
  let h0 := neg h (eq4638 r) rfl
  let h1 := pos h (eq4598 r) rfl
  h1 h0.2

theorem seed16450 (r : Model) : Yes (asgn r) (seeds 16450) :=
  moveClause r 16450 (sparseMask 0x50922052256) (by decide +kernel) fun h =>
  let h0 := pos h (eq4638 r) rfl
  let h1 := neg h (eq646 r) rfl
  let h2 := neg h (eq4598 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16451 (r : Model) : Yes (asgn r) (seeds 16451) :=
  moveClause r 16451 (sparseMask 0x5102257) (by decide +kernel) fun h =>
  let h0 := neg h (eq4639 r) rfl
  let h1 := pos h (eq649 r) rfl
  h1 h0.1

theorem seed16452 (r : Model) : Yes (asgn r) (seeds 16452) :=
  moveClause r 16452 (sparseMask 0x22082257) (by decide +kernel) fun h =>
  let h0 := neg h (eq4639 r) rfl
  let h1 := pos h (eq4599 r) rfl
  h1 h0.2

theorem seed16453 (r : Model) : Yes (asgn r) (seeds 16453) :=
  moveClause r 16453 (sparseMask 0x50f22072258) (by decide +kernel) fun h =>
  let h0 := pos h (eq4639 r) rfl
  let h1 := neg h (eq649 r) rfl
  let h2 := neg h (eq4599 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16454 (r : Model) : Yes (asgn r) (seeds 16454) :=
  moveClause r 16454 (sparseMask 0x5162259) (by decide +kernel) fun h =>
  let h0 := neg h (eq4640 r) rfl
  let h1 := pos h (eq652 r) rfl
  h1 h0.1

theorem seed16455 (r : Model) : Yes (asgn r) (seeds 16455) :=
  moveClause r 16455 (sparseMask 0x220a2259) (by decide +kernel) fun h =>
  let h0 := neg h (eq4640 r) rfl
  let h1 := pos h (eq4600 r) rfl
  h1 h0.2

theorem seed16456 (r : Model) : Yes (asgn r) (seeds 16456) :=
  moveClause r 16456 (sparseMask 0x5152209225a) (by decide +kernel) fun h =>
  let h0 := pos h (eq4640 r) rfl
  let h1 := neg h (eq652 r) rfl
  let h2 := neg h (eq4600 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16457 (r : Model) : Yes (asgn r) (seeds 16457) :=
  moveClause r 16457 (sparseMask 0x51c225b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4641 r) rfl
  let h1 := pos h (eq655 r) rfl
  h1 h0.1

theorem seed16458 (r : Model) : Yes (asgn r) (seeds 16458) :=
  moveClause r 16458 (sparseMask 0x220c225b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4641 r) rfl
  let h1 := pos h (eq4601 r) rfl
  h1 h0.2

theorem seed16459 (r : Model) : Yes (asgn r) (seeds 16459) :=
  moveClause r 16459 (sparseMask 0x51b220b225c) (by decide +kernel) fun h =>
  let h0 := pos h (eq4641 r) rfl
  let h1 := neg h (eq655 r) rfl
  let h2 := neg h (eq4601 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16460 (r : Model) : Yes (asgn r) (seeds 16460) :=
  moveClause r 16460 (sparseMask 0x522225d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4642 r) rfl
  let h1 := pos h (eq658 r) rfl
  h1 h0.1

theorem seed16461 (r : Model) : Yes (asgn r) (seeds 16461) :=
  moveClause r 16461 (sparseMask 0x220e225d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4642 r) rfl
  let h1 := pos h (eq4602 r) rfl
  h1 h0.2

theorem seed16462 (r : Model) : Yes (asgn r) (seeds 16462) :=
  moveClause r 16462 (sparseMask 0x521220d225e) (by decide +kernel) fun h =>
  let h0 := pos h (eq4642 r) rfl
  let h1 := neg h (eq658 r) rfl
  let h2 := neg h (eq4602 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16463 (r : Model) : Yes (asgn r) (seeds 16463) :=
  moveClause r 16463 (sparseMask 0x528225f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4643 r) rfl
  let h1 := pos h (eq661 r) rfl
  h1 h0.1

theorem seed16464 (r : Model) : Yes (asgn r) (seeds 16464) :=
  moveClause r 16464 (sparseMask 0x2210225f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4643 r) rfl
  let h1 := pos h (eq4603 r) rfl
  h1 h0.2

theorem seed16465 (r : Model) : Yes (asgn r) (seeds 16465) :=
  moveClause r 16465 (sparseMask 0x527220f2260) (by decide +kernel) fun h =>
  let h0 := pos h (eq4643 r) rfl
  let h1 := neg h (eq661 r) rfl
  let h2 := neg h (eq4603 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16466 (r : Model) : Yes (asgn r) (seeds 16466) :=
  moveClause r 16466 (sparseMask 0x2204224e22502252225422562258225a225c225e2260) (by decide +kernel) fun h =>
  let h0 := pos h (eq4597 r) rfl
  let h1 := pos h (eq4634 r) rfl
  let h2 := pos h (eq4635 r) rfl
  let h3 := pos h (eq4636 r) rfl
  let h4 := pos h (eq4637 r) rfl
  let h5 := pos h (eq4638 r) rfl
  let h6 := pos h (eq4639 r) rfl
  let h7 := pos h (eq4640 r) rfl
  let h8 := pos h (eq4641 r) rfl
  let h9 := pos h (eq4642 r) rfl
  let h10 := pos h (eq4643 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 0 (by decide)).2.2.2.2 4 (by decide) h0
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

theorem seed16467 (r : Model) : Yes (asgn r) (seeds 16467) :=
  moveClause r 16467 (sparseMask 0x24921fd2203) (by decide +kernel) fun h =>
  let h0 := neg h (eq4597 r) rfl
  let h1 := neg h (eq4594 r) rfl
  let h2 := neg h (eq294 r) rfl
  (r.wit 0 (by decide)).1 4 1 h0 h1 (swap r 1 4 h2)

theorem seed16468 (r : Model) : Yes (asgn r) (seeds 16468) :=
  moveClause r 16468 (sparseMask 0x35721ff2203) (by decide +kernel) fun h =>
  let h0 := neg h (eq4597 r) rfl
  let h1 := neg h (eq4595 r) rfl
  let h2 := neg h (eq429 r) rfl
  (r.wit 0 (by decide)).1 4 2 h0 h1 (swap r 2 4 h2)

theorem seed16469 (r : Model) : Yes (asgn r) (seeds 16469) :=
  moveClause r 16469 (sparseMask 0x45f22012203) (by decide +kernel) fun h =>
  let h0 := neg h (eq4597 r) rfl
  let h1 := neg h (eq4596 r) rfl
  let h2 := neg h (eq561 r) rfl
  (r.wit 0 (by decide)).1 4 3 h0 h1 (swap r 3 4 h2)

theorem seed16470 (r : Model) : Yes (asgn r) (seeds 16470) :=
  moveClause r 16470 (sparseMask 0x332205) (by decide +kernel) fun h =>
  let h0 := neg h (eq4598 r) rfl
  let h1 := neg h (eq27 r) rfl
  (r.wit 0 (by decide)).2.2.2.1 5 h0 ⟨(swap r 0 5 h1.2),h1.1⟩

theorem seed16471 (r : Model) : Yes (asgn r) (seeds 16471) :=
  moveClause r 16471 (sparseMask 0x72206) (by decide +kernel) fun h =>
  let h0 := neg h (eq5 r) rfl
  let h1 := pos h (eq4598 r) rfl
  h1 ((r.wit 0 (by decide)).2.2.1 5 h0)

theorem seed16472 (r : Model) : Yes (asgn r) (seeds 16472) :=
  moveClause r 16472 (sparseMask 0x21fc2261) (by decide +kernel) fun h =>
  let h0 := neg h (eq4644 r) rfl
  let h1 := pos h (eq4593 r) rfl
  h1 h0.2

theorem seed16473 (r : Model) : Yes (asgn r) (seeds 16473) :=
  moveClause r 16473 (sparseMask 0xa1e2263) (by decide +kernel) fun h =>
  let h0 := neg h (eq4645 r) rfl
  let h1 := pos h (eq1296 r) rfl
  h1 h0.1

theorem seed16474 (r : Model) : Yes (asgn r) (seeds 16474) :=
  moveClause r 16474 (sparseMask 0x21fe2263) (by decide +kernel) fun h =>
  let h0 := neg h (eq4645 r) rfl
  let h1 := pos h (eq4594 r) rfl
  h1 h0.2

theorem seed16475 (r : Model) : Yes (asgn r) (seeds 16475) :=
  moveClause r 16475 (sparseMask 0xa1d21fd2264) (by decide +kernel) fun h =>
  let h0 := pos h (eq4645 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq4594 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16476 (r : Model) : Yes (asgn r) (seeds 16476) :=
  moveClause r 16476 (sparseMask 0xa8c2265) (by decide +kernel) fun h =>
  let h0 := neg h (eq4646 r) rfl
  let h1 := pos h (eq1351 r) rfl
  h1 h0.1

theorem seed16477 (r : Model) : Yes (asgn r) (seeds 16477) :=
  moveClause r 16477 (sparseMask 0x22002265) (by decide +kernel) fun h =>
  let h0 := neg h (eq4646 r) rfl
  let h1 := pos h (eq4595 r) rfl
  h1 h0.2

theorem seed16478 (r : Model) : Yes (asgn r) (seeds 16478) :=
  moveClause r 16478 (sparseMask 0xa8b21ff2266) (by decide +kernel) fun h =>
  let h0 := pos h (eq4646 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq4595 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16479 (r : Model) : Yes (asgn r) (seeds 16479) :=
  moveClause r 16479 (sparseMask 0xaee2267) (by decide +kernel) fun h =>
  let h0 := neg h (eq4647 r) rfl
  let h1 := pos h (eq1400 r) rfl
  h1 h0.1

theorem seed16480 (r : Model) : Yes (asgn r) (seeds 16480) :=
  moveClause r 16480 (sparseMask 0x22022267) (by decide +kernel) fun h =>
  let h0 := neg h (eq4647 r) rfl
  let h1 := pos h (eq4596 r) rfl
  h1 h0.2

theorem seed16481 (r : Model) : Yes (asgn r) (seeds 16481) :=
  moveClause r 16481 (sparseMask 0xaed22012268) (by decide +kernel) fun h =>
  let h0 := pos h (eq4647 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq4596 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16482 (r : Model) : Yes (asgn r) (seeds 16482) :=
  moveClause r 16482 (sparseMask 0xb4e2269) (by decide +kernel) fun h =>
  let h0 := neg h (eq4648 r) rfl
  let h1 := pos h (eq1448 r) rfl
  h1 h0.1

theorem seed16483 (r : Model) : Yes (asgn r) (seeds 16483) :=
  moveClause r 16483 (sparseMask 0x22042269) (by decide +kernel) fun h =>
  let h0 := neg h (eq4648 r) rfl
  let h1 := pos h (eq4597 r) rfl
  h1 h0.2

theorem seed16484 (r : Model) : Yes (asgn r) (seeds 16484) :=
  moveClause r 16484 (sparseMask 0xb4d2203226a) (by decide +kernel) fun h =>
  let h0 := pos h (eq4648 r) rfl
  let h1 := neg h (eq1448 r) rfl
  let h2 := neg h (eq4597 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16485 (r : Model) : Yes (asgn r) (seeds 16485) :=
  moveClause r 16485 (sparseMask 0x60a226b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4649 r) rfl
  let h1 := pos h (eq774 r) rfl
  h1 h0.1

theorem seed16486 (r : Model) : Yes (asgn r) (seeds 16486) :=
  moveClause r 16486 (sparseMask 0x2208226b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4649 r) rfl
  let h1 := pos h (eq4599 r) rfl
  h1 h0.2

theorem seed16487 (r : Model) : Yes (asgn r) (seeds 16487) :=
  moveClause r 16487 (sparseMask 0x6092207226c) (by decide +kernel) fun h =>
  let h0 := pos h (eq4649 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq4599 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16488 (r : Model) : Yes (asgn r) (seeds 16488) :=
  moveClause r 16488 (sparseMask 0x610226d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4650 r) rfl
  let h1 := pos h (eq777 r) rfl
  h1 h0.1

theorem seed16489 (r : Model) : Yes (asgn r) (seeds 16489) :=
  moveClause r 16489 (sparseMask 0x220a226d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4650 r) rfl
  let h1 := pos h (eq4600 r) rfl
  h1 h0.2

theorem seed16490 (r : Model) : Yes (asgn r) (seeds 16490) :=
  moveClause r 16490 (sparseMask 0x60f2209226e) (by decide +kernel) fun h =>
  let h0 := pos h (eq4650 r) rfl
  let h1 := neg h (eq777 r) rfl
  let h2 := neg h (eq4600 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16491 (r : Model) : Yes (asgn r) (seeds 16491) :=
  moveClause r 16491 (sparseMask 0x616226f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4651 r) rfl
  let h1 := pos h (eq780 r) rfl
  h1 h0.1

theorem seed16492 (r : Model) : Yes (asgn r) (seeds 16492) :=
  moveClause r 16492 (sparseMask 0x220c226f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4651 r) rfl
  let h1 := pos h (eq4601 r) rfl
  h1 h0.2

theorem seed16493 (r : Model) : Yes (asgn r) (seeds 16493) :=
  moveClause r 16493 (sparseMask 0x615220b2270) (by decide +kernel) fun h =>
  let h0 := pos h (eq4651 r) rfl
  let h1 := neg h (eq780 r) rfl
  let h2 := neg h (eq4601 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16494 (r : Model) : Yes (asgn r) (seeds 16494) :=
  moveClause r 16494 (sparseMask 0x61c2271) (by decide +kernel) fun h =>
  let h0 := neg h (eq4652 r) rfl
  let h1 := pos h (eq783 r) rfl
  h1 h0.1

theorem seed16495 (r : Model) : Yes (asgn r) (seeds 16495) :=
  moveClause r 16495 (sparseMask 0x220e2271) (by decide +kernel) fun h =>
  let h0 := neg h (eq4652 r) rfl
  let h1 := pos h (eq4602 r) rfl
  h1 h0.2

theorem seed16496 (r : Model) : Yes (asgn r) (seeds 16496) :=
  moveClause r 16496 (sparseMask 0x61b220d2272) (by decide +kernel) fun h =>
  let h0 := pos h (eq4652 r) rfl
  let h1 := neg h (eq783 r) rfl
  let h2 := neg h (eq4602 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16497 (r : Model) : Yes (asgn r) (seeds 16497) :=
  moveClause r 16497 (sparseMask 0x6222273) (by decide +kernel) fun h =>
  let h0 := neg h (eq4653 r) rfl
  let h1 := pos h (eq786 r) rfl
  h1 h0.1

theorem seed16498 (r : Model) : Yes (asgn r) (seeds 16498) :=
  moveClause r 16498 (sparseMask 0x22102273) (by decide +kernel) fun h =>
  let h0 := neg h (eq4653 r) rfl
  let h1 := pos h (eq4603 r) rfl
  h1 h0.2

theorem seed16499 (r : Model) : Yes (asgn r) (seeds 16499) :=
  moveClause r 16499 (sparseMask 0x621220f2274) (by decide +kernel) fun h =>
  let h0 := pos h (eq4653 r) rfl
  let h1 := neg h (eq786 r) rfl
  let h2 := neg h (eq4603 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16500 (r : Model) : Yes (asgn r) (seeds 16500) :=
  moveClause r 16500 (sparseMask 0x22062262226422662268226a226c226e227022722274) (by decide +kernel) fun h =>
  let h0 := pos h (eq4598 r) rfl
  let h1 := pos h (eq4644 r) rfl
  let h2 := pos h (eq4645 r) rfl
  let h3 := pos h (eq4646 r) rfl
  let h4 := pos h (eq4647 r) rfl
  let h5 := pos h (eq4648 r) rfl
  let h6 := pos h (eq4649 r) rfl
  let h7 := pos h (eq4650 r) rfl
  let h8 := pos h (eq4651 r) rfl
  let h9 := pos h (eq4652 r) rfl
  let h10 := pos h (eq4653 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 0 (by decide)).2.2.2.2 5 (by decide) h0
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

theorem seed16501 (r : Model) : Yes (asgn r) (seeds 16501) :=
  moveClause r 16501 (sparseMask 0x921fd2205) (by decide +kernel) fun h =>
  let h0 := neg h (eq4598 r) rfl
  let h1 := neg h (eq4594 r) rfl
  let h2 := neg h (eq6 r) rfl
  (r.wit 0 (by decide)).1 5 1 h0 h1 (swap r 1 5 h2)

theorem seed16502 (r : Model) : Yes (asgn r) (seeds 16502) :=
  moveClause r 16502 (sparseMask 0x7121ff2205) (by decide +kernel) fun h =>
  let h0 := neg h (eq4598 r) rfl
  let h1 := neg h (eq4595 r) rfl
  let h2 := neg h (eq58 r) rfl
  (r.wit 0 (by decide)).1 5 2 h0 h1 (swap r 2 5 h2)

theorem seed16503 (r : Model) : Yes (asgn r) (seeds 16503) :=
  moveClause r 16503 (sparseMask 0xab22012205) (by decide +kernel) fun h =>
  let h0 := neg h (eq4598 r) rfl
  let h1 := neg h (eq4596 r) rfl
  let h2 := neg h (eq87 r) rfl
  (r.wit 0 (by decide)).1 5 3 h0 h1 (swap r 3 5 h2)

theorem seed16504 (r : Model) : Yes (asgn r) (seeds 16504) :=
  moveClause r 16504 (sparseMask 0xe522032205) (by decide +kernel) fun h =>
  let h0 := neg h (eq4598 r) rfl
  let h1 := neg h (eq4597 r) rfl
  let h2 := neg h (eq116 r) rfl
  (r.wit 0 (by decide)).1 5 4 h0 h1 (swap r 4 5 h2)

theorem seed16505 (r : Model) : Yes (asgn r) (seeds 16505) :=
  moveClause r 16505 (sparseMask 0x3d2207) (by decide +kernel) fun h =>
  let h0 := neg h (eq4599 r) rfl
  let h1 := neg h (eq32 r) rfl
  (r.wit 0 (by decide)).2.2.2.1 6 h0 ⟨(swap r 0 6 h1.2),h1.1⟩

theorem seed16506 (r : Model) : Yes (asgn r) (seeds 16506) :=
  moveClause r 16506 (sparseMask 0xd2208) (by decide +kernel) fun h =>
  let h0 := neg h (eq8 r) rfl
  let h1 := pos h (eq4599 r) rfl
  h1 ((r.wit 0 (by decide)).2.2.1 6 h0)

theorem seed16507 (r : Model) : Yes (asgn r) (seeds 16507) :=
  moveClause r 16507 (sparseMask 0x21fc2275) (by decide +kernel) fun h =>
  let h0 := neg h (eq4654 r) rfl
  let h1 := pos h (eq4593 r) rfl
  h1 h0.2

theorem seed16508 (r : Model) : Yes (asgn r) (seeds 16508) :=
  moveClause r 16508 (sparseMask 0xa2c2277) (by decide +kernel) fun h =>
  let h0 := neg h (eq4655 r) rfl
  let h1 := pos h (eq1303 r) rfl
  h1 h0.1

theorem seed16509 (r : Model) : Yes (asgn r) (seeds 16509) :=
  moveClause r 16509 (sparseMask 0x21fe2277) (by decide +kernel) fun h =>
  let h0 := neg h (eq4655 r) rfl
  let h1 := pos h (eq4594 r) rfl
  h1 h0.2

theorem seed16510 (r : Model) : Yes (asgn r) (seeds 16510) :=
  moveClause r 16510 (sparseMask 0xa2b21fd2278) (by decide +kernel) fun h =>
  let h0 := pos h (eq4655 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq4594 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16511 (r : Model) : Yes (asgn r) (seeds 16511) :=
  moveClause r 16511 (sparseMask 0xa982279) (by decide +kernel) fun h =>
  let h0 := neg h (eq4656 r) rfl
  let h1 := pos h (eq1357 r) rfl
  h1 h0.1

theorem seed16512 (r : Model) : Yes (asgn r) (seeds 16512) :=
  moveClause r 16512 (sparseMask 0x22002279) (by decide +kernel) fun h =>
  let h0 := neg h (eq4656 r) rfl
  let h1 := pos h (eq4595 r) rfl
  h1 h0.2

theorem seed16513 (r : Model) : Yes (asgn r) (seeds 16513) :=
  moveClause r 16513 (sparseMask 0xa9721ff227a) (by decide +kernel) fun h =>
  let h0 := pos h (eq4656 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq4595 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16514 (r : Model) : Yes (asgn r) (seeds 16514) :=
  moveClause r 16514 (sparseMask 0xafa227b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4657 r) rfl
  let h1 := pos h (eq1406 r) rfl
  h1 h0.1

theorem seed16515 (r : Model) : Yes (asgn r) (seeds 16515) :=
  moveClause r 16515 (sparseMask 0x2202227b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4657 r) rfl
  let h1 := pos h (eq4596 r) rfl
  h1 h0.2

theorem seed16516 (r : Model) : Yes (asgn r) (seeds 16516) :=
  moveClause r 16516 (sparseMask 0xaf92201227c) (by decide +kernel) fun h =>
  let h0 := pos h (eq4657 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq4596 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16517 (r : Model) : Yes (asgn r) (seeds 16517) :=
  moveClause r 16517 (sparseMask 0xb5a227d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4658 r) rfl
  let h1 := pos h (eq1454 r) rfl
  h1 h0.1

theorem seed16518 (r : Model) : Yes (asgn r) (seeds 16518) :=
  moveClause r 16518 (sparseMask 0x2204227d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4658 r) rfl
  let h1 := pos h (eq4597 r) rfl
  h1 h0.2

theorem seed16519 (r : Model) : Yes (asgn r) (seeds 16519) :=
  moveClause r 16519 (sparseMask 0xb592203227e) (by decide +kernel) fun h =>
  let h0 := pos h (eq4658 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq4597 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16520 (r : Model) : Yes (asgn r) (seeds 16520) :=
  moveClause r 16520 (sparseMask 0x6e8227f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4659 r) rfl
  let h1 := pos h (eq885 r) rfl
  h1 h0.1

theorem seed16521 (r : Model) : Yes (asgn r) (seeds 16521) :=
  moveClause r 16521 (sparseMask 0x2206227f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4659 r) rfl
  let h1 := pos h (eq4598 r) rfl
  h1 h0.2

theorem seed16522 (r : Model) : Yes (asgn r) (seeds 16522) :=
  moveClause r 16522 (sparseMask 0x6e722052280) (by decide +kernel) fun h =>
  let h0 := pos h (eq4659 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq4598 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16523 (r : Model) : Yes (asgn r) (seeds 16523) :=
  moveClause r 16523 (sparseMask 0x6ee2281) (by decide +kernel) fun h =>
  let h0 := neg h (eq4660 r) rfl
  let h1 := pos h (eq888 r) rfl
  h1 h0.1

theorem seed16524 (r : Model) : Yes (asgn r) (seeds 16524) :=
  moveClause r 16524 (sparseMask 0x220a2281) (by decide +kernel) fun h =>
  let h0 := neg h (eq4660 r) rfl
  let h1 := pos h (eq4600 r) rfl
  h1 h0.2

theorem seed16525 (r : Model) : Yes (asgn r) (seeds 16525) :=
  moveClause r 16525 (sparseMask 0x6ed22092282) (by decide +kernel) fun h =>
  let h0 := pos h (eq4660 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq4600 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16526 (r : Model) : Yes (asgn r) (seeds 16526) :=
  moveClause r 16526 (sparseMask 0x6f42283) (by decide +kernel) fun h =>
  let h0 := neg h (eq4661 r) rfl
  let h1 := pos h (eq891 r) rfl
  h1 h0.1

theorem seed16527 (r : Model) : Yes (asgn r) (seeds 16527) :=
  moveClause r 16527 (sparseMask 0x220c2283) (by decide +kernel) fun h =>
  let h0 := neg h (eq4661 r) rfl
  let h1 := pos h (eq4601 r) rfl
  h1 h0.2

theorem seed16528 (r : Model) : Yes (asgn r) (seeds 16528) :=
  moveClause r 16528 (sparseMask 0x6f3220b2284) (by decide +kernel) fun h =>
  let h0 := pos h (eq4661 r) rfl
  let h1 := neg h (eq891 r) rfl
  let h2 := neg h (eq4601 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16529 (r : Model) : Yes (asgn r) (seeds 16529) :=
  moveClause r 16529 (sparseMask 0x6fa2285) (by decide +kernel) fun h =>
  let h0 := neg h (eq4662 r) rfl
  let h1 := pos h (eq894 r) rfl
  h1 h0.1

theorem seed16530 (r : Model) : Yes (asgn r) (seeds 16530) :=
  moveClause r 16530 (sparseMask 0x220e2285) (by decide +kernel) fun h =>
  let h0 := neg h (eq4662 r) rfl
  let h1 := pos h (eq4602 r) rfl
  h1 h0.2

theorem seed16531 (r : Model) : Yes (asgn r) (seeds 16531) :=
  moveClause r 16531 (sparseMask 0x6f9220d2286) (by decide +kernel) fun h =>
  let h0 := pos h (eq4662 r) rfl
  let h1 := neg h (eq894 r) rfl
  let h2 := neg h (eq4602 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16532 (r : Model) : Yes (asgn r) (seeds 16532) :=
  moveClause r 16532 (sparseMask 0x7002287) (by decide +kernel) fun h =>
  let h0 := neg h (eq4663 r) rfl
  let h1 := pos h (eq897 r) rfl
  h1 h0.1

theorem seed16533 (r : Model) : Yes (asgn r) (seeds 16533) :=
  moveClause r 16533 (sparseMask 0x22102287) (by decide +kernel) fun h =>
  let h0 := neg h (eq4663 r) rfl
  let h1 := pos h (eq4603 r) rfl
  h1 h0.2

theorem seed16534 (r : Model) : Yes (asgn r) (seeds 16534) :=
  moveClause r 16534 (sparseMask 0x6ff220f2288) (by decide +kernel) fun h =>
  let h0 := pos h (eq4663 r) rfl
  let h1 := neg h (eq897 r) rfl
  let h2 := neg h (eq4603 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16535 (r : Model) : Yes (asgn r) (seeds 16535) :=
  moveClause r 16535 (sparseMask 0x220822762278227a227c227e22802282228422862288) (by decide +kernel) fun h =>
  let h0 := pos h (eq4599 r) rfl
  let h1 := pos h (eq4654 r) rfl
  let h2 := pos h (eq4655 r) rfl
  let h3 := pos h (eq4656 r) rfl
  let h4 := pos h (eq4657 r) rfl
  let h5 := pos h (eq4658 r) rfl
  let h6 := pos h (eq4659 r) rfl
  let h7 := pos h (eq4660 r) rfl
  let h8 := pos h (eq4661 r) rfl
  let h9 := pos h (eq4662 r) rfl
  let h10 := pos h (eq4663 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 0 (by decide)).2.2.2.2 6 (by decide) h0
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

theorem seed16536 (r : Model) : Yes (asgn r) (seeds 16536) :=
  moveClause r 16536 (sparseMask 0xf21fd2207) (by decide +kernel) fun h =>
  let h0 := neg h (eq4599 r) rfl
  let h1 := neg h (eq4594 r) rfl
  let h2 := neg h (eq9 r) rfl
  (r.wit 0 (by decide)).1 6 1 h0 h1 (swap r 1 6 h2)

theorem seed16537 (r : Model) : Yes (asgn r) (seeds 16537) :=
  moveClause r 16537 (sparseMask 0x7521ff2207) (by decide +kernel) fun h =>
  let h0 := neg h (eq4599 r) rfl
  let h1 := neg h (eq4595 r) rfl
  let h2 := neg h (eq60 r) rfl
  (r.wit 0 (by decide)).1 6 2 h0 h1 (swap r 2 6 h2)

theorem seed16538 (r : Model) : Yes (asgn r) (seeds 16538) :=
  moveClause r 16538 (sparseMask 0xaf22012207) (by decide +kernel) fun h =>
  let h0 := neg h (eq4599 r) rfl
  let h1 := neg h (eq4596 r) rfl
  let h2 := neg h (eq89 r) rfl
  (r.wit 0 (by decide)).1 6 3 h0 h1 (swap r 3 6 h2)

theorem seed16539 (r : Model) : Yes (asgn r) (seeds 16539) :=
  moveClause r 16539 (sparseMask 0xe922032207) (by decide +kernel) fun h =>
  let h0 := neg h (eq4599 r) rfl
  let h1 := neg h (eq4597 r) rfl
  let h2 := neg h (eq118 r) rfl
  (r.wit 0 (by decide)).1 6 4 h0 h1 (swap r 4 6 h2)

theorem seed16540 (r : Model) : Yes (asgn r) (seeds 16540) :=
  moveClause r 16540 (sparseMask 0x11b22052207) (by decide +kernel) fun h =>
  let h0 := neg h (eq4599 r) rfl
  let h1 := neg h (eq4598 r) rfl
  let h2 := neg h (eq143 r) rfl
  (r.wit 0 (by decide)).1 6 5 h0 h1 (swap r 5 6 h2)

theorem seed16541 (r : Model) : Yes (asgn r) (seeds 16541) :=
  moveClause r 16541 (sparseMask 0x472209) (by decide +kernel) fun h =>
  let h0 := neg h (eq4600 r) rfl
  let h1 := neg h (eq37 r) rfl
  (r.wit 0 (by decide)).2.2.2.1 7 h0 ⟨(swap r 0 7 h1.2),h1.1⟩

theorem seed16542 (r : Model) : Yes (asgn r) (seeds 16542) :=
  moveClause r 16542 (sparseMask 0x13220a) (by decide +kernel) fun h =>
  let h0 := neg h (eq11 r) rfl
  let h1 := pos h (eq4600 r) rfl
  h1 ((r.wit 0 (by decide)).2.2.1 7 h0)

theorem seed16543 (r : Model) : Yes (asgn r) (seeds 16543) :=
  moveClause r 16543 (sparseMask 0x21fc2289) (by decide +kernel) fun h =>
  let h0 := neg h (eq4664 r) rfl
  let h1 := pos h (eq4593 r) rfl
  h1 h0.2

theorem seed16544 (r : Model) : Yes (asgn r) (seeds 16544) :=
  moveClause r 16544 (sparseMask 0xa38228b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4665 r) rfl
  let h1 := pos h (eq1309 r) rfl
  h1 h0.1

theorem seed16545 (r : Model) : Yes (asgn r) (seeds 16545) :=
  moveClause r 16545 (sparseMask 0x21fe228b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4665 r) rfl
  let h1 := pos h (eq4594 r) rfl
  h1 h0.2

theorem seed16546 (r : Model) : Yes (asgn r) (seeds 16546) :=
  moveClause r 16546 (sparseMask 0xa3721fd228c) (by decide +kernel) fun h =>
  let h0 := pos h (eq4665 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq4594 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16547 (r : Model) : Yes (asgn r) (seeds 16547) :=
  moveClause r 16547 (sparseMask 0xaa2228d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4666 r) rfl
  let h1 := pos h (eq1362 r) rfl
  h1 h0.1

theorem seed16548 (r : Model) : Yes (asgn r) (seeds 16548) :=
  moveClause r 16548 (sparseMask 0x2200228d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4666 r) rfl
  let h1 := pos h (eq4595 r) rfl
  h1 h0.2

theorem seed16549 (r : Model) : Yes (asgn r) (seeds 16549) :=
  moveClause r 16549 (sparseMask 0xaa121ff228e) (by decide +kernel) fun h =>
  let h0 := pos h (eq4666 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq4595 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16550 (r : Model) : Yes (asgn r) (seeds 16550) :=
  moveClause r 16550 (sparseMask 0xb04228f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4667 r) rfl
  let h1 := pos h (eq1411 r) rfl
  h1 h0.1

theorem seed16551 (r : Model) : Yes (asgn r) (seeds 16551) :=
  moveClause r 16551 (sparseMask 0x2202228f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4667 r) rfl
  let h1 := pos h (eq4596 r) rfl
  h1 h0.2

theorem seed16552 (r : Model) : Yes (asgn r) (seeds 16552) :=
  moveClause r 16552 (sparseMask 0xb0322012290) (by decide +kernel) fun h =>
  let h0 := pos h (eq4667 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq4596 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16553 (r : Model) : Yes (asgn r) (seeds 16553) :=
  moveClause r 16553 (sparseMask 0xb642291) (by decide +kernel) fun h =>
  let h0 := neg h (eq4668 r) rfl
  let h1 := pos h (eq1459 r) rfl
  h1 h0.1

theorem seed16554 (r : Model) : Yes (asgn r) (seeds 16554) :=
  moveClause r 16554 (sparseMask 0x22042291) (by decide +kernel) fun h =>
  let h0 := neg h (eq4668 r) rfl
  let h1 := pos h (eq4597 r) rfl
  h1 h0.2

theorem seed16555 (r : Model) : Yes (asgn r) (seeds 16555) :=
  moveClause r 16555 (sparseMask 0xb6322032292) (by decide +kernel) fun h =>
  let h0 := pos h (eq4668 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq4597 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16556 (r : Model) : Yes (asgn r) (seeds 16556) :=
  moveClause r 16556 (sparseMask 0x7b22293) (by decide +kernel) fun h =>
  let h0 := neg h (eq4669 r) rfl
  let h1 := pos h (eq986 r) rfl
  h1 h0.1

theorem seed16557 (r : Model) : Yes (asgn r) (seeds 16557) :=
  moveClause r 16557 (sparseMask 0x22062293) (by decide +kernel) fun h =>
  let h0 := neg h (eq4669 r) rfl
  let h1 := pos h (eq4598 r) rfl
  h1 h0.2

theorem seed16558 (r : Model) : Yes (asgn r) (seeds 16558) :=
  moveClause r 16558 (sparseMask 0x7b122052294) (by decide +kernel) fun h =>
  let h0 := pos h (eq4669 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq4598 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16559 (r : Model) : Yes (asgn r) (seeds 16559) :=
  moveClause r 16559 (sparseMask 0x7b62295) (by decide +kernel) fun h =>
  let h0 := neg h (eq4670 r) rfl
  let h1 := pos h (eq988 r) rfl
  h1 h0.1

end ElevenFiveSAT
