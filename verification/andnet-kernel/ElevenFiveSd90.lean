import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed16341 (r : Model) : Yes (asgn r) (seeds 16341) :=
  moveClause r 16341 (sparseMask 0x6007000aa00e4011a01480170019201ae01c2) (by decide +kernel) fun h =>
  let h0 := pos h (eq4 r) rfl
  let h1 := pos h (eq57 r) rfl
  let h2 := pos h (eq86 r) rfl
  let h3 := pos h (eq115 r) rfl
  let h4 := pos h (eq142 r) rfl
  let h5 := pos h (eq165 r) rfl
  let h6 := pos h (eq185 r) rfl
  let h7 := pos h (eq202 r) rfl
  let h8 := pos h (eq216 r) rfl
  let h9 := pos h (eq226 r) rfl
  by
    obtain ⟨x,h⟩ := r.q.incoming 0
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact r.q.gir 0 (r.q.sub 0 0 h)
    · exact h0 h
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · exact h4 h
    · exact h5 h
    · exact h6 h
    · exact h7 h
    · exact h8 h
    · exact h9 h

theorem seed16342 (r : Model) : Yes (asgn r) (seeds 16342) :=
  moveClause r 16342 (sparseMask 0x20032003c00460050005a0064006c00a600e0) (by decide +kernel) fun h =>
  let h0 := pos h (eq2 r) rfl
  let h1 := pos h (eq55 r) rfl
  let h2 := pos h (eq84 r) rfl
  let h3 := pos h (eq113 r) rfl
  let h4 := pos h (eq26 r) rfl
  let h5 := pos h (eq31 r) rfl
  let h6 := pos h (eq36 r) rfl
  let h7 := pos h (eq41 r) rfl
  let h8 := pos h (eq46 r) rfl
  let h9 := pos h (eq51 r) rfl
  by
    obtain ⟨x,h⟩ := r.q.sinkOut 0 (by decide)
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact r.q.gir 0 (r.q.sub 0 0 h)
    · exact h0 h
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · exact h4 h
    · exact h5 h
    · exact h6 h
    · exact h7 h
    · exact h8 h
    · exact h9 h

theorem seed16343 (r : Model) : Yes (asgn r) (seeds 16343) :=
  moveClause r 16343 (sparseMask 0x21fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4593 r) rfl
  (r.wit 0 (by decide)).2.1 h0

theorem seed16344 (r : Model) : Yes (asgn r) (seeds 16344) :=
  moveClause r 16344 (sparseMask 0xa4f21fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4594 r) rfl
  let h1 := neg h (eq1321 r) rfl
  (r.wit 0 (by decide)).2.2.2.1 1 h0 ⟨(swap r 0 1 h1.2),h1.1⟩

theorem seed16345 (r : Model) : Yes (asgn r) (seeds 16345) :=
  moveClause r 16345 (sparseMask 0x21fc2211) (by decide +kernel) fun h =>
  let h0 := neg h (eq4604 r) rfl
  let h1 := pos h (eq4593 r) rfl
  h1 h0.2

theorem seed16346 (r : Model) : Yes (asgn r) (seeds 16346) :=
  moveClause r 16346 (sparseMask 0xa602213) (by decide +kernel) fun h =>
  let h0 := neg h (eq4605 r) rfl
  let h1 := pos h (eq1329 r) rfl
  h1 h0.1

theorem seed16347 (r : Model) : Yes (asgn r) (seeds 16347) :=
  moveClause r 16347 (sparseMask 0x22002213) (by decide +kernel) fun h =>
  let h0 := neg h (eq4605 r) rfl
  let h1 := pos h (eq4595 r) rfl
  h1 h0.2

theorem seed16348 (r : Model) : Yes (asgn r) (seeds 16348) :=
  moveClause r 16348 (sparseMask 0xa5f21ff2214) (by decide +kernel) fun h =>
  let h0 := pos h (eq4605 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq4595 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16349 (r : Model) : Yes (asgn r) (seeds 16349) :=
  moveClause r 16349 (sparseMask 0xac42215) (by decide +kernel) fun h =>
  let h0 := neg h (eq4606 r) rfl
  let h1 := pos h (eq1379 r) rfl
  h1 h0.1

theorem seed16350 (r : Model) : Yes (asgn r) (seeds 16350) :=
  moveClause r 16350 (sparseMask 0x22022215) (by decide +kernel) fun h =>
  let h0 := neg h (eq4606 r) rfl
  let h1 := pos h (eq4596 r) rfl
  h1 h0.2

theorem seed16351 (r : Model) : Yes (asgn r) (seeds 16351) :=
  moveClause r 16351 (sparseMask 0xac322012216) (by decide +kernel) fun h =>
  let h0 := pos h (eq4606 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq4596 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16352 (r : Model) : Yes (asgn r) (seeds 16352) :=
  moveClause r 16352 (sparseMask 0xb262217) (by decide +kernel) fun h =>
  let h0 := neg h (eq4607 r) rfl
  let h1 := pos h (eq1428 r) rfl
  h1 h0.1

theorem seed16353 (r : Model) : Yes (asgn r) (seeds 16353) :=
  moveClause r 16353 (sparseMask 0x22042217) (by decide +kernel) fun h =>
  let h0 := neg h (eq4607 r) rfl
  let h1 := pos h (eq4597 r) rfl
  h1 h0.2

theorem seed16354 (r : Model) : Yes (asgn r) (seeds 16354) :=
  moveClause r 16354 (sparseMask 0xb2522032218) (by decide +kernel) fun h =>
  let h0 := pos h (eq4607 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq4597 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16355 (r : Model) : Yes (asgn r) (seeds 16355) :=
  moveClause r 16355 (sparseMask 0x1e02219) (by decide +kernel) fun h =>
  let h0 := neg h (eq4608 r) rfl
  let h1 := pos h (eq241 r) rfl
  h1 h0.1

theorem seed16356 (r : Model) : Yes (asgn r) (seeds 16356) :=
  moveClause r 16356 (sparseMask 0x22062219) (by decide +kernel) fun h =>
  let h0 := neg h (eq4608 r) rfl
  let h1 := pos h (eq4598 r) rfl
  h1 h0.2

theorem seed16357 (r : Model) : Yes (asgn r) (seeds 16357) :=
  moveClause r 16357 (sparseMask 0x1df2205221a) (by decide +kernel) fun h =>
  let h0 := pos h (eq4608 r) rfl
  let h1 := neg h (eq241 r) rfl
  let h2 := neg h (eq4598 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16358 (r : Model) : Yes (asgn r) (seeds 16358) :=
  moveClause r 16358 (sparseMask 0x1e6221b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4609 r) rfl
  let h1 := pos h (eq244 r) rfl
  h1 h0.1

theorem seed16359 (r : Model) : Yes (asgn r) (seeds 16359) :=
  moveClause r 16359 (sparseMask 0x2208221b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4609 r) rfl
  let h1 := pos h (eq4599 r) rfl
  h1 h0.2

theorem seed16360 (r : Model) : Yes (asgn r) (seeds 16360) :=
  moveClause r 16360 (sparseMask 0x1e52207221c) (by decide +kernel) fun h =>
  let h0 := pos h (eq4609 r) rfl
  let h1 := neg h (eq244 r) rfl
  let h2 := neg h (eq4599 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16361 (r : Model) : Yes (asgn r) (seeds 16361) :=
  moveClause r 16361 (sparseMask 0x1ec221d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4610 r) rfl
  let h1 := pos h (eq247 r) rfl
  h1 h0.1

theorem seed16362 (r : Model) : Yes (asgn r) (seeds 16362) :=
  moveClause r 16362 (sparseMask 0x220a221d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4610 r) rfl
  let h1 := pos h (eq4600 r) rfl
  h1 h0.2

theorem seed16363 (r : Model) : Yes (asgn r) (seeds 16363) :=
  moveClause r 16363 (sparseMask 0x1eb2209221e) (by decide +kernel) fun h =>
  let h0 := pos h (eq4610 r) rfl
  let h1 := neg h (eq247 r) rfl
  let h2 := neg h (eq4600 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16364 (r : Model) : Yes (asgn r) (seeds 16364) :=
  moveClause r 16364 (sparseMask 0x1f2221f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4611 r) rfl
  let h1 := pos h (eq250 r) rfl
  h1 h0.1

theorem seed16365 (r : Model) : Yes (asgn r) (seeds 16365) :=
  moveClause r 16365 (sparseMask 0x220c221f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4611 r) rfl
  let h1 := pos h (eq4601 r) rfl
  h1 h0.2

theorem seed16366 (r : Model) : Yes (asgn r) (seeds 16366) :=
  moveClause r 16366 (sparseMask 0x1f1220b2220) (by decide +kernel) fun h =>
  let h0 := pos h (eq4611 r) rfl
  let h1 := neg h (eq250 r) rfl
  let h2 := neg h (eq4601 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16367 (r : Model) : Yes (asgn r) (seeds 16367) :=
  moveClause r 16367 (sparseMask 0x1f82221) (by decide +kernel) fun h =>
  let h0 := neg h (eq4612 r) rfl
  let h1 := pos h (eq253 r) rfl
  h1 h0.1

theorem seed16368 (r : Model) : Yes (asgn r) (seeds 16368) :=
  moveClause r 16368 (sparseMask 0x220e2221) (by decide +kernel) fun h =>
  let h0 := neg h (eq4612 r) rfl
  let h1 := pos h (eq4602 r) rfl
  h1 h0.2

theorem seed16369 (r : Model) : Yes (asgn r) (seeds 16369) :=
  moveClause r 16369 (sparseMask 0x1f7220d2222) (by decide +kernel) fun h =>
  let h0 := pos h (eq4612 r) rfl
  let h1 := neg h (eq253 r) rfl
  let h2 := neg h (eq4602 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16370 (r : Model) : Yes (asgn r) (seeds 16370) :=
  moveClause r 16370 (sparseMask 0x1fe2223) (by decide +kernel) fun h =>
  let h0 := neg h (eq4613 r) rfl
  let h1 := pos h (eq256 r) rfl
  h1 h0.1

theorem seed16371 (r : Model) : Yes (asgn r) (seeds 16371) :=
  moveClause r 16371 (sparseMask 0x22102223) (by decide +kernel) fun h =>
  let h0 := neg h (eq4613 r) rfl
  let h1 := pos h (eq4603 r) rfl
  h1 h0.2

theorem seed16372 (r : Model) : Yes (asgn r) (seeds 16372) :=
  moveClause r 16372 (sparseMask 0x1fd220f2224) (by decide +kernel) fun h =>
  let h0 := pos h (eq4613 r) rfl
  let h1 := neg h (eq256 r) rfl
  let h2 := neg h (eq4603 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16373 (r : Model) : Yes (asgn r) (seeds 16373) :=
  moveClause r 16373 (sparseMask 0x21fe2212221422162218221a221c221e222022222224) (by decide +kernel) fun h =>
  let h0 := pos h (eq4594 r) rfl
  let h1 := pos h (eq4604 r) rfl
  let h2 := pos h (eq4605 r) rfl
  let h3 := pos h (eq4606 r) rfl
  let h4 := pos h (eq4607 r) rfl
  let h5 := pos h (eq4608 r) rfl
  let h6 := pos h (eq4609 r) rfl
  let h7 := pos h (eq4610 r) rfl
  let h8 := pos h (eq4611 r) rfl
  let h9 := pos h (eq4612 r) rfl
  let h10 := pos h (eq4613 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 0 (by decide)).2.2.2.2 1 (by decide) h0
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

theorem seed16374 (r : Model) : Yes (asgn r) (seeds 16374) :=
  moveClause r 16374 (sparseMask 0x9d121ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq4595 r) rfl
  let h1 := neg h (eq1258 r) rfl
  (r.wit 0 (by decide)).2.2.2.1 2 h0 ⟨(swap r 0 2 h1.2),h1.1⟩

theorem seed16375 (r : Model) : Yes (asgn r) (seeds 16375) :=
  moveClause r 16375 (sparseMask 0x21fc2225) (by decide +kernel) fun h =>
  let h0 := neg h (eq4614 r) rfl
  let h1 := pos h (eq4593 r) rfl
  h1 h0.2

theorem seed16376 (r : Model) : Yes (asgn r) (seeds 16376) :=
  moveClause r 16376 (sparseMask 0x9e42227) (by decide +kernel) fun h =>
  let h0 := neg h (eq4615 r) rfl
  let h1 := pos h (eq1267 r) rfl
  h1 h0.1

theorem seed16377 (r : Model) : Yes (asgn r) (seeds 16377) :=
  moveClause r 16377 (sparseMask 0x21fe2227) (by decide +kernel) fun h =>
  let h0 := neg h (eq4615 r) rfl
  let h1 := pos h (eq4594 r) rfl
  h1 h0.2

theorem seed16378 (r : Model) : Yes (asgn r) (seeds 16378) :=
  moveClause r 16378 (sparseMask 0x9e321fd2228) (by decide +kernel) fun h =>
  let h0 := pos h (eq4615 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq4594 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16379 (r : Model) : Yes (asgn r) (seeds 16379) :=
  moveClause r 16379 (sparseMask 0xad22229) (by decide +kernel) fun h =>
  let h0 := neg h (eq4616 r) rfl
  let h1 := pos h (eq1386 r) rfl
  h1 h0.1

end ElevenFiveSAT
