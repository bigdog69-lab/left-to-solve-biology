import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed2340 (r : Model) : Yes (asgn r) (seeds 2340) :=
  moveClause r 2340 (sparseMask 0x1360659) (by decide +kernel) fun h =>
  let h0 := neg h (eq814 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2

theorem seed2341 (r : Model) : Yes (asgn r) (seeds 2341) :=
  moveClause r 2341 (sparseMask 0xb30135065a) (by decide +kernel) fun h =>
  let h0 := pos h (eq814 r) rfl
  let h1 := neg h (eq91 r) rfl
  let h2 := neg h (eq156 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2342 (r : Model) : Yes (asgn r) (seeds 2342) :=
  moveClause r 2342 (sparseMask 0xb8065b) (by decide +kernel) fun h =>
  let h0 := neg h (eq815 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.1

theorem seed2343 (r : Model) : Yes (asgn r) (seeds 2343) :=
  moveClause r 2343 (sparseMask 0x13a065b) (by decide +kernel) fun h =>
  let h0 := neg h (eq815 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2

theorem seed2344 (r : Model) : Yes (asgn r) (seeds 2344) :=
  moveClause r 2344 (sparseMask 0xb70139065c) (by decide +kernel) fun h =>
  let h0 := pos h (eq815 r) rfl
  let h1 := neg h (eq93 r) rfl
  let h2 := neg h (eq158 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2345 (r : Model) : Yes (asgn r) (seeds 2345) :=
  moveClause r 2345 (sparseMask 0xbc065d) (by decide +kernel) fun h =>
  let h0 := neg h (eq816 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.1

theorem seed2346 (r : Model) : Yes (asgn r) (seeds 2346) :=
  moveClause r 2346 (sparseMask 0x13e065d) (by decide +kernel) fun h =>
  let h0 := neg h (eq816 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2

theorem seed2347 (r : Model) : Yes (asgn r) (seeds 2347) :=
  moveClause r 2347 (sparseMask 0xbb013d065e) (by decide +kernel) fun h =>
  let h0 := pos h (eq816 r) rfl
  let h1 := neg h (eq95 r) rfl
  let h2 := neg h (eq160 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2348 (r : Model) : Yes (asgn r) (seeds 2348) :=
  moveClause r 2348 (sparseMask 0xc0065f) (by decide +kernel) fun h =>
  let h0 := neg h (eq817 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.1

theorem seed2349 (r : Model) : Yes (asgn r) (seeds 2349) :=
  moveClause r 2349 (sparseMask 0x142065f) (by decide +kernel) fun h =>
  let h0 := neg h (eq817 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2

theorem seed2350 (r : Model) : Yes (asgn r) (seeds 2350) :=
  moveClause r 2350 (sparseMask 0xbf01410660) (by decide +kernel) fun h =>
  let h0 := pos h (eq817 r) rfl
  let h1 := neg h (eq97 r) rfl
  let h2 := neg h (eq162 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2351 (r : Model) : Yes (asgn r) (seeds 2351) :=
  moveClause r 2351 (sparseMask 0x65f0661) (by decide +kernel) fun h =>
  let h0 := neg h (eq818 r) rfl
  let h1 := neg h (eq817 r) rfl
  h0.1 h1

theorem seed2352 (r : Model) : Yes (asgn r) (seeds 2352) :=
  moveClause r 2352 (sparseMask 0x65d0661) (by decide +kernel) fun h =>
  let h0 := neg h (eq818 r) rfl
  let h1 := neg h (eq816 r) rfl
  h0.2.1 h1

theorem seed2353 (r : Model) : Yes (asgn r) (seeds 2353) :=
  moveClause r 2353 (sparseMask 0x65b0661) (by decide +kernel) fun h =>
  let h0 := neg h (eq818 r) rfl
  let h1 := neg h (eq815 r) rfl
  h0.2.2.1 h1

theorem seed2354 (r : Model) : Yes (asgn r) (seeds 2354) :=
  moveClause r 2354 (sparseMask 0x6590661) (by decide +kernel) fun h =>
  let h0 := neg h (eq818 r) rfl
  let h1 := neg h (eq814 r) rfl
  h0.2.2.2.1 h1

theorem seed2355 (r : Model) : Yes (asgn r) (seeds 2355) :=
  moveClause r 2355 (sparseMask 0x6570661) (by decide +kernel) fun h =>
  let h0 := neg h (eq818 r) rfl
  let h1 := neg h (eq813 r) rfl
  h0.2.2.2.2 h1

theorem seed2356 (r : Model) : Yes (asgn r) (seeds 2356) :=
  moveClause r 2356 (sparseMask 0x658065a065c065e06600662) (by decide +kernel) fun h =>
  let h0 := pos h (eq818 r) rfl
  let h1 := pos h (eq817 r) rfl
  let h2 := pos h (eq816 r) rfl
  let h3 := pos h (eq815 r) rfl
  let h4 := pos h (eq814 r) rfl
  let h5 := pos h (eq813 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed2357 (r : Model) : Yes (asgn r) (seeds 2357) :=
  moveClause r 2357 (sparseMask 0x47f0662) (by decide +kernel) fun h =>
  let h0 := neg h (eq577 r) rfl
  let h1 := pos h (eq818 r) rfl
  h1 ⟨(fun x : q817 r => r.q.forward 5 3 10 h0 x.2 (swap r 3 10 x.1)),(fun x : q816 r => r.q.forward 5 3 9 h0 x.2 (swap r 3 9 x.1)),(fun x : q815 r => r.q.forward 5 3 8 h0 x.2 (swap r 3 8 x.1)),(fun x : q814 r => r.q.forward 5 3 7 h0 x.2 (swap r 3 7 x.1)),(fun x : q813 r => r.q.forward 5 3 6 h0 x.2 (swap r 3 6 x.1))⟩

theorem seed2358 (r : Model) : Yes (asgn r) (seeds 2358) :=
  moveClause r 2358 (sparseMask 0xca0663) (by decide +kernel) fun h =>
  let h0 := neg h (eq819 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.1

theorem seed2359 (r : Model) : Yes (asgn r) (seeds 2359) :=
  moveClause r 2359 (sparseMask 0x60a0663) (by decide +kernel) fun h =>
  let h0 := neg h (eq819 r) rfl
  let h1 := pos h (eq774 r) rfl
  h1 h0.2

theorem seed2360 (r : Model) : Yes (asgn r) (seeds 2360) :=
  moveClause r 2360 (sparseMask 0xc906090664) (by decide +kernel) fun h =>
  let h0 := pos h (eq819 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq774 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2361 (r : Model) : Yes (asgn r) (seeds 2361) :=
  moveClause r 2361 (sparseMask 0xce0665) (by decide +kernel) fun h =>
  let h0 := neg h (eq820 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.1

theorem seed2362 (r : Model) : Yes (asgn r) (seeds 2362) :=
  moveClause r 2362 (sparseMask 0x6100665) (by decide +kernel) fun h =>
  let h0 := neg h (eq820 r) rfl
  let h1 := pos h (eq777 r) rfl
  h1 h0.2

theorem seed2363 (r : Model) : Yes (asgn r) (seeds 2363) :=
  moveClause r 2363 (sparseMask 0xcd060f0666) (by decide +kernel) fun h =>
  let h0 := pos h (eq820 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq777 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2364 (r : Model) : Yes (asgn r) (seeds 2364) :=
  moveClause r 2364 (sparseMask 0xd20667) (by decide +kernel) fun h =>
  let h0 := neg h (eq821 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.1

theorem seed2365 (r : Model) : Yes (asgn r) (seeds 2365) :=
  moveClause r 2365 (sparseMask 0x6160667) (by decide +kernel) fun h =>
  let h0 := neg h (eq821 r) rfl
  let h1 := pos h (eq780 r) rfl
  h1 h0.2

theorem seed2366 (r : Model) : Yes (asgn r) (seeds 2366) :=
  moveClause r 2366 (sparseMask 0xd106150668) (by decide +kernel) fun h =>
  let h0 := pos h (eq821 r) rfl
  let h1 := neg h (eq106 r) rfl
  let h2 := neg h (eq780 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2367 (r : Model) : Yes (asgn r) (seeds 2367) :=
  moveClause r 2367 (sparseMask 0xd60669) (by decide +kernel) fun h =>
  let h0 := neg h (eq822 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.1

theorem seed2368 (r : Model) : Yes (asgn r) (seeds 2368) :=
  moveClause r 2368 (sparseMask 0x61c0669) (by decide +kernel) fun h =>
  let h0 := neg h (eq822 r) rfl
  let h1 := pos h (eq783 r) rfl
  h1 h0.2

theorem seed2369 (r : Model) : Yes (asgn r) (seeds 2369) :=
  moveClause r 2369 (sparseMask 0xd5061b066a) (by decide +kernel) fun h =>
  let h0 := pos h (eq822 r) rfl
  let h1 := neg h (eq108 r) rfl
  let h2 := neg h (eq783 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2370 (r : Model) : Yes (asgn r) (seeds 2370) :=
  moveClause r 2370 (sparseMask 0xda066b) (by decide +kernel) fun h =>
  let h0 := neg h (eq823 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.1

theorem seed2371 (r : Model) : Yes (asgn r) (seeds 2371) :=
  moveClause r 2371 (sparseMask 0x622066b) (by decide +kernel) fun h =>
  let h0 := neg h (eq823 r) rfl
  let h1 := pos h (eq786 r) rfl
  h1 h0.2

theorem seed2372 (r : Model) : Yes (asgn r) (seeds 2372) :=
  moveClause r 2372 (sparseMask 0xd90621066c) (by decide +kernel) fun h =>
  let h0 := pos h (eq823 r) rfl
  let h1 := neg h (eq110 r) rfl
  let h2 := neg h (eq786 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2373 (r : Model) : Yes (asgn r) (seeds 2373) :=
  moveClause r 2373 (sparseMask 0x66b066d) (by decide +kernel) fun h =>
  let h0 := neg h (eq824 r) rfl
  let h1 := neg h (eq823 r) rfl
  h0.1 h1

theorem seed2374 (r : Model) : Yes (asgn r) (seeds 2374) :=
  moveClause r 2374 (sparseMask 0x669066d) (by decide +kernel) fun h =>
  let h0 := neg h (eq824 r) rfl
  let h1 := neg h (eq822 r) rfl
  h0.2.1 h1

theorem seed2375 (r : Model) : Yes (asgn r) (seeds 2375) :=
  moveClause r 2375 (sparseMask 0x667066d) (by decide +kernel) fun h =>
  let h0 := neg h (eq824 r) rfl
  let h1 := neg h (eq821 r) rfl
  h0.2.2.1 h1

theorem seed2376 (r : Model) : Yes (asgn r) (seeds 2376) :=
  moveClause r 2376 (sparseMask 0x665066d) (by decide +kernel) fun h =>
  let h0 := neg h (eq824 r) rfl
  let h1 := neg h (eq820 r) rfl
  h0.2.2.2.1 h1

theorem seed2377 (r : Model) : Yes (asgn r) (seeds 2377) :=
  moveClause r 2377 (sparseMask 0x663066d) (by decide +kernel) fun h =>
  let h0 := neg h (eq824 r) rfl
  let h1 := neg h (eq819 r) rfl
  h0.2.2.2.2 h1

theorem seed2378 (r : Model) : Yes (asgn r) (seeds 2378) :=
  moveClause r 2378 (sparseMask 0x66406660668066a066c066e) (by decide +kernel) fun h =>
  let h0 := pos h (eq824 r) rfl
  let h1 := pos h (eq823 r) rfl
  let h2 := pos h (eq822 r) rfl
  let h3 := pos h (eq821 r) rfl
  let h4 := pos h (eq820 r) rfl
  let h5 := pos h (eq819 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed2379 (r : Model) : Yes (asgn r) (seeds 2379) :=
  moveClause r 2379 (sparseMask 0x47f066e) (by decide +kernel) fun h =>
  let h0 := neg h (eq577 r) rfl
  let h1 := pos h (eq824 r) rfl
  h1 ⟨(fun x : q823 r => r.q.back 5 3 10 h0 x.1 ⟨(swap r 5 10 x.2.2),x.2.1⟩),(fun x : q822 r => r.q.back 5 3 9 h0 x.1 ⟨(swap r 5 9 x.2.2),x.2.1⟩),(fun x : q821 r => r.q.back 5 3 8 h0 x.1 ⟨(swap r 5 8 x.2.2),x.2.1⟩),(fun x : q820 r => r.q.back 5 3 7 h0 x.1 ⟨(swap r 5 7 x.2.2),x.2.1⟩),(fun x : q819 r => r.q.back 5 3 6 h0 x.1 ⟨(swap r 5 6 x.2.2),x.2.1⟩)⟩

theorem seed2380 (r : Model) : Yes (asgn r) (seeds 2380) :=
  moveClause r 2380 (sparseMask 0xe60581) (by decide +kernel) fun h =>
  let h0 := neg h (eq706 r) rfl
  let h1 := pos h (eq116 r) rfl
  h1 (swap r 5 4 (r.q.sub 5 4 h0))

theorem seed2381 (r : Model) : Yes (asgn r) (seeds 2381) :=
  moveClause r 2381 (sparseMask 0x5070581) (by decide +kernel) fun h =>
  let h0 := neg h (eq706 r) rfl
  let h1 := neg h (eq645 r) rfl
  r.q.asymm 5 4 h0 h1

theorem seed2382 (r : Model) : Yes (asgn r) (seeds 2382) :=
  moveClause r 2382 (sparseMask 0xe500ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq116 r) rfl
  r.q.gap 5 4 h0 (swap r 4 5 h1)

theorem seed2383 (r : Model) : Yes (asgn r) (seeds 2383) :=
  moveClause r 2383 (sparseMask 0xea066f) (by decide +kernel) fun h =>
  let h0 := neg h (eq825 r) rfl
  let h1 := pos h (eq118 r) rfl
  h1 h0.1

theorem seed2384 (r : Model) : Yes (asgn r) (seeds 2384) :=
  moveClause r 2384 (sparseMask 0x132066f) (by decide +kernel) fun h =>
  let h0 := neg h (eq825 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2

theorem seed2385 (r : Model) : Yes (asgn r) (seeds 2385) :=
  moveClause r 2385 (sparseMask 0xe901310670) (by decide +kernel) fun h =>
  let h0 := pos h (eq825 r) rfl
  let h1 := neg h (eq118 r) rfl
  let h2 := neg h (eq154 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2386 (r : Model) : Yes (asgn r) (seeds 2386) :=
  moveClause r 2386 (sparseMask 0xee0671) (by decide +kernel) fun h =>
  let h0 := neg h (eq826 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.1

theorem seed2387 (r : Model) : Yes (asgn r) (seeds 2387) :=
  moveClause r 2387 (sparseMask 0x1360671) (by decide +kernel) fun h =>
  let h0 := neg h (eq826 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2

theorem seed2388 (r : Model) : Yes (asgn r) (seeds 2388) :=
  moveClause r 2388 (sparseMask 0xed01350672) (by decide +kernel) fun h =>
  let h0 := pos h (eq826 r) rfl
  let h1 := neg h (eq120 r) rfl
  let h2 := neg h (eq156 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2389 (r : Model) : Yes (asgn r) (seeds 2389) :=
  moveClause r 2389 (sparseMask 0xf20673) (by decide +kernel) fun h =>
  let h0 := neg h (eq827 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.1

theorem seed2390 (r : Model) : Yes (asgn r) (seeds 2390) :=
  moveClause r 2390 (sparseMask 0x13a0673) (by decide +kernel) fun h =>
  let h0 := neg h (eq827 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2

theorem seed2391 (r : Model) : Yes (asgn r) (seeds 2391) :=
  moveClause r 2391 (sparseMask 0xf101390674) (by decide +kernel) fun h =>
  let h0 := pos h (eq827 r) rfl
  let h1 := neg h (eq122 r) rfl
  let h2 := neg h (eq158 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2392 (r : Model) : Yes (asgn r) (seeds 2392) :=
  moveClause r 2392 (sparseMask 0xf60675) (by decide +kernel) fun h =>
  let h0 := neg h (eq828 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.1

theorem seed2393 (r : Model) : Yes (asgn r) (seeds 2393) :=
  moveClause r 2393 (sparseMask 0x13e0675) (by decide +kernel) fun h =>
  let h0 := neg h (eq828 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2

theorem seed2394 (r : Model) : Yes (asgn r) (seeds 2394) :=
  moveClause r 2394 (sparseMask 0xf5013d0676) (by decide +kernel) fun h =>
  let h0 := pos h (eq828 r) rfl
  let h1 := neg h (eq124 r) rfl
  let h2 := neg h (eq160 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2395 (r : Model) : Yes (asgn r) (seeds 2395) :=
  moveClause r 2395 (sparseMask 0xfa0677) (by decide +kernel) fun h =>
  let h0 := neg h (eq829 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.1

theorem seed2396 (r : Model) : Yes (asgn r) (seeds 2396) :=
  moveClause r 2396 (sparseMask 0x1420677) (by decide +kernel) fun h =>
  let h0 := neg h (eq829 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2

theorem seed2397 (r : Model) : Yes (asgn r) (seeds 2397) :=
  moveClause r 2397 (sparseMask 0xf901410678) (by decide +kernel) fun h =>
  let h0 := pos h (eq829 r) rfl
  let h1 := neg h (eq126 r) rfl
  let h2 := neg h (eq162 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2398 (r : Model) : Yes (asgn r) (seeds 2398) :=
  moveClause r 2398 (sparseMask 0x6770679) (by decide +kernel) fun h =>
  let h0 := neg h (eq830 r) rfl
  let h1 := neg h (eq829 r) rfl
  h0.1 h1

theorem seed2399 (r : Model) : Yes (asgn r) (seeds 2399) :=
  moveClause r 2399 (sparseMask 0x6750679) (by decide +kernel) fun h =>
  let h0 := neg h (eq830 r) rfl
  let h1 := neg h (eq828 r) rfl
  h0.2.1 h1

theorem seed2400 (r : Model) : Yes (asgn r) (seeds 2400) :=
  moveClause r 2400 (sparseMask 0x6730679) (by decide +kernel) fun h =>
  let h0 := neg h (eq830 r) rfl
  let h1 := neg h (eq827 r) rfl
  h0.2.2.1 h1

theorem seed2401 (r : Model) : Yes (asgn r) (seeds 2401) :=
  moveClause r 2401 (sparseMask 0x6710679) (by decide +kernel) fun h =>
  let h0 := neg h (eq830 r) rfl
  let h1 := neg h (eq826 r) rfl
  h0.2.2.2.1 h1

theorem seed2402 (r : Model) : Yes (asgn r) (seeds 2402) :=
  moveClause r 2402 (sparseMask 0x66f0679) (by decide +kernel) fun h =>
  let h0 := neg h (eq830 r) rfl
  let h1 := neg h (eq825 r) rfl
  h0.2.2.2.2 h1

theorem seed2403 (r : Model) : Yes (asgn r) (seeds 2403) :=
  moveClause r 2403 (sparseMask 0x6700672067406760678067a) (by decide +kernel) fun h =>
  let h0 := pos h (eq830 r) rfl
  let h1 := pos h (eq829 r) rfl
  let h2 := pos h (eq828 r) rfl
  let h3 := pos h (eq827 r) rfl
  let h4 := pos h (eq826 r) rfl
  let h5 := pos h (eq825 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed2404 (r : Model) : Yes (asgn r) (seeds 2404) :=
  moveClause r 2404 (sparseMask 0x581067a) (by decide +kernel) fun h =>
  let h0 := neg h (eq706 r) rfl
  let h1 := pos h (eq830 r) rfl
  h1 ⟨(fun x : q829 r => r.q.forward 5 4 10 h0 x.2 (swap r 4 10 x.1)),(fun x : q828 r => r.q.forward 5 4 9 h0 x.2 (swap r 4 9 x.1)),(fun x : q827 r => r.q.forward 5 4 8 h0 x.2 (swap r 4 8 x.1)),(fun x : q826 r => r.q.forward 5 4 7 h0 x.2 (swap r 4 7 x.1)),(fun x : q825 r => r.q.forward 5 4 6 h0 x.2 (swap r 4 6 x.1))⟩

theorem seed2405 (r : Model) : Yes (asgn r) (seeds 2405) :=
  moveClause r 2405 (sparseMask 0x104067b) (by decide +kernel) fun h =>
  let h0 := neg h (eq831 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.1

theorem seed2406 (r : Model) : Yes (asgn r) (seeds 2406) :=
  moveClause r 2406 (sparseMask 0x60a067b) (by decide +kernel) fun h =>
  let h0 := neg h (eq831 r) rfl
  let h1 := pos h (eq774 r) rfl
  h1 h0.2

theorem seed2407 (r : Model) : Yes (asgn r) (seeds 2407) :=
  moveClause r 2407 (sparseMask 0x1030609067c) (by decide +kernel) fun h =>
  let h0 := pos h (eq831 r) rfl
  let h1 := neg h (eq131 r) rfl
  let h2 := neg h (eq774 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2408 (r : Model) : Yes (asgn r) (seeds 2408) :=
  moveClause r 2408 (sparseMask 0x108067d) (by decide +kernel) fun h =>
  let h0 := neg h (eq832 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.1

theorem seed2409 (r : Model) : Yes (asgn r) (seeds 2409) :=
  moveClause r 2409 (sparseMask 0x610067d) (by decide +kernel) fun h =>
  let h0 := neg h (eq832 r) rfl
  let h1 := pos h (eq777 r) rfl
  h1 h0.2

theorem seed2410 (r : Model) : Yes (asgn r) (seeds 2410) :=
  moveClause r 2410 (sparseMask 0x107060f067e) (by decide +kernel) fun h =>
  let h0 := pos h (eq832 r) rfl
  let h1 := neg h (eq133 r) rfl
  let h2 := neg h (eq777 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2411 (r : Model) : Yes (asgn r) (seeds 2411) :=
  moveClause r 2411 (sparseMask 0x10c067f) (by decide +kernel) fun h =>
  let h0 := neg h (eq833 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.1

theorem seed2412 (r : Model) : Yes (asgn r) (seeds 2412) :=
  moveClause r 2412 (sparseMask 0x616067f) (by decide +kernel) fun h =>
  let h0 := neg h (eq833 r) rfl
  let h1 := pos h (eq780 r) rfl
  h1 h0.2

theorem seed2413 (r : Model) : Yes (asgn r) (seeds 2413) :=
  moveClause r 2413 (sparseMask 0x10b06150680) (by decide +kernel) fun h =>
  let h0 := pos h (eq833 r) rfl
  let h1 := neg h (eq135 r) rfl
  let h2 := neg h (eq780 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2414 (r : Model) : Yes (asgn r) (seeds 2414) :=
  moveClause r 2414 (sparseMask 0x1100681) (by decide +kernel) fun h =>
  let h0 := neg h (eq834 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.1

theorem seed2415 (r : Model) : Yes (asgn r) (seeds 2415) :=
  moveClause r 2415 (sparseMask 0x61c0681) (by decide +kernel) fun h =>
  let h0 := neg h (eq834 r) rfl
  let h1 := pos h (eq783 r) rfl
  h1 h0.2

theorem seed2416 (r : Model) : Yes (asgn r) (seeds 2416) :=
  moveClause r 2416 (sparseMask 0x10f061b0682) (by decide +kernel) fun h =>
  let h0 := pos h (eq834 r) rfl
  let h1 := neg h (eq137 r) rfl
  let h2 := neg h (eq783 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2417 (r : Model) : Yes (asgn r) (seeds 2417) :=
  moveClause r 2417 (sparseMask 0x1140683) (by decide +kernel) fun h =>
  let h0 := neg h (eq835 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.1

theorem seed2418 (r : Model) : Yes (asgn r) (seeds 2418) :=
  moveClause r 2418 (sparseMask 0x6220683) (by decide +kernel) fun h =>
  let h0 := neg h (eq835 r) rfl
  let h1 := pos h (eq786 r) rfl
  h1 h0.2

theorem seed2419 (r : Model) : Yes (asgn r) (seeds 2419) :=
  moveClause r 2419 (sparseMask 0x11306210684) (by decide +kernel) fun h =>
  let h0 := pos h (eq835 r) rfl
  let h1 := neg h (eq139 r) rfl
  let h2 := neg h (eq786 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2420 (r : Model) : Yes (asgn r) (seeds 2420) :=
  moveClause r 2420 (sparseMask 0x6830685) (by decide +kernel) fun h =>
  let h0 := neg h (eq836 r) rfl
  let h1 := neg h (eq835 r) rfl
  h0.1 h1

theorem seed2421 (r : Model) : Yes (asgn r) (seeds 2421) :=
  moveClause r 2421 (sparseMask 0x6810685) (by decide +kernel) fun h =>
  let h0 := neg h (eq836 r) rfl
  let h1 := neg h (eq834 r) rfl
  h0.2.1 h1

theorem seed2422 (r : Model) : Yes (asgn r) (seeds 2422) :=
  moveClause r 2422 (sparseMask 0x67f0685) (by decide +kernel) fun h =>
  let h0 := neg h (eq836 r) rfl
  let h1 := neg h (eq833 r) rfl
  h0.2.2.1 h1

theorem seed2423 (r : Model) : Yes (asgn r) (seeds 2423) :=
  moveClause r 2423 (sparseMask 0x67d0685) (by decide +kernel) fun h =>
  let h0 := neg h (eq836 r) rfl
  let h1 := neg h (eq832 r) rfl
  h0.2.2.2.1 h1

theorem seed2424 (r : Model) : Yes (asgn r) (seeds 2424) :=
  moveClause r 2424 (sparseMask 0x67b0685) (by decide +kernel) fun h =>
  let h0 := neg h (eq836 r) rfl
  let h1 := neg h (eq831 r) rfl
  h0.2.2.2.2 h1

theorem seed2425 (r : Model) : Yes (asgn r) (seeds 2425) :=
  moveClause r 2425 (sparseMask 0x67c067e0680068206840686) (by decide +kernel) fun h =>
  let h0 := pos h (eq836 r) rfl
  let h1 := pos h (eq835 r) rfl
  let h2 := pos h (eq834 r) rfl
  let h3 := pos h (eq833 r) rfl
  let h4 := pos h (eq832 r) rfl
  let h5 := pos h (eq831 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed2426 (r : Model) : Yes (asgn r) (seeds 2426) :=
  moveClause r 2426 (sparseMask 0x5810686) (by decide +kernel) fun h =>
  let h0 := neg h (eq706 r) rfl
  let h1 := pos h (eq836 r) rfl
  h1 ⟨(fun x : q835 r => r.q.back 5 4 10 h0 x.1 ⟨(swap r 5 10 x.2.2),x.2.1⟩),(fun x : q834 r => r.q.back 5 4 9 h0 x.1 ⟨(swap r 5 9 x.2.2),x.2.1⟩),(fun x : q833 r => r.q.back 5 4 8 h0 x.1 ⟨(swap r 5 8 x.2.2),x.2.1⟩),(fun x : q832 r => r.q.back 5 4 7 h0 x.1 ⟨(swap r 5 7 x.2.2),x.2.1⟩),(fun x : q831 r => r.q.back 5 4 6 h0 x.1 ⟨(swap r 5 6 x.2.2),x.2.1⟩)⟩

theorem seed2427 (r : Model) : Yes (asgn r) (seeds 2427) :=
  moveClause r 2427 (sparseMask 0x11c0607) (by decide +kernel) fun h =>
  let h0 := neg h (eq773 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 ((r.q.sub 5 6 h0))

theorem seed2428 (r : Model) : Yes (asgn r) (seeds 2428) :=
  moveClause r 2428 (sparseMask 0x6070687) (by decide +kernel) fun h =>
  let h0 := neg h (eq773 r) rfl
  let h1 := neg h (eq837 r) rfl
  r.q.asymm 5 6 h0 h1

theorem seed2429 (r : Model) : Yes (asgn r) (seeds 2429) :=
  moveClause r 2429 (sparseMask 0x1360689) (by decide +kernel) fun h =>
  let h0 := neg h (eq838 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.1

theorem seed2430 (r : Model) : Yes (asgn r) (seeds 2430) :=
  moveClause r 2430 (sparseMask 0x14c0689) (by decide +kernel) fun h =>
  let h0 := neg h (eq838 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2

theorem seed2431 (r : Model) : Yes (asgn r) (seeds 2431) :=
  moveClause r 2431 (sparseMask 0x135014b068a) (by decide +kernel) fun h =>
  let h0 := pos h (eq838 r) rfl
  let h1 := neg h (eq156 r) rfl
  let h2 := neg h (eq167 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2432 (r : Model) : Yes (asgn r) (seeds 2432) :=
  moveClause r 2432 (sparseMask 0x13a068b) (by decide +kernel) fun h =>
  let h0 := neg h (eq839 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.1

theorem seed2433 (r : Model) : Yes (asgn r) (seeds 2433) :=
  moveClause r 2433 (sparseMask 0x150068b) (by decide +kernel) fun h =>
  let h0 := neg h (eq839 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2

theorem seed2434 (r : Model) : Yes (asgn r) (seeds 2434) :=
  moveClause r 2434 (sparseMask 0x139014f068c) (by decide +kernel) fun h =>
  let h0 := pos h (eq839 r) rfl
  let h1 := neg h (eq158 r) rfl
  let h2 := neg h (eq169 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2435 (r : Model) : Yes (asgn r) (seeds 2435) :=
  moveClause r 2435 (sparseMask 0x13e068d) (by decide +kernel) fun h =>
  let h0 := neg h (eq840 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.1

theorem seed2436 (r : Model) : Yes (asgn r) (seeds 2436) :=
  moveClause r 2436 (sparseMask 0x154068d) (by decide +kernel) fun h =>
  let h0 := neg h (eq840 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2

theorem seed2437 (r : Model) : Yes (asgn r) (seeds 2437) :=
  moveClause r 2437 (sparseMask 0x13d0153068e) (by decide +kernel) fun h =>
  let h0 := pos h (eq840 r) rfl
  let h1 := neg h (eq160 r) rfl
  let h2 := neg h (eq171 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2438 (r : Model) : Yes (asgn r) (seeds 2438) :=
  moveClause r 2438 (sparseMask 0x142068f) (by decide +kernel) fun h =>
  let h0 := neg h (eq841 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.1

theorem seed2439 (r : Model) : Yes (asgn r) (seeds 2439) :=
  moveClause r 2439 (sparseMask 0x158068f) (by decide +kernel) fun h =>
  let h0 := neg h (eq841 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2

theorem seed2440 (r : Model) : Yes (asgn r) (seeds 2440) :=
  moveClause r 2440 (sparseMask 0x14101570690) (by decide +kernel) fun h =>
  let h0 := pos h (eq841 r) rfl
  let h1 := neg h (eq162 r) rfl
  let h2 := neg h (eq173 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2441 (r : Model) : Yes (asgn r) (seeds 2441) :=
  moveClause r 2441 (sparseMask 0x68f0691) (by decide +kernel) fun h =>
  let h0 := neg h (eq842 r) rfl
  let h1 := neg h (eq841 r) rfl
  h0.1 h1

theorem seed2442 (r : Model) : Yes (asgn r) (seeds 2442) :=
  moveClause r 2442 (sparseMask 0x68d0691) (by decide +kernel) fun h =>
  let h0 := neg h (eq842 r) rfl
  let h1 := neg h (eq840 r) rfl
  h0.2.1 h1

theorem seed2443 (r : Model) : Yes (asgn r) (seeds 2443) :=
  moveClause r 2443 (sparseMask 0x68b0691) (by decide +kernel) fun h =>
  let h0 := neg h (eq842 r) rfl
  let h1 := neg h (eq839 r) rfl
  h0.2.2.1 h1

theorem seed2444 (r : Model) : Yes (asgn r) (seeds 2444) :=
  moveClause r 2444 (sparseMask 0x6890691) (by decide +kernel) fun h =>
  let h0 := neg h (eq842 r) rfl
  let h1 := neg h (eq838 r) rfl
  h0.2.2.2 h1

theorem seed2445 (r : Model) : Yes (asgn r) (seeds 2445) :=
  moveClause r 2445 (sparseMask 0x68a068c068e06900692) (by decide +kernel) fun h =>
  let h0 := pos h (eq842 r) rfl
  let h1 := pos h (eq841 r) rfl
  let h2 := pos h (eq840 r) rfl
  let h3 := pos h (eq839 r) rfl
  let h4 := pos h (eq838 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed2446 (r : Model) : Yes (asgn r) (seeds 2446) :=
  moveClause r 2446 (sparseMask 0x6070692) (by decide +kernel) fun h =>
  let h0 := neg h (eq773 r) rfl
  let h1 := pos h (eq842 r) rfl
  h1 ⟨(fun x : q841 r => r.q.forward 5 6 10 h0 x.1 (swap r 6 10 x.2)),(fun x : q840 r => r.q.forward 5 6 9 h0 x.1 (swap r 6 9 x.2)),(fun x : q839 r => r.q.forward 5 6 8 h0 x.1 (swap r 6 8 x.2)),(fun x : q838 r => r.q.forward 5 6 7 h0 x.1 (swap r 6 7 x.2))⟩

theorem seed2447 (r : Model) : Yes (asgn r) (seeds 2447) :=
  moveClause r 2447 (sparseMask 0x15e0693) (by decide +kernel) fun h =>
  let h0 := neg h (eq843 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.1

theorem seed2448 (r : Model) : Yes (asgn r) (seeds 2448) :=
  moveClause r 2448 (sparseMask 0x6100693) (by decide +kernel) fun h =>
  let h0 := neg h (eq843 r) rfl
  let h1 := pos h (eq777 r) rfl
  h1 h0.2

theorem seed2449 (r : Model) : Yes (asgn r) (seeds 2449) :=
  moveClause r 2449 (sparseMask 0x15d060f0694) (by decide +kernel) fun h =>
  let h0 := pos h (eq843 r) rfl
  let h1 := neg h (eq176 r) rfl
  let h2 := neg h (eq777 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2450 (r : Model) : Yes (asgn r) (seeds 2450) :=
  moveClause r 2450 (sparseMask 0x1620695) (by decide +kernel) fun h =>
  let h0 := neg h (eq844 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.1

theorem seed2451 (r : Model) : Yes (asgn r) (seeds 2451) :=
  moveClause r 2451 (sparseMask 0x6160695) (by decide +kernel) fun h =>
  let h0 := neg h (eq844 r) rfl
  let h1 := pos h (eq780 r) rfl
  h1 h0.2

theorem seed2452 (r : Model) : Yes (asgn r) (seeds 2452) :=
  moveClause r 2452 (sparseMask 0x16106150696) (by decide +kernel) fun h =>
  let h0 := pos h (eq844 r) rfl
  let h1 := neg h (eq178 r) rfl
  let h2 := neg h (eq780 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2453 (r : Model) : Yes (asgn r) (seeds 2453) :=
  moveClause r 2453 (sparseMask 0x1660697) (by decide +kernel) fun h =>
  let h0 := neg h (eq845 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.1

theorem seed2454 (r : Model) : Yes (asgn r) (seeds 2454) :=
  moveClause r 2454 (sparseMask 0x61c0697) (by decide +kernel) fun h =>
  let h0 := neg h (eq845 r) rfl
  let h1 := pos h (eq783 r) rfl
  h1 h0.2

theorem seed2455 (r : Model) : Yes (asgn r) (seeds 2455) :=
  moveClause r 2455 (sparseMask 0x165061b0698) (by decide +kernel) fun h =>
  let h0 := pos h (eq845 r) rfl
  let h1 := neg h (eq180 r) rfl
  let h2 := neg h (eq783 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2456 (r : Model) : Yes (asgn r) (seeds 2456) :=
  moveClause r 2456 (sparseMask 0x16a0699) (by decide +kernel) fun h =>
  let h0 := neg h (eq846 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.1

theorem seed2457 (r : Model) : Yes (asgn r) (seeds 2457) :=
  moveClause r 2457 (sparseMask 0x6220699) (by decide +kernel) fun h =>
  let h0 := neg h (eq846 r) rfl
  let h1 := pos h (eq786 r) rfl
  h1 h0.2

theorem seed2458 (r : Model) : Yes (asgn r) (seeds 2458) :=
  moveClause r 2458 (sparseMask 0x1690621069a) (by decide +kernel) fun h =>
  let h0 := pos h (eq846 r) rfl
  let h1 := neg h (eq182 r) rfl
  let h2 := neg h (eq786 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2459 (r : Model) : Yes (asgn r) (seeds 2459) :=
  moveClause r 2459 (sparseMask 0x699069b) (by decide +kernel) fun h =>
  let h0 := neg h (eq847 r) rfl
  let h1 := neg h (eq846 r) rfl
  h0.1 h1

theorem seed2460 (r : Model) : Yes (asgn r) (seeds 2460) :=
  moveClause r 2460 (sparseMask 0x697069b) (by decide +kernel) fun h =>
  let h0 := neg h (eq847 r) rfl
  let h1 := neg h (eq845 r) rfl
  h0.2.1 h1

theorem seed2461 (r : Model) : Yes (asgn r) (seeds 2461) :=
  moveClause r 2461 (sparseMask 0x695069b) (by decide +kernel) fun h =>
  let h0 := neg h (eq847 r) rfl
  let h1 := neg h (eq844 r) rfl
  h0.2.2.1 h1

theorem seed2462 (r : Model) : Yes (asgn r) (seeds 2462) :=
  moveClause r 2462 (sparseMask 0x693069b) (by decide +kernel) fun h =>
  let h0 := neg h (eq847 r) rfl
  let h1 := neg h (eq843 r) rfl
  h0.2.2.2 h1

theorem seed2463 (r : Model) : Yes (asgn r) (seeds 2463) :=
  moveClause r 2463 (sparseMask 0x69406960698069a069c) (by decide +kernel) fun h =>
  let h0 := pos h (eq847 r) rfl
  let h1 := pos h (eq846 r) rfl
  let h2 := pos h (eq845 r) rfl
  let h3 := pos h (eq844 r) rfl
  let h4 := pos h (eq843 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed2464 (r : Model) : Yes (asgn r) (seeds 2464) :=
  moveClause r 2464 (sparseMask 0x607069c) (by decide +kernel) fun h =>
  let h0 := neg h (eq773 r) rfl
  let h1 := pos h (eq847 r) rfl
  h1 ⟨(fun x : q846 r => r.q.back 5 6 10 h0 x.1 ⟨(swap r 5 10 x.2.2),x.2.1⟩),(fun x : q845 r => r.q.back 5 6 9 h0 x.1 ⟨(swap r 5 9 x.2.2),x.2.1⟩),(fun x : q844 r => r.q.back 5 6 8 h0 x.1 ⟨(swap r 5 8 x.2.2),x.2.1⟩),(fun x : q843 r => r.q.back 5 6 7 h0 x.1 ⟨(swap r 5 7 x.2.2),x.2.1⟩)⟩

theorem seed2465 (r : Model) : Yes (asgn r) (seeds 2465) :=
  moveClause r 2465 (sparseMask 0x120060d) (by decide +kernel) fun h =>
  let h0 := neg h (eq776 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 ((r.q.sub 5 7 h0))

theorem seed2466 (r : Model) : Yes (asgn r) (seeds 2466) :=
  moveClause r 2466 (sparseMask 0x60d069d) (by decide +kernel) fun h =>
  let h0 := neg h (eq776 r) rfl
  let h1 := neg h (eq848 r) rfl
  r.q.asymm 5 7 h0 h1

theorem seed2467 (r : Model) : Yes (asgn r) (seeds 2467) :=
  moveClause r 2467 (sparseMask 0x132069f) (by decide +kernel) fun h =>
  let h0 := neg h (eq849 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.1

theorem seed2468 (r : Model) : Yes (asgn r) (seeds 2468) :=
  moveClause r 2468 (sparseMask 0x14c069f) (by decide +kernel) fun h =>
  let h0 := neg h (eq849 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2

theorem seed2469 (r : Model) : Yes (asgn r) (seeds 2469) :=
  moveClause r 2469 (sparseMask 0x131014b06a0) (by decide +kernel) fun h =>
  let h0 := pos h (eq849 r) rfl
  let h1 := neg h (eq154 r) rfl
  let h2 := neg h (eq167 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2470 (r : Model) : Yes (asgn r) (seeds 2470) :=
  moveClause r 2470 (sparseMask 0x13a06a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq850 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.1

theorem seed2471 (r : Model) : Yes (asgn r) (seeds 2471) :=
  moveClause r 2471 (sparseMask 0x17606a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq850 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2

theorem seed2472 (r : Model) : Yes (asgn r) (seeds 2472) :=
  moveClause r 2472 (sparseMask 0x139017506a2) (by decide +kernel) fun h =>
  let h0 := pos h (eq850 r) rfl
  let h1 := neg h (eq158 r) rfl
  let h2 := neg h (eq188 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2473 (r : Model) : Yes (asgn r) (seeds 2473) :=
  moveClause r 2473 (sparseMask 0x13e06a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq851 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.1

theorem seed2474 (r : Model) : Yes (asgn r) (seeds 2474) :=
  moveClause r 2474 (sparseMask 0x17a06a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq851 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2

theorem seed2475 (r : Model) : Yes (asgn r) (seeds 2475) :=
  moveClause r 2475 (sparseMask 0x13d017906a4) (by decide +kernel) fun h =>
  let h0 := pos h (eq851 r) rfl
  let h1 := neg h (eq160 r) rfl
  let h2 := neg h (eq190 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2476 (r : Model) : Yes (asgn r) (seeds 2476) :=
  moveClause r 2476 (sparseMask 0x14206a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq852 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.1

theorem seed2477 (r : Model) : Yes (asgn r) (seeds 2477) :=
  moveClause r 2477 (sparseMask 0x17e06a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq852 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2

theorem seed2478 (r : Model) : Yes (asgn r) (seeds 2478) :=
  moveClause r 2478 (sparseMask 0x141017d06a6) (by decide +kernel) fun h =>
  let h0 := pos h (eq852 r) rfl
  let h1 := neg h (eq162 r) rfl
  let h2 := neg h (eq192 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2479 (r : Model) : Yes (asgn r) (seeds 2479) :=
  moveClause r 2479 (sparseMask 0x6a506a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq853 r) rfl
  let h1 := neg h (eq852 r) rfl
  h0.1 h1

theorem seed2480 (r : Model) : Yes (asgn r) (seeds 2480) :=
  moveClause r 2480 (sparseMask 0x6a306a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq853 r) rfl
  let h1 := neg h (eq851 r) rfl
  h0.2.1 h1

theorem seed2481 (r : Model) : Yes (asgn r) (seeds 2481) :=
  moveClause r 2481 (sparseMask 0x6a106a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq853 r) rfl
  let h1 := neg h (eq850 r) rfl
  h0.2.2.1 h1

theorem seed2482 (r : Model) : Yes (asgn r) (seeds 2482) :=
  moveClause r 2482 (sparseMask 0x69f06a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq853 r) rfl
  let h1 := neg h (eq849 r) rfl
  h0.2.2.2 h1

theorem seed2483 (r : Model) : Yes (asgn r) (seeds 2483) :=
  moveClause r 2483 (sparseMask 0x6a006a206a406a606a8) (by decide +kernel) fun h =>
  let h0 := pos h (eq853 r) rfl
  let h1 := pos h (eq852 r) rfl
  let h2 := pos h (eq851 r) rfl
  let h3 := pos h (eq850 r) rfl
  let h4 := pos h (eq849 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed2484 (r : Model) : Yes (asgn r) (seeds 2484) :=
  moveClause r 2484 (sparseMask 0x60d06a8) (by decide +kernel) fun h =>
  let h0 := neg h (eq776 r) rfl
  let h1 := pos h (eq853 r) rfl
  h1 ⟨(fun x : q852 r => r.q.forward 5 7 10 h0 x.1 (swap r 7 10 x.2)),(fun x : q851 r => r.q.forward 5 7 9 h0 x.1 (swap r 7 9 x.2)),(fun x : q850 r => r.q.forward 5 7 8 h0 x.1 (swap r 7 8 x.2)),(fun x : q849 r => r.q.forward 5 7 6 h0 x.1 x.2)⟩

theorem seed2485 (r : Model) : Yes (asgn r) (seeds 2485) :=
  moveClause r 2485 (sparseMask 0x18406a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq854 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.1

theorem seed2486 (r : Model) : Yes (asgn r) (seeds 2486) :=
  moveClause r 2486 (sparseMask 0x61606a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq854 r) rfl
  let h1 := pos h (eq780 r) rfl
  h1 h0.2

theorem seed2487 (r : Model) : Yes (asgn r) (seeds 2487) :=
  moveClause r 2487 (sparseMask 0x183061506aa) (by decide +kernel) fun h =>
  let h0 := pos h (eq854 r) rfl
  let h1 := neg h (eq195 r) rfl
  let h2 := neg h (eq780 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2488 (r : Model) : Yes (asgn r) (seeds 2488) :=
  moveClause r 2488 (sparseMask 0x18806ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq855 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.1

theorem seed2489 (r : Model) : Yes (asgn r) (seeds 2489) :=
  moveClause r 2489 (sparseMask 0x61c06ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq855 r) rfl
  let h1 := pos h (eq783 r) rfl
  h1 h0.2

theorem seed2490 (r : Model) : Yes (asgn r) (seeds 2490) :=
  moveClause r 2490 (sparseMask 0x187061b06ac) (by decide +kernel) fun h =>
  let h0 := pos h (eq855 r) rfl
  let h1 := neg h (eq197 r) rfl
  let h2 := neg h (eq783 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2491 (r : Model) : Yes (asgn r) (seeds 2491) :=
  moveClause r 2491 (sparseMask 0x18c06ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq856 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.1

theorem seed2492 (r : Model) : Yes (asgn r) (seeds 2492) :=
  moveClause r 2492 (sparseMask 0x62206ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq856 r) rfl
  let h1 := pos h (eq786 r) rfl
  h1 h0.2

theorem seed2493 (r : Model) : Yes (asgn r) (seeds 2493) :=
  moveClause r 2493 (sparseMask 0x18b062106ae) (by decide +kernel) fun h =>
  let h0 := pos h (eq856 r) rfl
  let h1 := neg h (eq199 r) rfl
  let h2 := neg h (eq786 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2494 (r : Model) : Yes (asgn r) (seeds 2494) :=
  moveClause r 2494 (sparseMask 0x6ad06af) (by decide +kernel) fun h =>
  let h0 := neg h (eq857 r) rfl
  let h1 := neg h (eq856 r) rfl
  h0.1 h1

theorem seed2495 (r : Model) : Yes (asgn r) (seeds 2495) :=
  moveClause r 2495 (sparseMask 0x6ab06af) (by decide +kernel) fun h =>
  let h0 := neg h (eq857 r) rfl
  let h1 := neg h (eq855 r) rfl
  h0.2.1 h1

theorem seed2496 (r : Model) : Yes (asgn r) (seeds 2496) :=
  moveClause r 2496 (sparseMask 0x6a906af) (by decide +kernel) fun h =>
  let h0 := neg h (eq857 r) rfl
  let h1 := neg h (eq854 r) rfl
  h0.2.2 h1

theorem seed2497 (r : Model) : Yes (asgn r) (seeds 2497) :=
  moveClause r 2497 (sparseMask 0x6aa06ac06ae06b0) (by decide +kernel) fun h =>
  let h0 := pos h (eq857 r) rfl
  let h1 := pos h (eq856 r) rfl
  let h2 := pos h (eq855 r) rfl
  let h3 := pos h (eq854 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed2498 (r : Model) : Yes (asgn r) (seeds 2498) :=
  moveClause r 2498 (sparseMask 0x60d06b0) (by decide +kernel) fun h =>
  let h0 := neg h (eq776 r) rfl
  let h1 := pos h (eq857 r) rfl
  h1 ⟨(fun x : q856 r => r.q.back 5 7 10 h0 x.1 ⟨(swap r 5 10 x.2.2),x.2.1⟩),(fun x : q855 r => r.q.back 5 7 9 h0 x.1 ⟨(swap r 5 9 x.2.2),x.2.1⟩),(fun x : q854 r => r.q.back 5 7 8 h0 x.1 ⟨(swap r 5 8 x.2.2),x.2.1⟩)⟩

theorem seed2499 (r : Model) : Yes (asgn r) (seeds 2499) :=
  moveClause r 2499 (sparseMask 0x1240613) (by decide +kernel) fun h =>
  let h0 := neg h (eq779 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 ((r.q.sub 5 8 h0))

theorem seed2500 (r : Model) : Yes (asgn r) (seeds 2500) :=
  moveClause r 2500 (sparseMask 0x61306b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq779 r) rfl
  let h1 := neg h (eq858 r) rfl
  r.q.asymm 5 8 h0 h1

theorem seed2501 (r : Model) : Yes (asgn r) (seeds 2501) :=
  moveClause r 2501 (sparseMask 0x13206b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq859 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.1

theorem seed2502 (r : Model) : Yes (asgn r) (seeds 2502) :=
  moveClause r 2502 (sparseMask 0x15006b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq859 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2

theorem seed2503 (r : Model) : Yes (asgn r) (seeds 2503) :=
  moveClause r 2503 (sparseMask 0x131014f06b4) (by decide +kernel) fun h =>
  let h0 := pos h (eq859 r) rfl
  let h1 := neg h (eq154 r) rfl
  let h2 := neg h (eq169 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2504 (r : Model) : Yes (asgn r) (seeds 2504) :=
  moveClause r 2504 (sparseMask 0x13606b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq860 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.1

theorem seed2505 (r : Model) : Yes (asgn r) (seeds 2505) :=
  moveClause r 2505 (sparseMask 0x17606b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq860 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2

theorem seed2506 (r : Model) : Yes (asgn r) (seeds 2506) :=
  moveClause r 2506 (sparseMask 0x135017506b6) (by decide +kernel) fun h =>
  let h0 := pos h (eq860 r) rfl
  let h1 := neg h (eq156 r) rfl
  let h2 := neg h (eq188 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2507 (r : Model) : Yes (asgn r) (seeds 2507) :=
  moveClause r 2507 (sparseMask 0x13e06b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq861 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.1

theorem seed2508 (r : Model) : Yes (asgn r) (seeds 2508) :=
  moveClause r 2508 (sparseMask 0x19a06b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq861 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2

theorem seed2509 (r : Model) : Yes (asgn r) (seeds 2509) :=
  moveClause r 2509 (sparseMask 0x13d019906b8) (by decide +kernel) fun h =>
  let h0 := pos h (eq861 r) rfl
  let h1 := neg h (eq160 r) rfl
  let h2 := neg h (eq206 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2510 (r : Model) : Yes (asgn r) (seeds 2510) :=
  moveClause r 2510 (sparseMask 0x14206b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq862 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.1

theorem seed2511 (r : Model) : Yes (asgn r) (seeds 2511) :=
  moveClause r 2511 (sparseMask 0x19e06b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq862 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2

theorem seed2512 (r : Model) : Yes (asgn r) (seeds 2512) :=
  moveClause r 2512 (sparseMask 0x141019d06ba) (by decide +kernel) fun h =>
  let h0 := pos h (eq862 r) rfl
  let h1 := neg h (eq162 r) rfl
  let h2 := neg h (eq208 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2513 (r : Model) : Yes (asgn r) (seeds 2513) :=
  moveClause r 2513 (sparseMask 0x6b906bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq863 r) rfl
  let h1 := neg h (eq862 r) rfl
  h0.1 h1

theorem seed2514 (r : Model) : Yes (asgn r) (seeds 2514) :=
  moveClause r 2514 (sparseMask 0x6b706bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq863 r) rfl
  let h1 := neg h (eq861 r) rfl
  h0.2.1 h1

theorem seed2515 (r : Model) : Yes (asgn r) (seeds 2515) :=
  moveClause r 2515 (sparseMask 0x6b506bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq863 r) rfl
  let h1 := neg h (eq860 r) rfl
  h0.2.2.1 h1

theorem seed2516 (r : Model) : Yes (asgn r) (seeds 2516) :=
  moveClause r 2516 (sparseMask 0x6b306bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq863 r) rfl
  let h1 := neg h (eq859 r) rfl
  h0.2.2.2 h1

theorem seed2517 (r : Model) : Yes (asgn r) (seeds 2517) :=
  moveClause r 2517 (sparseMask 0x6b406b606b806ba06bc) (by decide +kernel) fun h =>
  let h0 := pos h (eq863 r) rfl
  let h1 := pos h (eq862 r) rfl
  let h2 := pos h (eq861 r) rfl
  let h3 := pos h (eq860 r) rfl
  let h4 := pos h (eq859 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed2518 (r : Model) : Yes (asgn r) (seeds 2518) :=
  moveClause r 2518 (sparseMask 0x61306bc) (by decide +kernel) fun h =>
  let h0 := neg h (eq779 r) rfl
  let h1 := pos h (eq863 r) rfl
  h1 ⟨(fun x : q862 r => r.q.forward 5 8 10 h0 x.1 (swap r 8 10 x.2)),(fun x : q861 r => r.q.forward 5 8 9 h0 x.1 (swap r 8 9 x.2)),(fun x : q860 r => r.q.forward 5 8 7 h0 x.1 x.2),(fun x : q859 r => r.q.forward 5 8 6 h0 x.1 x.2)⟩

theorem seed2519 (r : Model) : Yes (asgn r) (seeds 2519) :=
  moveClause r 2519 (sparseMask 0x1a406bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq864 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.1

end ElevenFiveSAT
