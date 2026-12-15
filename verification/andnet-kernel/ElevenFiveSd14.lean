import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed2520 (r : Model) : Yes (asgn r) (seeds 2520) :=
  moveClause r 2520 (sparseMask 0x61c06bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq864 r) rfl
  let h1 := pos h (eq783 r) rfl
  h1 h0.2

theorem seed2521 (r : Model) : Yes (asgn r) (seeds 2521) :=
  moveClause r 2521 (sparseMask 0x1a3061b06be) (by decide +kernel) fun h =>
  let h0 := pos h (eq864 r) rfl
  let h1 := neg h (eq211 r) rfl
  let h2 := neg h (eq783 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2522 (r : Model) : Yes (asgn r) (seeds 2522) :=
  moveClause r 2522 (sparseMask 0x1a806bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq865 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.1

theorem seed2523 (r : Model) : Yes (asgn r) (seeds 2523) :=
  moveClause r 2523 (sparseMask 0x62206bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq865 r) rfl
  let h1 := pos h (eq786 r) rfl
  h1 h0.2

theorem seed2524 (r : Model) : Yes (asgn r) (seeds 2524) :=
  moveClause r 2524 (sparseMask 0x1a7062106c0) (by decide +kernel) fun h =>
  let h0 := pos h (eq865 r) rfl
  let h1 := neg h (eq213 r) rfl
  let h2 := neg h (eq786 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2525 (r : Model) : Yes (asgn r) (seeds 2525) :=
  moveClause r 2525 (sparseMask 0x6bf06c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq866 r) rfl
  let h1 := neg h (eq865 r) rfl
  h0.1 h1

theorem seed2526 (r : Model) : Yes (asgn r) (seeds 2526) :=
  moveClause r 2526 (sparseMask 0x6bd06c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq866 r) rfl
  let h1 := neg h (eq864 r) rfl
  h0.2 h1

theorem seed2527 (r : Model) : Yes (asgn r) (seeds 2527) :=
  moveClause r 2527 (sparseMask 0x6be06c006c2) (by decide +kernel) fun h =>
  let h0 := pos h (eq866 r) rfl
  let h1 := pos h (eq865 r) rfl
  let h2 := pos h (eq864 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2528 (r : Model) : Yes (asgn r) (seeds 2528) :=
  moveClause r 2528 (sparseMask 0x61306c2) (by decide +kernel) fun h =>
  let h0 := neg h (eq779 r) rfl
  let h1 := pos h (eq866 r) rfl
  h1 ⟨(fun x : q865 r => r.q.back 5 8 10 h0 x.1 ⟨(swap r 5 10 x.2.2),x.2.1⟩),(fun x : q864 r => r.q.back 5 8 9 h0 x.1 ⟨(swap r 5 9 x.2.2),x.2.1⟩)⟩

theorem seed2529 (r : Model) : Yes (asgn r) (seeds 2529) :=
  moveClause r 2529 (sparseMask 0x1280619) (by decide +kernel) fun h =>
  let h0 := neg h (eq782 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 ((r.q.sub 5 9 h0))

theorem seed2530 (r : Model) : Yes (asgn r) (seeds 2530) :=
  moveClause r 2530 (sparseMask 0x61906c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq782 r) rfl
  let h1 := neg h (eq867 r) rfl
  r.q.asymm 5 9 h0 h1

theorem seed2531 (r : Model) : Yes (asgn r) (seeds 2531) :=
  moveClause r 2531 (sparseMask 0x13206c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq868 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.1

theorem seed2532 (r : Model) : Yes (asgn r) (seeds 2532) :=
  moveClause r 2532 (sparseMask 0x15406c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq868 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2

theorem seed2533 (r : Model) : Yes (asgn r) (seeds 2533) :=
  moveClause r 2533 (sparseMask 0x131015306c6) (by decide +kernel) fun h =>
  let h0 := pos h (eq868 r) rfl
  let h1 := neg h (eq154 r) rfl
  let h2 := neg h (eq171 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2534 (r : Model) : Yes (asgn r) (seeds 2534) :=
  moveClause r 2534 (sparseMask 0x13606c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq869 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.1

theorem seed2535 (r : Model) : Yes (asgn r) (seeds 2535) :=
  moveClause r 2535 (sparseMask 0x17a06c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq869 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2

theorem seed2536 (r : Model) : Yes (asgn r) (seeds 2536) :=
  moveClause r 2536 (sparseMask 0x135017906c8) (by decide +kernel) fun h =>
  let h0 := pos h (eq869 r) rfl
  let h1 := neg h (eq156 r) rfl
  let h2 := neg h (eq190 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2537 (r : Model) : Yes (asgn r) (seeds 2537) :=
  moveClause r 2537 (sparseMask 0x13a06c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq870 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.1

theorem seed2538 (r : Model) : Yes (asgn r) (seeds 2538) :=
  moveClause r 2538 (sparseMask 0x19a06c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq870 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2

theorem seed2539 (r : Model) : Yes (asgn r) (seeds 2539) :=
  moveClause r 2539 (sparseMask 0x139019906ca) (by decide +kernel) fun h =>
  let h0 := pos h (eq870 r) rfl
  let h1 := neg h (eq158 r) rfl
  let h2 := neg h (eq206 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2540 (r : Model) : Yes (asgn r) (seeds 2540) :=
  moveClause r 2540 (sparseMask 0x14206cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq871 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.1

theorem seed2541 (r : Model) : Yes (asgn r) (seeds 2541) :=
  moveClause r 2541 (sparseMask 0x1b806cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq871 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2

theorem seed2542 (r : Model) : Yes (asgn r) (seeds 2542) :=
  moveClause r 2542 (sparseMask 0x14101b706cc) (by decide +kernel) fun h =>
  let h0 := pos h (eq871 r) rfl
  let h1 := neg h (eq162 r) rfl
  let h2 := neg h (eq221 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2543 (r : Model) : Yes (asgn r) (seeds 2543) :=
  moveClause r 2543 (sparseMask 0x6cb06cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq872 r) rfl
  let h1 := neg h (eq871 r) rfl
  h0.1 h1

theorem seed2544 (r : Model) : Yes (asgn r) (seeds 2544) :=
  moveClause r 2544 (sparseMask 0x6c906cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq872 r) rfl
  let h1 := neg h (eq870 r) rfl
  h0.2.1 h1

theorem seed2545 (r : Model) : Yes (asgn r) (seeds 2545) :=
  moveClause r 2545 (sparseMask 0x6c706cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq872 r) rfl
  let h1 := neg h (eq869 r) rfl
  h0.2.2.1 h1

theorem seed2546 (r : Model) : Yes (asgn r) (seeds 2546) :=
  moveClause r 2546 (sparseMask 0x6c506cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq872 r) rfl
  let h1 := neg h (eq868 r) rfl
  h0.2.2.2 h1

theorem seed2547 (r : Model) : Yes (asgn r) (seeds 2547) :=
  moveClause r 2547 (sparseMask 0x6c606c806ca06cc06ce) (by decide +kernel) fun h =>
  let h0 := pos h (eq872 r) rfl
  let h1 := pos h (eq871 r) rfl
  let h2 := pos h (eq870 r) rfl
  let h3 := pos h (eq869 r) rfl
  let h4 := pos h (eq868 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed2548 (r : Model) : Yes (asgn r) (seeds 2548) :=
  moveClause r 2548 (sparseMask 0x61906ce) (by decide +kernel) fun h =>
  let h0 := neg h (eq782 r) rfl
  let h1 := pos h (eq872 r) rfl
  h1 ⟨(fun x : q871 r => r.q.forward 5 9 10 h0 x.1 (swap r 9 10 x.2)),(fun x : q870 r => r.q.forward 5 9 8 h0 x.1 x.2),(fun x : q869 r => r.q.forward 5 9 7 h0 x.1 x.2),(fun x : q868 r => r.q.forward 5 9 6 h0 x.1 x.2)⟩

theorem seed2549 (r : Model) : Yes (asgn r) (seeds 2549) :=
  moveClause r 2549 (sparseMask 0x1be06cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq873 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.1

theorem seed2550 (r : Model) : Yes (asgn r) (seeds 2550) :=
  moveClause r 2550 (sparseMask 0x62206cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq873 r) rfl
  let h1 := pos h (eq786 r) rfl
  h1 h0.2

theorem seed2551 (r : Model) : Yes (asgn r) (seeds 2551) :=
  moveClause r 2551 (sparseMask 0x1bd062106d0) (by decide +kernel) fun h =>
  let h0 := pos h (eq873 r) rfl
  let h1 := neg h (eq224 r) rfl
  let h2 := neg h (eq786 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2552 (r : Model) : Yes (asgn r) (seeds 2552) :=
  moveClause r 2552 (sparseMask 0x61906cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq782 r) rfl
  let h1 := neg h (eq873 r) rfl
  (fun x : q873 r => r.q.back 5 9 10 h0 x.1 ⟨(swap r 5 10 x.2.2),x.2.1⟩) h1

theorem seed2553 (r : Model) : Yes (asgn r) (seeds 2553) :=
  moveClause r 2553 (sparseMask 0x12c061f) (by decide +kernel) fun h =>
  let h0 := neg h (eq785 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 ((r.q.sub 5 10 h0))

theorem seed2554 (r : Model) : Yes (asgn r) (seeds 2554) :=
  moveClause r 2554 (sparseMask 0x61f06d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq785 r) rfl
  let h1 := neg h (eq874 r) rfl
  r.q.asymm 5 10 h0 h1

theorem seed2555 (r : Model) : Yes (asgn r) (seeds 2555) :=
  moveClause r 2555 (sparseMask 0x13206d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq875 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.1

theorem seed2556 (r : Model) : Yes (asgn r) (seeds 2556) :=
  moveClause r 2556 (sparseMask 0x15806d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq875 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2

theorem seed2557 (r : Model) : Yes (asgn r) (seeds 2557) :=
  moveClause r 2557 (sparseMask 0x131015706d4) (by decide +kernel) fun h =>
  let h0 := pos h (eq875 r) rfl
  let h1 := neg h (eq154 r) rfl
  let h2 := neg h (eq173 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2558 (r : Model) : Yes (asgn r) (seeds 2558) :=
  moveClause r 2558 (sparseMask 0x13606d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq876 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.1

theorem seed2559 (r : Model) : Yes (asgn r) (seeds 2559) :=
  moveClause r 2559 (sparseMask 0x17e06d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq876 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2

theorem seed2560 (r : Model) : Yes (asgn r) (seeds 2560) :=
  moveClause r 2560 (sparseMask 0x135017d06d6) (by decide +kernel) fun h =>
  let h0 := pos h (eq876 r) rfl
  let h1 := neg h (eq156 r) rfl
  let h2 := neg h (eq192 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2561 (r : Model) : Yes (asgn r) (seeds 2561) :=
  moveClause r 2561 (sparseMask 0x13a06d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq877 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.1

theorem seed2562 (r : Model) : Yes (asgn r) (seeds 2562) :=
  moveClause r 2562 (sparseMask 0x19e06d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq877 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2

theorem seed2563 (r : Model) : Yes (asgn r) (seeds 2563) :=
  moveClause r 2563 (sparseMask 0x139019d06d8) (by decide +kernel) fun h =>
  let h0 := pos h (eq877 r) rfl
  let h1 := neg h (eq158 r) rfl
  let h2 := neg h (eq208 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2564 (r : Model) : Yes (asgn r) (seeds 2564) :=
  moveClause r 2564 (sparseMask 0x13e06d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq878 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.1

theorem seed2565 (r : Model) : Yes (asgn r) (seeds 2565) :=
  moveClause r 2565 (sparseMask 0x1b806d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq878 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2

theorem seed2566 (r : Model) : Yes (asgn r) (seeds 2566) :=
  moveClause r 2566 (sparseMask 0x13d01b706da) (by decide +kernel) fun h =>
  let h0 := pos h (eq878 r) rfl
  let h1 := neg h (eq160 r) rfl
  let h2 := neg h (eq221 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2567 (r : Model) : Yes (asgn r) (seeds 2567) :=
  moveClause r 2567 (sparseMask 0x6d906db) (by decide +kernel) fun h =>
  let h0 := neg h (eq879 r) rfl
  let h1 := neg h (eq878 r) rfl
  h0.1 h1

theorem seed2568 (r : Model) : Yes (asgn r) (seeds 2568) :=
  moveClause r 2568 (sparseMask 0x6d706db) (by decide +kernel) fun h =>
  let h0 := neg h (eq879 r) rfl
  let h1 := neg h (eq877 r) rfl
  h0.2.1 h1

theorem seed2569 (r : Model) : Yes (asgn r) (seeds 2569) :=
  moveClause r 2569 (sparseMask 0x6d506db) (by decide +kernel) fun h =>
  let h0 := neg h (eq879 r) rfl
  let h1 := neg h (eq876 r) rfl
  h0.2.2.1 h1

theorem seed2570 (r : Model) : Yes (asgn r) (seeds 2570) :=
  moveClause r 2570 (sparseMask 0x6d306db) (by decide +kernel) fun h =>
  let h0 := neg h (eq879 r) rfl
  let h1 := neg h (eq875 r) rfl
  h0.2.2.2 h1

theorem seed2571 (r : Model) : Yes (asgn r) (seeds 2571) :=
  moveClause r 2571 (sparseMask 0x6d406d606d806da06dc) (by decide +kernel) fun h =>
  let h0 := pos h (eq879 r) rfl
  let h1 := pos h (eq878 r) rfl
  let h2 := pos h (eq877 r) rfl
  let h3 := pos h (eq876 r) rfl
  let h4 := pos h (eq875 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed2572 (r : Model) : Yes (asgn r) (seeds 2572) :=
  moveClause r 2572 (sparseMask 0x61f06dc) (by decide +kernel) fun h =>
  let h0 := neg h (eq785 r) rfl
  let h1 := pos h (eq879 r) rfl
  h1 ⟨(fun x : q878 r => r.q.forward 5 10 9 h0 x.1 x.2),(fun x : q877 r => r.q.forward 5 10 8 h0 x.1 x.2),(fun x : q876 r => r.q.forward 5 10 7 h0 x.1 x.2),(fun x : q875 r => r.q.forward 5 10 6 h0 x.1 x.2)⟩

theorem seed2573 (r : Model) : Yes (asgn r) (seeds 2573) :=
  moveClause r 2573 (sparseMask 0x3a0147) (by decide +kernel) fun h =>
  let h0 := neg h (eq165 r) rfl
  let h1 := pos h (eq30 r) rfl
  h1 (swap r 6 0 (r.q.sub 6 0 h0))

theorem seed2574 (r : Model) : Yes (asgn r) (seeds 2574) :=
  moveClause r 2574 (sparseMask 0x3b0147) (by decide +kernel) fun h =>
  let h0 := neg h (eq165 r) rfl
  let h1 := neg h (eq31 r) rfl
  r.q.asymm 6 0 h0 h1

theorem seed2575 (r : Model) : Yes (asgn r) (seeds 2575) :=
  moveClause r 2575 0x100000000001000 (by decide +kernel) fun h =>
  let h0 := neg h (eq8 r) rfl
  let h1 := neg h (eq30 r) rfl
  r.q.gap 6 0 h0 (swap r 0 6 h1)

theorem seed2576 (r : Model) : Yes (asgn r) (seeds 2576) :=
  moveClause r 2576 (sparseMask 0x4406dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq880 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.1

theorem seed2577 (r : Model) : Yes (asgn r) (seeds 2577) :=
  moveClause r 2577 (sparseMask 0x15e06dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq880 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2

theorem seed2578 (r : Model) : Yes (asgn r) (seeds 2578) :=
  moveClause r 2578 (sparseMask 0x43015d06de) (by decide +kernel) fun h =>
  let h0 := pos h (eq880 r) rfl
  let h1 := neg h (eq35 r) rfl
  let h2 := neg h (eq176 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2579 (r : Model) : Yes (asgn r) (seeds 2579) :=
  moveClause r 2579 (sparseMask 0x4e06df) (by decide +kernel) fun h =>
  let h0 := neg h (eq881 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.1

theorem seed2580 (r : Model) : Yes (asgn r) (seeds 2580) :=
  moveClause r 2580 (sparseMask 0x16206df) (by decide +kernel) fun h =>
  let h0 := neg h (eq881 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2

theorem seed2581 (r : Model) : Yes (asgn r) (seeds 2581) :=
  moveClause r 2581 (sparseMask 0x4d016106e0) (by decide +kernel) fun h =>
  let h0 := pos h (eq881 r) rfl
  let h1 := neg h (eq40 r) rfl
  let h2 := neg h (eq178 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2582 (r : Model) : Yes (asgn r) (seeds 2582) :=
  moveClause r 2582 (sparseMask 0x5806e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq882 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.1

theorem seed2583 (r : Model) : Yes (asgn r) (seeds 2583) :=
  moveClause r 2583 (sparseMask 0x16606e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq882 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2

theorem seed2584 (r : Model) : Yes (asgn r) (seeds 2584) :=
  moveClause r 2584 (sparseMask 0x57016506e2) (by decide +kernel) fun h =>
  let h0 := pos h (eq882 r) rfl
  let h1 := neg h (eq45 r) rfl
  let h2 := neg h (eq180 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2585 (r : Model) : Yes (asgn r) (seeds 2585) :=
  moveClause r 2585 (sparseMask 0x6206e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq883 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.1

theorem seed2586 (r : Model) : Yes (asgn r) (seeds 2586) :=
  moveClause r 2586 (sparseMask 0x16a06e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq883 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2

theorem seed2587 (r : Model) : Yes (asgn r) (seeds 2587) :=
  moveClause r 2587 (sparseMask 0x61016906e4) (by decide +kernel) fun h =>
  let h0 := pos h (eq883 r) rfl
  let h1 := neg h (eq50 r) rfl
  let h2 := neg h (eq182 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2588 (r : Model) : Yes (asgn r) (seeds 2588) :=
  moveClause r 2588 (sparseMask 0x6e306e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq884 r) rfl
  let h1 := neg h (eq883 r) rfl
  h0.1 h1

theorem seed2589 (r : Model) : Yes (asgn r) (seeds 2589) :=
  moveClause r 2589 (sparseMask 0x6e106e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq884 r) rfl
  let h1 := neg h (eq882 r) rfl
  h0.2.1 h1

theorem seed2590 (r : Model) : Yes (asgn r) (seeds 2590) :=
  moveClause r 2590 (sparseMask 0x6df06e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq884 r) rfl
  let h1 := neg h (eq881 r) rfl
  h0.2.2.1 h1

theorem seed2591 (r : Model) : Yes (asgn r) (seeds 2591) :=
  moveClause r 2591 (sparseMask 0x6dd06e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq884 r) rfl
  let h1 := neg h (eq880 r) rfl
  h0.2.2.2 h1

theorem seed2592 (r : Model) : Yes (asgn r) (seeds 2592) :=
  moveClause r 2592 (sparseMask 0x6de06e006e206e406e6) (by decide +kernel) fun h =>
  let h0 := pos h (eq884 r) rfl
  let h1 := pos h (eq883 r) rfl
  let h2 := pos h (eq882 r) rfl
  let h3 := pos h (eq881 r) rfl
  let h4 := pos h (eq880 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed2593 (r : Model) : Yes (asgn r) (seeds 2593) :=
  moveClause r 2593 (sparseMask 0x14706e6) (by decide +kernel) fun h =>
  let h0 := neg h (eq165 r) rfl
  let h1 := pos h (eq884 r) rfl
  h1 ⟨(fun x : q883 r => r.q.forward 6 0 10 h0 x.2 (swap r 0 10 x.1)),(fun x : q882 r => r.q.forward 6 0 9 h0 x.2 (swap r 0 9 x.1)),(fun x : q881 r => r.q.forward 6 0 8 h0 x.2 (swap r 0 8 x.1)),(fun x : q880 r => r.q.forward 6 0 7 h0 x.2 (swap r 0 7 x.1))⟩

theorem seed2594 (r : Model) : Yes (asgn r) (seeds 2594) :=
  moveClause r 2594 (sparseMask 0x68706e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq885 r) rfl
  let h1 := neg h (eq837 r) rfl
  h0.1 h1

theorem seed2595 (r : Model) : Yes (asgn r) (seeds 2595) :=
  moveClause r 2595 (sparseMask 0x11c06e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq885 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2

theorem seed2596 (r : Model) : Yes (asgn r) (seeds 2596) :=
  moveClause r 2596 (sparseMask 0x11b068806e8) (by decide +kernel) fun h =>
  let h0 := pos h (eq885 r) rfl
  let h1 := pos h (eq837 r) rfl
  let h2 := neg h (eq143 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2597 (r : Model) : Yes (asgn r) (seeds 2597) :=
  moveClause r 2597 (sparseMask 0x806e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq886 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.1

theorem seed2598 (r : Model) : Yes (asgn r) (seeds 2598) :=
  moveClause r 2598 (sparseMask 0x6eb06ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq888 r) rfl
  let h1 := neg h (eq887 r) rfl
  h0.1 h1

theorem seed2599 (r : Model) : Yes (asgn r) (seeds 2599) :=
  moveClause r 2599 (sparseMask 0x14c06ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq888 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2

theorem seed2600 (r : Model) : Yes (asgn r) (seeds 2600) :=
  moveClause r 2600 (sparseMask 0x14b06ec06ee) (by decide +kernel) fun h =>
  let h0 := pos h (eq888 r) rfl
  let h1 := pos h (eq887 r) rfl
  let h2 := neg h (eq167 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2601 (r : Model) : Yes (asgn r) (seeds 2601) :=
  moveClause r 2601 (sparseMask 0x1406ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq889 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.1

theorem seed2602 (r : Model) : Yes (asgn r) (seeds 2602) :=
  moveClause r 2602 (sparseMask 0x6ee06ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq889 r) rfl
  let h1 := pos h (eq888 r) rfl
  h1 h0.2

theorem seed2603 (r : Model) : Yes (asgn r) (seeds 2603) :=
  moveClause r 2603 (sparseMask 0x1306ed06f0) (by decide +kernel) fun h =>
  let h0 := pos h (eq889 r) rfl
  let h1 := neg h (eq11 r) rfl
  let h2 := neg h (eq888 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2604 (r : Model) : Yes (asgn r) (seeds 2604) :=
  moveClause r 2604 (sparseMask 0x6f106f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq891 r) rfl
  let h1 := neg h (eq890 r) rfl
  h0.1 h1

theorem seed2605 (r : Model) : Yes (asgn r) (seeds 2605) :=
  moveClause r 2605 (sparseMask 0x15006f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq891 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2

theorem seed2606 (r : Model) : Yes (asgn r) (seeds 2606) :=
  moveClause r 2606 (sparseMask 0x14f06f206f4) (by decide +kernel) fun h =>
  let h0 := pos h (eq891 r) rfl
  let h1 := pos h (eq890 r) rfl
  let h2 := neg h (eq169 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2607 (r : Model) : Yes (asgn r) (seeds 2607) :=
  moveClause r 2607 (sparseMask 0x1a06f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq892 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.1

theorem seed2608 (r : Model) : Yes (asgn r) (seeds 2608) :=
  moveClause r 2608 (sparseMask 0x6f406f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq892 r) rfl
  let h1 := pos h (eq891 r) rfl
  h1 h0.2

theorem seed2609 (r : Model) : Yes (asgn r) (seeds 2609) :=
  moveClause r 2609 (sparseMask 0x1906f306f6) (by decide +kernel) fun h =>
  let h0 := pos h (eq892 r) rfl
  let h1 := neg h (eq14 r) rfl
  let h2 := neg h (eq891 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2610 (r : Model) : Yes (asgn r) (seeds 2610) :=
  moveClause r 2610 (sparseMask 0x6f706f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq894 r) rfl
  let h1 := neg h (eq893 r) rfl
  h0.1 h1

theorem seed2611 (r : Model) : Yes (asgn r) (seeds 2611) :=
  moveClause r 2611 (sparseMask 0x15406f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq894 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2

theorem seed2612 (r : Model) : Yes (asgn r) (seeds 2612) :=
  moveClause r 2612 (sparseMask 0x15306f806fa) (by decide +kernel) fun h =>
  let h0 := pos h (eq894 r) rfl
  let h1 := pos h (eq893 r) rfl
  let h2 := neg h (eq171 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2613 (r : Model) : Yes (asgn r) (seeds 2613) :=
  moveClause r 2613 (sparseMask 0x2006fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq895 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.1

theorem seed2614 (r : Model) : Yes (asgn r) (seeds 2614) :=
  moveClause r 2614 (sparseMask 0x6fa06fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq895 r) rfl
  let h1 := pos h (eq894 r) rfl
  h1 h0.2

theorem seed2615 (r : Model) : Yes (asgn r) (seeds 2615) :=
  moveClause r 2615 (sparseMask 0x1f06f906fc) (by decide +kernel) fun h =>
  let h0 := pos h (eq895 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq894 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2616 (r : Model) : Yes (asgn r) (seeds 2616) :=
  moveClause r 2616 (sparseMask 0x6fd06ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq897 r) rfl
  let h1 := neg h (eq896 r) rfl
  h0.1 h1

theorem seed2617 (r : Model) : Yes (asgn r) (seeds 2617) :=
  moveClause r 2617 (sparseMask 0x15806ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq897 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2

theorem seed2618 (r : Model) : Yes (asgn r) (seeds 2618) :=
  moveClause r 2618 (sparseMask 0x15706fe0700) (by decide +kernel) fun h =>
  let h0 := pos h (eq897 r) rfl
  let h1 := pos h (eq896 r) rfl
  let h2 := neg h (eq173 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2619 (r : Model) : Yes (asgn r) (seeds 2619) :=
  moveClause r 2619 (sparseMask 0x260701) (by decide +kernel) fun h =>
  let h0 := neg h (eq898 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.1

theorem seed2620 (r : Model) : Yes (asgn r) (seeds 2620) :=
  moveClause r 2620 (sparseMask 0x7000701) (by decide +kernel) fun h =>
  let h0 := neg h (eq898 r) rfl
  let h1 := pos h (eq897 r) rfl
  h1 h0.2

theorem seed2621 (r : Model) : Yes (asgn r) (seeds 2621) :=
  moveClause r 2621 (sparseMask 0x2506ff0702) (by decide +kernel) fun h =>
  let h0 := pos h (eq898 r) rfl
  let h1 := neg h (eq20 r) rfl
  let h2 := neg h (eq897 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2622 (r : Model) : Yes (asgn r) (seeds 2622) :=
  moveClause r 2622 (sparseMask 0x7010703) (by decide +kernel) fun h =>
  let h0 := neg h (eq899 r) rfl
  let h1 := neg h (eq898 r) rfl
  h0.1 h1

theorem seed2623 (r : Model) : Yes (asgn r) (seeds 2623) :=
  moveClause r 2623 (sparseMask 0x6fb0703) (by decide +kernel) fun h =>
  let h0 := neg h (eq899 r) rfl
  let h1 := neg h (eq895 r) rfl
  h0.2.1 h1

theorem seed2624 (r : Model) : Yes (asgn r) (seeds 2624) :=
  moveClause r 2624 (sparseMask 0x6f50703) (by decide +kernel) fun h =>
  let h0 := neg h (eq899 r) rfl
  let h1 := neg h (eq892 r) rfl
  h0.2.2.1 h1

theorem seed2625 (r : Model) : Yes (asgn r) (seeds 2625) :=
  moveClause r 2625 (sparseMask 0x6ef0703) (by decide +kernel) fun h =>
  let h0 := neg h (eq899 r) rfl
  let h1 := neg h (eq889 r) rfl
  h0.2.2.2.1 h1

theorem seed2626 (r : Model) : Yes (asgn r) (seeds 2626) :=
  moveClause r 2626 (sparseMask 0x6ea06f006f606fc07020704) (by decide +kernel) fun h =>
  let h0 := pos h (eq899 r) rfl
  let h1 := pos h (eq898 r) rfl
  let h2 := pos h (eq895 r) rfl
  let h3 := pos h (eq892 r) rfl
  let h4 := pos h (eq889 r) rfl
  let h5 := pos h (eq886 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed2627 (r : Model) : Yes (asgn r) (seeds 2627) :=
  moveClause r 2627 (sparseMask 0x1470704) (by decide +kernel) fun h =>
  let h0 := neg h (eq165 r) rfl
  let h1 := pos h (eq899 r) rfl
  h1 ⟨(fun x : q898 r => r.q.back 6 0 10 h0 x.1 ⟨(swap r 6 10 x.2.2),x.2.1⟩),(fun x : q895 r => r.q.back 6 0 9 h0 x.1 ⟨(swap r 6 9 x.2.2),x.2.1⟩),(fun x : q892 r => r.q.back 6 0 8 h0 x.1 ⟨(swap r 6 8 x.2.2),x.2.1⟩),(fun x : q889 r => r.q.back 6 0 7 h0 x.1 ⟨(swap r 6 7 x.2.2),x.2.1⟩),(fun x : q886 r => r.q.back 6 0 5 h0 x.1 ⟨x.2.2,x.2.1⟩)⟩

theorem seed2628 (r : Model) : Yes (asgn r) (seeds 2628) :=
  moveClause r 2628 (sparseMask 0x100283) (by decide +kernel) fun h =>
  let h0 := neg h (eq323 r) rfl
  let h1 := pos h (eq9 r) rfl
  h1 (swap r 6 1 (r.q.sub 6 1 h0))

theorem seed2629 (r : Model) : Yes (asgn r) (seeds 2629) :=
  moveClause r 2629 (sparseMask 0x1e30283) (by decide +kernel) fun h =>
  let h0 := neg h (eq323 r) rfl
  let h1 := neg h (eq243 r) rfl
  r.q.asymm 6 1 h0 h1

theorem seed2630 (r : Model) : Yes (asgn r) (seeds 2630) :=
  moveClause r 2630 0x40000000004000 (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq9 r) rfl
  r.q.gap 6 1 h0 (swap r 1 6 h1)

theorem seed2631 (r : Model) : Yes (asgn r) (seeds 2631) :=
  moveClause r 2631 (sparseMask 0x160705) (by decide +kernel) fun h =>
  let h0 := neg h (eq900 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.1

theorem seed2632 (r : Model) : Yes (asgn r) (seeds 2632) :=
  moveClause r 2632 (sparseMask 0x15e0705) (by decide +kernel) fun h =>
  let h0 := neg h (eq900 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2

theorem seed2633 (r : Model) : Yes (asgn r) (seeds 2633) :=
  moveClause r 2633 (sparseMask 0x15015d0706) (by decide +kernel) fun h =>
  let h0 := pos h (eq900 r) rfl
  let h1 := neg h (eq12 r) rfl
  let h2 := neg h (eq176 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2634 (r : Model) : Yes (asgn r) (seeds 2634) :=
  moveClause r 2634 (sparseMask 0x1c0707) (by decide +kernel) fun h =>
  let h0 := neg h (eq901 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.1

theorem seed2635 (r : Model) : Yes (asgn r) (seeds 2635) :=
  moveClause r 2635 (sparseMask 0x1620707) (by decide +kernel) fun h =>
  let h0 := neg h (eq901 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2

theorem seed2636 (r : Model) : Yes (asgn r) (seeds 2636) :=
  moveClause r 2636 (sparseMask 0x1b01610708) (by decide +kernel) fun h =>
  let h0 := pos h (eq901 r) rfl
  let h1 := neg h (eq15 r) rfl
  let h2 := neg h (eq178 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2637 (r : Model) : Yes (asgn r) (seeds 2637) :=
  moveClause r 2637 (sparseMask 0x220709) (by decide +kernel) fun h =>
  let h0 := neg h (eq902 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.1

theorem seed2638 (r : Model) : Yes (asgn r) (seeds 2638) :=
  moveClause r 2638 (sparseMask 0x1660709) (by decide +kernel) fun h =>
  let h0 := neg h (eq902 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2

theorem seed2639 (r : Model) : Yes (asgn r) (seeds 2639) :=
  moveClause r 2639 (sparseMask 0x210165070a) (by decide +kernel) fun h =>
  let h0 := pos h (eq902 r) rfl
  let h1 := neg h (eq18 r) rfl
  let h2 := neg h (eq180 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2640 (r : Model) : Yes (asgn r) (seeds 2640) :=
  moveClause r 2640 (sparseMask 0x28070b) (by decide +kernel) fun h =>
  let h0 := neg h (eq903 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.1

theorem seed2641 (r : Model) : Yes (asgn r) (seeds 2641) :=
  moveClause r 2641 (sparseMask 0x16a070b) (by decide +kernel) fun h =>
  let h0 := neg h (eq903 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2

theorem seed2642 (r : Model) : Yes (asgn r) (seeds 2642) :=
  moveClause r 2642 (sparseMask 0x270169070c) (by decide +kernel) fun h =>
  let h0 := pos h (eq903 r) rfl
  let h1 := neg h (eq21 r) rfl
  let h2 := neg h (eq182 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2643 (r : Model) : Yes (asgn r) (seeds 2643) :=
  moveClause r 2643 (sparseMask 0x70b070d) (by decide +kernel) fun h =>
  let h0 := neg h (eq904 r) rfl
  let h1 := neg h (eq903 r) rfl
  h0.1 h1

theorem seed2644 (r : Model) : Yes (asgn r) (seeds 2644) :=
  moveClause r 2644 (sparseMask 0x709070d) (by decide +kernel) fun h =>
  let h0 := neg h (eq904 r) rfl
  let h1 := neg h (eq902 r) rfl
  h0.2.1 h1

theorem seed2645 (r : Model) : Yes (asgn r) (seeds 2645) :=
  moveClause r 2645 (sparseMask 0x707070d) (by decide +kernel) fun h =>
  let h0 := neg h (eq904 r) rfl
  let h1 := neg h (eq901 r) rfl
  h0.2.2.1 h1

theorem seed2646 (r : Model) : Yes (asgn r) (seeds 2646) :=
  moveClause r 2646 (sparseMask 0x705070d) (by decide +kernel) fun h =>
  let h0 := neg h (eq904 r) rfl
  let h1 := neg h (eq900 r) rfl
  h0.2.2.2 h1

theorem seed2647 (r : Model) : Yes (asgn r) (seeds 2647) :=
  moveClause r 2647 (sparseMask 0x7060708070a070c070e) (by decide +kernel) fun h =>
  let h0 := pos h (eq904 r) rfl
  let h1 := pos h (eq903 r) rfl
  let h2 := pos h (eq902 r) rfl
  let h3 := pos h (eq901 r) rfl
  let h4 := pos h (eq900 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed2648 (r : Model) : Yes (asgn r) (seeds 2648) :=
  moveClause r 2648 (sparseMask 0x283070e) (by decide +kernel) fun h =>
  let h0 := neg h (eq323 r) rfl
  let h1 := pos h (eq904 r) rfl
  h1 ⟨(fun x : q903 r => r.q.forward 6 1 10 h0 x.2 (swap r 1 10 x.1)),(fun x : q902 r => r.q.forward 6 1 9 h0 x.2 (swap r 1 9 x.1)),(fun x : q901 r => r.q.forward 6 1 8 h0 x.2 (swap r 1 8 x.1)),(fun x : q900 r => r.q.forward 6 1 7 h0 x.2 (swap r 1 7 x.1))⟩

theorem seed2649 (r : Model) : Yes (asgn r) (seeds 2649) :=
  moveClause r 2649 (sparseMask 0x2e070f) (by decide +kernel) fun h =>
  let h0 := neg h (eq905 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.1

theorem seed2650 (r : Model) : Yes (asgn r) (seeds 2650) :=
  moveClause r 2650 (sparseMask 0x6e8070f) (by decide +kernel) fun h =>
  let h0 := neg h (eq905 r) rfl
  let h1 := pos h (eq885 r) rfl
  h1 h0.2

theorem seed2651 (r : Model) : Yes (asgn r) (seeds 2651) :=
  moveClause r 2651 (sparseMask 0x420711) (by decide +kernel) fun h =>
  let h0 := neg h (eq906 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.1

theorem seed2652 (r : Model) : Yes (asgn r) (seeds 2652) :=
  moveClause r 2652 (sparseMask 0x6ee0711) (by decide +kernel) fun h =>
  let h0 := neg h (eq906 r) rfl
  let h1 := pos h (eq888 r) rfl
  h1 h0.2

theorem seed2653 (r : Model) : Yes (asgn r) (seeds 2653) :=
  moveClause r 2653 (sparseMask 0x4106ed0712) (by decide +kernel) fun h =>
  let h0 := pos h (eq906 r) rfl
  let h1 := neg h (eq34 r) rfl
  let h2 := neg h (eq888 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2654 (r : Model) : Yes (asgn r) (seeds 2654) :=
  moveClause r 2654 (sparseMask 0x4c0713) (by decide +kernel) fun h =>
  let h0 := neg h (eq907 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.1

theorem seed2655 (r : Model) : Yes (asgn r) (seeds 2655) :=
  moveClause r 2655 (sparseMask 0x6f40713) (by decide +kernel) fun h =>
  let h0 := neg h (eq907 r) rfl
  let h1 := pos h (eq891 r) rfl
  h1 h0.2

theorem seed2656 (r : Model) : Yes (asgn r) (seeds 2656) :=
  moveClause r 2656 (sparseMask 0x4b06f30714) (by decide +kernel) fun h =>
  let h0 := pos h (eq907 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq891 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2657 (r : Model) : Yes (asgn r) (seeds 2657) :=
  moveClause r 2657 (sparseMask 0x560715) (by decide +kernel) fun h =>
  let h0 := neg h (eq908 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.1

theorem seed2658 (r : Model) : Yes (asgn r) (seeds 2658) :=
  moveClause r 2658 (sparseMask 0x6fa0715) (by decide +kernel) fun h =>
  let h0 := neg h (eq908 r) rfl
  let h1 := pos h (eq894 r) rfl
  h1 h0.2

theorem seed2659 (r : Model) : Yes (asgn r) (seeds 2659) :=
  moveClause r 2659 (sparseMask 0x5506f90716) (by decide +kernel) fun h =>
  let h0 := pos h (eq908 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq894 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2660 (r : Model) : Yes (asgn r) (seeds 2660) :=
  moveClause r 2660 (sparseMask 0x600717) (by decide +kernel) fun h =>
  let h0 := neg h (eq909 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.1

theorem seed2661 (r : Model) : Yes (asgn r) (seeds 2661) :=
  moveClause r 2661 (sparseMask 0x7000717) (by decide +kernel) fun h =>
  let h0 := neg h (eq909 r) rfl
  let h1 := pos h (eq897 r) rfl
  h1 h0.2

theorem seed2662 (r : Model) : Yes (asgn r) (seeds 2662) :=
  moveClause r 2662 (sparseMask 0x5f06ff0718) (by decide +kernel) fun h =>
  let h0 := pos h (eq909 r) rfl
  let h1 := neg h (eq49 r) rfl
  let h2 := neg h (eq897 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2663 (r : Model) : Yes (asgn r) (seeds 2663) :=
  moveClause r 2663 (sparseMask 0x7170719) (by decide +kernel) fun h =>
  let h0 := neg h (eq910 r) rfl
  let h1 := neg h (eq909 r) rfl
  h0.1 h1

theorem seed2664 (r : Model) : Yes (asgn r) (seeds 2664) :=
  moveClause r 2664 (sparseMask 0x7150719) (by decide +kernel) fun h =>
  let h0 := neg h (eq910 r) rfl
  let h1 := neg h (eq908 r) rfl
  h0.2.1 h1

theorem seed2665 (r : Model) : Yes (asgn r) (seeds 2665) :=
  moveClause r 2665 (sparseMask 0x7130719) (by decide +kernel) fun h =>
  let h0 := neg h (eq910 r) rfl
  let h1 := neg h (eq907 r) rfl
  h0.2.2.1 h1

theorem seed2666 (r : Model) : Yes (asgn r) (seeds 2666) :=
  moveClause r 2666 (sparseMask 0x7110719) (by decide +kernel) fun h =>
  let h0 := neg h (eq910 r) rfl
  let h1 := neg h (eq906 r) rfl
  h0.2.2.2.1 h1

theorem seed2667 (r : Model) : Yes (asgn r) (seeds 2667) :=
  moveClause r 2667 (sparseMask 0x7100712071407160718071a) (by decide +kernel) fun h =>
  let h0 := pos h (eq910 r) rfl
  let h1 := pos h (eq909 r) rfl
  let h2 := pos h (eq908 r) rfl
  let h3 := pos h (eq907 r) rfl
  let h4 := pos h (eq906 r) rfl
  let h5 := pos h (eq905 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed2668 (r : Model) : Yes (asgn r) (seeds 2668) :=
  moveClause r 2668 (sparseMask 0x283071a) (by decide +kernel) fun h =>
  let h0 := neg h (eq323 r) rfl
  let h1 := pos h (eq910 r) rfl
  h1 ⟨(fun x : q909 r => r.q.back 6 1 10 h0 x.1 ⟨(swap r 6 10 x.2.2),x.2.1⟩),(fun x : q908 r => r.q.back 6 1 9 h0 x.1 ⟨(swap r 6 9 x.2.2),x.2.1⟩),(fun x : q907 r => r.q.back 6 1 8 h0 x.1 ⟨(swap r 6 8 x.2.2),x.2.1⟩),(fun x : q906 r => r.q.back 6 1 7 h0 x.1 ⟨(swap r 6 7 x.2.2),x.2.1⟩),(fun x : q905 r => r.q.back 6 1 5 h0 x.1 ⟨x.2.2,x.2.1⟩)⟩

theorem seed2669 (r : Model) : Yes (asgn r) (seeds 2669) :=
  moveClause r 2669 (sparseMask 0x760391) (by decide +kernel) fun h =>
  let h0 := neg h (eq458 r) rfl
  let h1 := pos h (eq60 r) rfl
  h1 (swap r 6 2 (r.q.sub 6 2 h0))

theorem seed2670 (r : Model) : Yes (asgn r) (seeds 2670) :=
  moveClause r 2670 (sparseMask 0x2f70391) (by decide +kernel) fun h =>
  let h0 := neg h (eq458 r) rfl
  let h1 := neg h (eq381 r) rfl
  r.q.asymm 6 2 h0 h1

theorem seed2671 (r : Model) : Yes (asgn r) (seeds 2671) :=
  moveClause r 2671 (sparseMask 0x75008f) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq60 r) rfl
  r.q.gap 6 2 h0 (swap r 2 6 h1)

theorem seed2672 (r : Model) : Yes (asgn r) (seeds 2672) :=
  moveClause r 2672 (sparseMask 0x7a071b) (by decide +kernel) fun h =>
  let h0 := neg h (eq911 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.1

theorem seed2673 (r : Model) : Yes (asgn r) (seeds 2673) :=
  moveClause r 2673 (sparseMask 0x15e071b) (by decide +kernel) fun h =>
  let h0 := neg h (eq911 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2

theorem seed2674 (r : Model) : Yes (asgn r) (seeds 2674) :=
  moveClause r 2674 (sparseMask 0x79015d071c) (by decide +kernel) fun h =>
  let h0 := pos h (eq911 r) rfl
  let h1 := neg h (eq62 r) rfl
  let h2 := neg h (eq176 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2675 (r : Model) : Yes (asgn r) (seeds 2675) :=
  moveClause r 2675 (sparseMask 0x7e071d) (by decide +kernel) fun h =>
  let h0 := neg h (eq912 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.1

theorem seed2676 (r : Model) : Yes (asgn r) (seeds 2676) :=
  moveClause r 2676 (sparseMask 0x162071d) (by decide +kernel) fun h =>
  let h0 := neg h (eq912 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2

theorem seed2677 (r : Model) : Yes (asgn r) (seeds 2677) :=
  moveClause r 2677 (sparseMask 0x7d0161071e) (by decide +kernel) fun h =>
  let h0 := pos h (eq912 r) rfl
  let h1 := neg h (eq64 r) rfl
  let h2 := neg h (eq178 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2678 (r : Model) : Yes (asgn r) (seeds 2678) :=
  moveClause r 2678 (sparseMask 0x82071f) (by decide +kernel) fun h =>
  let h0 := neg h (eq913 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.1

theorem seed2679 (r : Model) : Yes (asgn r) (seeds 2679) :=
  moveClause r 2679 (sparseMask 0x166071f) (by decide +kernel) fun h =>
  let h0 := neg h (eq913 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2

theorem seed2680 (r : Model) : Yes (asgn r) (seeds 2680) :=
  moveClause r 2680 (sparseMask 0x8101650720) (by decide +kernel) fun h =>
  let h0 := pos h (eq913 r) rfl
  let h1 := neg h (eq66 r) rfl
  let h2 := neg h (eq180 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2681 (r : Model) : Yes (asgn r) (seeds 2681) :=
  moveClause r 2681 (sparseMask 0x860721) (by decide +kernel) fun h =>
  let h0 := neg h (eq914 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.1

theorem seed2682 (r : Model) : Yes (asgn r) (seeds 2682) :=
  moveClause r 2682 (sparseMask 0x16a0721) (by decide +kernel) fun h =>
  let h0 := neg h (eq914 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2

theorem seed2683 (r : Model) : Yes (asgn r) (seeds 2683) :=
  moveClause r 2683 (sparseMask 0x8501690722) (by decide +kernel) fun h =>
  let h0 := pos h (eq914 r) rfl
  let h1 := neg h (eq68 r) rfl
  let h2 := neg h (eq182 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2684 (r : Model) : Yes (asgn r) (seeds 2684) :=
  moveClause r 2684 (sparseMask 0x7210723) (by decide +kernel) fun h =>
  let h0 := neg h (eq915 r) rfl
  let h1 := neg h (eq914 r) rfl
  h0.1 h1

theorem seed2685 (r : Model) : Yes (asgn r) (seeds 2685) :=
  moveClause r 2685 (sparseMask 0x71f0723) (by decide +kernel) fun h =>
  let h0 := neg h (eq915 r) rfl
  let h1 := neg h (eq913 r) rfl
  h0.2.1 h1

theorem seed2686 (r : Model) : Yes (asgn r) (seeds 2686) :=
  moveClause r 2686 (sparseMask 0x71d0723) (by decide +kernel) fun h =>
  let h0 := neg h (eq915 r) rfl
  let h1 := neg h (eq912 r) rfl
  h0.2.2.1 h1

theorem seed2687 (r : Model) : Yes (asgn r) (seeds 2687) :=
  moveClause r 2687 (sparseMask 0x71b0723) (by decide +kernel) fun h =>
  let h0 := neg h (eq915 r) rfl
  let h1 := neg h (eq911 r) rfl
  h0.2.2.2 h1

theorem seed2688 (r : Model) : Yes (asgn r) (seeds 2688) :=
  moveClause r 2688 (sparseMask 0x71c071e072007220724) (by decide +kernel) fun h =>
  let h0 := pos h (eq915 r) rfl
  let h1 := pos h (eq914 r) rfl
  let h2 := pos h (eq913 r) rfl
  let h3 := pos h (eq912 r) rfl
  let h4 := pos h (eq911 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed2689 (r : Model) : Yes (asgn r) (seeds 2689) :=
  moveClause r 2689 (sparseMask 0x3910724) (by decide +kernel) fun h =>
  let h0 := neg h (eq458 r) rfl
  let h1 := pos h (eq915 r) rfl
  h1 ⟨(fun x : q914 r => r.q.forward 6 2 10 h0 x.2 (swap r 2 10 x.1)),(fun x : q913 r => r.q.forward 6 2 9 h0 x.2 (swap r 2 9 x.1)),(fun x : q912 r => r.q.forward 6 2 8 h0 x.2 (swap r 2 8 x.1)),(fun x : q911 r => r.q.forward 6 2 7 h0 x.2 (swap r 2 7 x.1))⟩

theorem seed2690 (r : Model) : Yes (asgn r) (seeds 2690) :=
  moveClause r 2690 (sparseMask 0x8c0725) (by decide +kernel) fun h =>
  let h0 := neg h (eq916 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.1

theorem seed2691 (r : Model) : Yes (asgn r) (seeds 2691) :=
  moveClause r 2691 (sparseMask 0x6e80725) (by decide +kernel) fun h =>
  let h0 := neg h (eq916 r) rfl
  let h1 := pos h (eq885 r) rfl
  h1 h0.2

theorem seed2692 (r : Model) : Yes (asgn r) (seeds 2692) :=
  moveClause r 2692 (sparseMask 0x8b06e70726) (by decide +kernel) fun h =>
  let h0 := pos h (eq916 r) rfl
  let h1 := neg h (eq71 r) rfl
  let h2 := neg h (eq885 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2693 (r : Model) : Yes (asgn r) (seeds 2693) :=
  moveClause r 2693 (sparseMask 0x940727) (by decide +kernel) fun h =>
  let h0 := neg h (eq917 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.1

theorem seed2694 (r : Model) : Yes (asgn r) (seeds 2694) :=
  moveClause r 2694 (sparseMask 0x6ee0727) (by decide +kernel) fun h =>
  let h0 := neg h (eq917 r) rfl
  let h1 := pos h (eq888 r) rfl
  h1 h0.2

theorem seed2695 (r : Model) : Yes (asgn r) (seeds 2695) :=
  moveClause r 2695 (sparseMask 0x9306ed0728) (by decide +kernel) fun h =>
  let h0 := pos h (eq917 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq888 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2696 (r : Model) : Yes (asgn r) (seeds 2696) :=
  moveClause r 2696 (sparseMask 0x980729) (by decide +kernel) fun h =>
  let h0 := neg h (eq918 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.1

theorem seed2697 (r : Model) : Yes (asgn r) (seeds 2697) :=
  moveClause r 2697 (sparseMask 0x6f40729) (by decide +kernel) fun h =>
  let h0 := neg h (eq918 r) rfl
  let h1 := pos h (eq891 r) rfl
  h1 h0.2

theorem seed2698 (r : Model) : Yes (asgn r) (seeds 2698) :=
  moveClause r 2698 (sparseMask 0x9706f3072a) (by decide +kernel) fun h =>
  let h0 := pos h (eq918 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq891 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2699 (r : Model) : Yes (asgn r) (seeds 2699) :=
  moveClause r 2699 (sparseMask 0x9c072b) (by decide +kernel) fun h =>
  let h0 := neg h (eq919 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.1

end ElevenFiveSAT
