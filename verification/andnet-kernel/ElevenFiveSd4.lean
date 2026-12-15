import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed720 (r : Model) : Yes (asgn r) (seeds 720) :=
  moveClause r 720 (sparseMask 0x1e9029b) (by decide +kernel) fun h =>
  let h0 := neg h (eq246 r) rfl
  let h1 := neg h (eq335 r) rfl
  r.q.asymm 1 7 h0 h1

theorem seed721 (r : Model) : Yes (asgn r) (seeds 721) :=
  moveClause r 721 (sparseMask 0x2e029d) (by decide +kernel) fun h =>
  let h0 := neg h (eq336 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.1

theorem seed722 (r : Model) : Yes (asgn r) (seeds 722) :=
  moveClause r 722 (sparseMask 0x38029f) (by decide +kernel) fun h =>
  let h0 := neg h (eq337 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.1

theorem seed723 (r : Model) : Yes (asgn r) (seeds 723) :=
  moveClause r 723 (sparseMask 0x37014b02a0) (by decide +kernel) fun h =>
  let h0 := pos h (eq337 r) rfl
  let h1 := neg h (eq29 r) rfl
  let h2 := neg h (eq167 r) rfl
  h0 ⟨h1,h2⟩

theorem seed724 (r : Model) : Yes (asgn r) (seeds 724) :=
  moveClause r 724 (sparseMask 0x4c02a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq338 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.1

theorem seed725 (r : Model) : Yes (asgn r) (seeds 725) :=
  moveClause r 725 (sparseMask 0x17602a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq338 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2

theorem seed726 (r : Model) : Yes (asgn r) (seeds 726) :=
  moveClause r 726 (sparseMask 0x4b017502a2) (by decide +kernel) fun h =>
  let h0 := pos h (eq338 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq188 r) rfl
  h0 ⟨h1,h2⟩

theorem seed727 (r : Model) : Yes (asgn r) (seeds 727) :=
  moveClause r 727 (sparseMask 0x5602a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq339 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.1

theorem seed728 (r : Model) : Yes (asgn r) (seeds 728) :=
  moveClause r 728 (sparseMask 0x17a02a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq339 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2

theorem seed729 (r : Model) : Yes (asgn r) (seeds 729) :=
  moveClause r 729 (sparseMask 0x55017902a4) (by decide +kernel) fun h =>
  let h0 := pos h (eq339 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq190 r) rfl
  h0 ⟨h1,h2⟩

theorem seed730 (r : Model) : Yes (asgn r) (seeds 730) :=
  moveClause r 730 (sparseMask 0x6002a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq340 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.1

theorem seed731 (r : Model) : Yes (asgn r) (seeds 731) :=
  moveClause r 731 (sparseMask 0x17e02a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq340 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2

theorem seed732 (r : Model) : Yes (asgn r) (seeds 732) :=
  moveClause r 732 (sparseMask 0x5f017d02a6) (by decide +kernel) fun h =>
  let h0 := pos h (eq340 r) rfl
  let h1 := neg h (eq49 r) rfl
  let h2 := neg h (eq192 r) rfl
  h0 ⟨h1,h2⟩

theorem seed733 (r : Model) : Yes (asgn r) (seeds 733) :=
  moveClause r 733 (sparseMask 0x2a502a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq341 r) rfl
  let h1 := neg h (eq340 r) rfl
  h0.1 h1

theorem seed734 (r : Model) : Yes (asgn r) (seeds 734) :=
  moveClause r 734 (sparseMask 0x2a302a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq341 r) rfl
  let h1 := neg h (eq339 r) rfl
  h0.2.1 h1

theorem seed735 (r : Model) : Yes (asgn r) (seeds 735) :=
  moveClause r 735 (sparseMask 0x2a102a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq341 r) rfl
  let h1 := neg h (eq338 r) rfl
  h0.2.2.1 h1

theorem seed736 (r : Model) : Yes (asgn r) (seeds 736) :=
  moveClause r 736 (sparseMask 0x29f02a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq341 r) rfl
  let h1 := neg h (eq337 r) rfl
  h0.2.2.2.1 h1

theorem seed737 (r : Model) : Yes (asgn r) (seeds 737) :=
  moveClause r 737 (sparseMask 0x29e02a002a202a402a602a8) (by decide +kernel) fun h =>
  let h0 := pos h (eq341 r) rfl
  let h1 := pos h (eq340 r) rfl
  let h2 := pos h (eq339 r) rfl
  let h3 := pos h (eq338 r) rfl
  let h4 := pos h (eq337 r) rfl
  let h5 := pos h (eq336 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed738 (r : Model) : Yes (asgn r) (seeds 738) :=
  moveClause r 738 (sparseMask 0x1e902a8) (by decide +kernel) fun h =>
  let h0 := neg h (eq246 r) rfl
  let h1 := pos h (eq341 r) rfl
  h1 ⟨(fun x : q340 r => r.q.forward 1 7 10 h0 x.1 (swap r 7 10 x.2)),(fun x : q339 r => r.q.forward 1 7 9 h0 x.1 (swap r 7 9 x.2)),(fun x : q338 r => r.q.forward 1 7 8 h0 x.1 (swap r 7 8 x.2)),(fun x : q337 r => r.q.forward 1 7 6 h0 x.1 x.2),(fun x : q336 r => r.q.forward 1 7 5 h0 x.1 x.2)⟩

theorem seed739 (r : Model) : Yes (asgn r) (seeds 739) :=
  moveClause r 739 (sparseMask 0x18402a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq342 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.1

theorem seed740 (r : Model) : Yes (asgn r) (seeds 740) :=
  moveClause r 740 (sparseMask 0x1f202a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq342 r) rfl
  let h1 := pos h (eq250 r) rfl
  h1 h0.2

theorem seed741 (r : Model) : Yes (asgn r) (seeds 741) :=
  moveClause r 741 (sparseMask 0x18301f102aa) (by decide +kernel) fun h =>
  let h0 := pos h (eq342 r) rfl
  let h1 := neg h (eq195 r) rfl
  let h2 := neg h (eq250 r) rfl
  h0 ⟨h1,h2⟩

theorem seed742 (r : Model) : Yes (asgn r) (seeds 742) :=
  moveClause r 742 (sparseMask 0x18802ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq343 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.1

theorem seed743 (r : Model) : Yes (asgn r) (seeds 743) :=
  moveClause r 743 (sparseMask 0x1f802ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq343 r) rfl
  let h1 := pos h (eq253 r) rfl
  h1 h0.2

theorem seed744 (r : Model) : Yes (asgn r) (seeds 744) :=
  moveClause r 744 (sparseMask 0x18701f702ac) (by decide +kernel) fun h =>
  let h0 := pos h (eq343 r) rfl
  let h1 := neg h (eq197 r) rfl
  let h2 := neg h (eq253 r) rfl
  h0 ⟨h1,h2⟩

theorem seed745 (r : Model) : Yes (asgn r) (seeds 745) :=
  moveClause r 745 (sparseMask 0x18c02ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq344 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.1

theorem seed746 (r : Model) : Yes (asgn r) (seeds 746) :=
  moveClause r 746 (sparseMask 0x1fe02ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq344 r) rfl
  let h1 := pos h (eq256 r) rfl
  h1 h0.2

theorem seed747 (r : Model) : Yes (asgn r) (seeds 747) :=
  moveClause r 747 (sparseMask 0x18b01fd02ae) (by decide +kernel) fun h =>
  let h0 := pos h (eq344 r) rfl
  let h1 := neg h (eq199 r) rfl
  let h2 := neg h (eq256 r) rfl
  h0 ⟨h1,h2⟩

theorem seed748 (r : Model) : Yes (asgn r) (seeds 748) :=
  moveClause r 748 (sparseMask 0x2ad02af) (by decide +kernel) fun h =>
  let h0 := neg h (eq345 r) rfl
  let h1 := neg h (eq344 r) rfl
  h0.1 h1

theorem seed749 (r : Model) : Yes (asgn r) (seeds 749) :=
  moveClause r 749 (sparseMask 0x2ab02af) (by decide +kernel) fun h =>
  let h0 := neg h (eq345 r) rfl
  let h1 := neg h (eq343 r) rfl
  h0.2.1 h1

theorem seed750 (r : Model) : Yes (asgn r) (seeds 750) :=
  moveClause r 750 (sparseMask 0x2a902af) (by decide +kernel) fun h =>
  let h0 := neg h (eq345 r) rfl
  let h1 := neg h (eq342 r) rfl
  h0.2.2 h1

theorem seed751 (r : Model) : Yes (asgn r) (seeds 751) :=
  moveClause r 751 (sparseMask 0x2aa02ac02ae02b0) (by decide +kernel) fun h =>
  let h0 := pos h (eq345 r) rfl
  let h1 := pos h (eq344 r) rfl
  let h2 := pos h (eq343 r) rfl
  let h3 := pos h (eq342 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed752 (r : Model) : Yes (asgn r) (seeds 752) :=
  moveClause r 752 (sparseMask 0x1e902b0) (by decide +kernel) fun h =>
  let h0 := neg h (eq246 r) rfl
  let h1 := pos h (eq345 r) rfl
  h1 ⟨(fun x : q344 r => r.q.back 1 7 10 h0 x.1 ⟨(swap r 1 10 x.2.2),x.2.1⟩),(fun x : q343 r => r.q.back 1 7 9 h0 x.1 ⟨(swap r 1 9 x.2.2),x.2.1⟩),(fun x : q342 r => r.q.back 1 7 8 h0 x.1 ⟨(swap r 1 8 x.2.2),x.2.1⟩)⟩

theorem seed753 (r : Model) : Yes (asgn r) (seeds 753) :=
  moveClause r 753 (sparseMask 0x1c01ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq249 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 ((r.q.sub 1 8 h0))

theorem seed754 (r : Model) : Yes (asgn r) (seeds 754) :=
  moveClause r 754 (sparseMask 0x1ef02b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq249 r) rfl
  let h1 := neg h (eq346 r) rfl
  r.q.asymm 1 8 h0 h1

theorem seed755 (r : Model) : Yes (asgn r) (seeds 755) :=
  moveClause r 755 (sparseMask 0x2e02b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq347 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.1

theorem seed756 (r : Model) : Yes (asgn r) (seeds 756) :=
  moveClause r 756 (sparseMask 0x12402b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq347 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2

theorem seed757 (r : Model) : Yes (asgn r) (seeds 757) :=
  moveClause r 757 (sparseMask 0x2d012302b4) (by decide +kernel) fun h =>
  let h0 := pos h (eq347 r) rfl
  let h1 := neg h (eq24 r) rfl
  let h2 := neg h (eq147 r) rfl
  h0 ⟨h1,h2⟩

theorem seed758 (r : Model) : Yes (asgn r) (seeds 758) :=
  moveClause r 758 (sparseMask 0x3802b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq348 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.1

theorem seed759 (r : Model) : Yes (asgn r) (seeds 759) :=
  moveClause r 759 (sparseMask 0x15002b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq348 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2

theorem seed760 (r : Model) : Yes (asgn r) (seeds 760) :=
  moveClause r 760 (sparseMask 0x37014f02b6) (by decide +kernel) fun h =>
  let h0 := pos h (eq348 r) rfl
  let h1 := neg h (eq29 r) rfl
  let h2 := neg h (eq169 r) rfl
  h0 ⟨h1,h2⟩

theorem seed761 (r : Model) : Yes (asgn r) (seeds 761) :=
  moveClause r 761 (sparseMask 0x4202b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq349 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.1

theorem seed762 (r : Model) : Yes (asgn r) (seeds 762) :=
  moveClause r 762 (sparseMask 0x17602b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq349 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2

theorem seed763 (r : Model) : Yes (asgn r) (seeds 763) :=
  moveClause r 763 (sparseMask 0x41017502b8) (by decide +kernel) fun h =>
  let h0 := pos h (eq349 r) rfl
  let h1 := neg h (eq34 r) rfl
  let h2 := neg h (eq188 r) rfl
  h0 ⟨h1,h2⟩

theorem seed764 (r : Model) : Yes (asgn r) (seeds 764) :=
  moveClause r 764 (sparseMask 0x5602b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq350 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.1

theorem seed765 (r : Model) : Yes (asgn r) (seeds 765) :=
  moveClause r 765 (sparseMask 0x19a02b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq350 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2

theorem seed766 (r : Model) : Yes (asgn r) (seeds 766) :=
  moveClause r 766 (sparseMask 0x55019902ba) (by decide +kernel) fun h =>
  let h0 := pos h (eq350 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq206 r) rfl
  h0 ⟨h1,h2⟩

theorem seed767 (r : Model) : Yes (asgn r) (seeds 767) :=
  moveClause r 767 (sparseMask 0x6002bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq351 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.1

theorem seed768 (r : Model) : Yes (asgn r) (seeds 768) :=
  moveClause r 768 (sparseMask 0x19e02bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq351 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2

theorem seed769 (r : Model) : Yes (asgn r) (seeds 769) :=
  moveClause r 769 (sparseMask 0x5f019d02bc) (by decide +kernel) fun h =>
  let h0 := pos h (eq351 r) rfl
  let h1 := neg h (eq49 r) rfl
  let h2 := neg h (eq208 r) rfl
  h0 ⟨h1,h2⟩

theorem seed770 (r : Model) : Yes (asgn r) (seeds 770) :=
  moveClause r 770 (sparseMask 0x2bb02bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq352 r) rfl
  let h1 := neg h (eq351 r) rfl
  h0.1 h1

theorem seed771 (r : Model) : Yes (asgn r) (seeds 771) :=
  moveClause r 771 (sparseMask 0x2b902bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq352 r) rfl
  let h1 := neg h (eq350 r) rfl
  h0.2.1 h1

theorem seed772 (r : Model) : Yes (asgn r) (seeds 772) :=
  moveClause r 772 (sparseMask 0x2b702bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq352 r) rfl
  let h1 := neg h (eq349 r) rfl
  h0.2.2.1 h1

theorem seed773 (r : Model) : Yes (asgn r) (seeds 773) :=
  moveClause r 773 (sparseMask 0x2b502bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq352 r) rfl
  let h1 := neg h (eq348 r) rfl
  h0.2.2.2.1 h1

theorem seed774 (r : Model) : Yes (asgn r) (seeds 774) :=
  moveClause r 774 (sparseMask 0x2b302bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq352 r) rfl
  let h1 := neg h (eq347 r) rfl
  h0.2.2.2.2 h1

theorem seed775 (r : Model) : Yes (asgn r) (seeds 775) :=
  moveClause r 775 (sparseMask 0x2b402b602b802ba02bc02be) (by decide +kernel) fun h =>
  let h0 := pos h (eq352 r) rfl
  let h1 := pos h (eq351 r) rfl
  let h2 := pos h (eq350 r) rfl
  let h3 := pos h (eq349 r) rfl
  let h4 := pos h (eq348 r) rfl
  let h5 := pos h (eq347 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed776 (r : Model) : Yes (asgn r) (seeds 776) :=
  moveClause r 776 (sparseMask 0x1ef02be) (by decide +kernel) fun h =>
  let h0 := neg h (eq249 r) rfl
  let h1 := pos h (eq352 r) rfl
  h1 ⟨(fun x : q351 r => r.q.forward 1 8 10 h0 x.1 (swap r 8 10 x.2)),(fun x : q350 r => r.q.forward 1 8 9 h0 x.1 (swap r 8 9 x.2)),(fun x : q349 r => r.q.forward 1 8 7 h0 x.1 x.2),(fun x : q348 r => r.q.forward 1 8 6 h0 x.1 x.2),(fun x : q347 r => r.q.forward 1 8 5 h0 x.1 x.2)⟩

theorem seed777 (r : Model) : Yes (asgn r) (seeds 777) :=
  moveClause r 777 (sparseMask 0x1a402bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq353 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.1

theorem seed778 (r : Model) : Yes (asgn r) (seeds 778) :=
  moveClause r 778 (sparseMask 0x1f802bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq353 r) rfl
  let h1 := pos h (eq253 r) rfl
  h1 h0.2

theorem seed779 (r : Model) : Yes (asgn r) (seeds 779) :=
  moveClause r 779 (sparseMask 0x1a301f702c0) (by decide +kernel) fun h =>
  let h0 := pos h (eq353 r) rfl
  let h1 := neg h (eq211 r) rfl
  let h2 := neg h (eq253 r) rfl
  h0 ⟨h1,h2⟩

theorem seed780 (r : Model) : Yes (asgn r) (seeds 780) :=
  moveClause r 780 (sparseMask 0x1a802c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq354 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.1

theorem seed781 (r : Model) : Yes (asgn r) (seeds 781) :=
  moveClause r 781 (sparseMask 0x1fe02c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq354 r) rfl
  let h1 := pos h (eq256 r) rfl
  h1 h0.2

theorem seed782 (r : Model) : Yes (asgn r) (seeds 782) :=
  moveClause r 782 (sparseMask 0x1a701fd02c2) (by decide +kernel) fun h =>
  let h0 := pos h (eq354 r) rfl
  let h1 := neg h (eq213 r) rfl
  let h2 := neg h (eq256 r) rfl
  h0 ⟨h1,h2⟩

theorem seed783 (r : Model) : Yes (asgn r) (seeds 783) :=
  moveClause r 783 (sparseMask 0x2c102c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq355 r) rfl
  let h1 := neg h (eq354 r) rfl
  h0.1 h1

theorem seed784 (r : Model) : Yes (asgn r) (seeds 784) :=
  moveClause r 784 (sparseMask 0x2bf02c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq355 r) rfl
  let h1 := neg h (eq353 r) rfl
  h0.2 h1

theorem seed785 (r : Model) : Yes (asgn r) (seeds 785) :=
  moveClause r 785 (sparseMask 0x2c002c202c4) (by decide +kernel) fun h =>
  let h0 := pos h (eq355 r) rfl
  let h1 := pos h (eq354 r) rfl
  let h2 := pos h (eq353 r) rfl
  h0 ⟨h1,h2⟩

theorem seed786 (r : Model) : Yes (asgn r) (seeds 786) :=
  moveClause r 786 (sparseMask 0x1ef02c4) (by decide +kernel) fun h =>
  let h0 := neg h (eq249 r) rfl
  let h1 := pos h (eq355 r) rfl
  h1 ⟨(fun x : q354 r => r.q.back 1 8 10 h0 x.1 ⟨(swap r 1 10 x.2.2),x.2.1⟩),(fun x : q353 r => r.q.back 1 8 9 h0 x.1 ⟨(swap r 1 9 x.2.2),x.2.1⟩)⟩

theorem seed787 (r : Model) : Yes (asgn r) (seeds 787) :=
  moveClause r 787 (sparseMask 0x2201f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq252 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 ((r.q.sub 1 9 h0))

theorem seed788 (r : Model) : Yes (asgn r) (seeds 788) :=
  moveClause r 788 (sparseMask 0x1f502c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq252 r) rfl
  let h1 := neg h (eq356 r) rfl
  r.q.asymm 1 9 h0 h1

theorem seed789 (r : Model) : Yes (asgn r) (seeds 789) :=
  moveClause r 789 (sparseMask 0x2e02c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq357 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.1

theorem seed790 (r : Model) : Yes (asgn r) (seeds 790) :=
  moveClause r 790 (sparseMask 0x12802c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq357 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2

theorem seed791 (r : Model) : Yes (asgn r) (seeds 791) :=
  moveClause r 791 (sparseMask 0x2d012702c8) (by decide +kernel) fun h =>
  let h0 := pos h (eq357 r) rfl
  let h1 := neg h (eq24 r) rfl
  let h2 := neg h (eq149 r) rfl
  h0 ⟨h1,h2⟩

theorem seed792 (r : Model) : Yes (asgn r) (seeds 792) :=
  moveClause r 792 (sparseMask 0x3802c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq358 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.1

theorem seed793 (r : Model) : Yes (asgn r) (seeds 793) :=
  moveClause r 793 (sparseMask 0x15402c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq358 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2

theorem seed794 (r : Model) : Yes (asgn r) (seeds 794) :=
  moveClause r 794 (sparseMask 0x37015302ca) (by decide +kernel) fun h =>
  let h0 := pos h (eq358 r) rfl
  let h1 := neg h (eq29 r) rfl
  let h2 := neg h (eq171 r) rfl
  h0 ⟨h1,h2⟩

theorem seed795 (r : Model) : Yes (asgn r) (seeds 795) :=
  moveClause r 795 (sparseMask 0x4202cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq359 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.1

theorem seed796 (r : Model) : Yes (asgn r) (seeds 796) :=
  moveClause r 796 (sparseMask 0x17a02cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq359 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2

theorem seed797 (r : Model) : Yes (asgn r) (seeds 797) :=
  moveClause r 797 (sparseMask 0x41017902cc) (by decide +kernel) fun h =>
  let h0 := pos h (eq359 r) rfl
  let h1 := neg h (eq34 r) rfl
  let h2 := neg h (eq190 r) rfl
  h0 ⟨h1,h2⟩

theorem seed798 (r : Model) : Yes (asgn r) (seeds 798) :=
  moveClause r 798 (sparseMask 0x4c02cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq360 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.1

theorem seed799 (r : Model) : Yes (asgn r) (seeds 799) :=
  moveClause r 799 (sparseMask 0x19a02cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq360 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2

theorem seed800 (r : Model) : Yes (asgn r) (seeds 800) :=
  moveClause r 800 (sparseMask 0x4b019902ce) (by decide +kernel) fun h =>
  let h0 := pos h (eq360 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq206 r) rfl
  h0 ⟨h1,h2⟩

theorem seed801 (r : Model) : Yes (asgn r) (seeds 801) :=
  moveClause r 801 (sparseMask 0x6002cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq361 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.1

theorem seed802 (r : Model) : Yes (asgn r) (seeds 802) :=
  moveClause r 802 (sparseMask 0x1b802cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq361 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2

theorem seed803 (r : Model) : Yes (asgn r) (seeds 803) :=
  moveClause r 803 (sparseMask 0x5f01b702d0) (by decide +kernel) fun h =>
  let h0 := pos h (eq361 r) rfl
  let h1 := neg h (eq49 r) rfl
  let h2 := neg h (eq221 r) rfl
  h0 ⟨h1,h2⟩

theorem seed804 (r : Model) : Yes (asgn r) (seeds 804) :=
  moveClause r 804 (sparseMask 0x2cf02d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq362 r) rfl
  let h1 := neg h (eq361 r) rfl
  h0.1 h1

theorem seed805 (r : Model) : Yes (asgn r) (seeds 805) :=
  moveClause r 805 (sparseMask 0x2cd02d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq362 r) rfl
  let h1 := neg h (eq360 r) rfl
  h0.2.1 h1

theorem seed806 (r : Model) : Yes (asgn r) (seeds 806) :=
  moveClause r 806 (sparseMask 0x2cb02d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq362 r) rfl
  let h1 := neg h (eq359 r) rfl
  h0.2.2.1 h1

theorem seed807 (r : Model) : Yes (asgn r) (seeds 807) :=
  moveClause r 807 (sparseMask 0x2c902d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq362 r) rfl
  let h1 := neg h (eq358 r) rfl
  h0.2.2.2.1 h1

theorem seed808 (r : Model) : Yes (asgn r) (seeds 808) :=
  moveClause r 808 (sparseMask 0x2c702d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq362 r) rfl
  let h1 := neg h (eq357 r) rfl
  h0.2.2.2.2 h1

theorem seed809 (r : Model) : Yes (asgn r) (seeds 809) :=
  moveClause r 809 (sparseMask 0x2c802ca02cc02ce02d002d2) (by decide +kernel) fun h =>
  let h0 := pos h (eq362 r) rfl
  let h1 := pos h (eq361 r) rfl
  let h2 := pos h (eq360 r) rfl
  let h3 := pos h (eq359 r) rfl
  let h4 := pos h (eq358 r) rfl
  let h5 := pos h (eq357 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed810 (r : Model) : Yes (asgn r) (seeds 810) :=
  moveClause r 810 (sparseMask 0x1f502d2) (by decide +kernel) fun h =>
  let h0 := neg h (eq252 r) rfl
  let h1 := pos h (eq362 r) rfl
  h1 ⟨(fun x : q361 r => r.q.forward 1 9 10 h0 x.1 (swap r 9 10 x.2)),(fun x : q360 r => r.q.forward 1 9 8 h0 x.1 x.2),(fun x : q359 r => r.q.forward 1 9 7 h0 x.1 x.2),(fun x : q358 r => r.q.forward 1 9 6 h0 x.1 x.2),(fun x : q357 r => r.q.forward 1 9 5 h0 x.1 x.2)⟩

theorem seed811 (r : Model) : Yes (asgn r) (seeds 811) :=
  moveClause r 811 (sparseMask 0x1be02d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq363 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.1

theorem seed812 (r : Model) : Yes (asgn r) (seeds 812) :=
  moveClause r 812 (sparseMask 0x1fe02d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq363 r) rfl
  let h1 := pos h (eq256 r) rfl
  h1 h0.2

theorem seed813 (r : Model) : Yes (asgn r) (seeds 813) :=
  moveClause r 813 (sparseMask 0x1bd01fd02d4) (by decide +kernel) fun h =>
  let h0 := pos h (eq363 r) rfl
  let h1 := neg h (eq224 r) rfl
  let h2 := neg h (eq256 r) rfl
  h0 ⟨h1,h2⟩

theorem seed814 (r : Model) : Yes (asgn r) (seeds 814) :=
  moveClause r 814 (sparseMask 0x1f502d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq252 r) rfl
  let h1 := neg h (eq363 r) rfl
  (fun x : q363 r => r.q.back 1 9 10 h0 x.1 ⟨(swap r 1 10 x.2.2),x.2.1⟩) h1

theorem seed815 (r : Model) : Yes (asgn r) (seeds 815) :=
  moveClause r 815 (sparseMask 0x2801fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq255 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 ((r.q.sub 1 10 h0))

theorem seed816 (r : Model) : Yes (asgn r) (seeds 816) :=
  moveClause r 816 (sparseMask 0x1fb02d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq255 r) rfl
  let h1 := neg h (eq364 r) rfl
  r.q.asymm 1 10 h0 h1

theorem seed817 (r : Model) : Yes (asgn r) (seeds 817) :=
  moveClause r 817 (sparseMask 0x2e02d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq365 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.1

theorem seed818 (r : Model) : Yes (asgn r) (seeds 818) :=
  moveClause r 818 (sparseMask 0x12c02d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq365 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2

theorem seed819 (r : Model) : Yes (asgn r) (seeds 819) :=
  moveClause r 819 (sparseMask 0x2d012b02d8) (by decide +kernel) fun h =>
  let h0 := pos h (eq365 r) rfl
  let h1 := neg h (eq24 r) rfl
  let h2 := neg h (eq151 r) rfl
  h0 ⟨h1,h2⟩

theorem seed820 (r : Model) : Yes (asgn r) (seeds 820) :=
  moveClause r 820 (sparseMask 0x3802d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq366 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.1

theorem seed821 (r : Model) : Yes (asgn r) (seeds 821) :=
  moveClause r 821 (sparseMask 0x15802d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq366 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2

theorem seed822 (r : Model) : Yes (asgn r) (seeds 822) :=
  moveClause r 822 (sparseMask 0x37015702da) (by decide +kernel) fun h =>
  let h0 := pos h (eq366 r) rfl
  let h1 := neg h (eq29 r) rfl
  let h2 := neg h (eq173 r) rfl
  h0 ⟨h1,h2⟩

theorem seed823 (r : Model) : Yes (asgn r) (seeds 823) :=
  moveClause r 823 (sparseMask 0x4202db) (by decide +kernel) fun h =>
  let h0 := neg h (eq367 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.1

theorem seed824 (r : Model) : Yes (asgn r) (seeds 824) :=
  moveClause r 824 (sparseMask 0x17e02db) (by decide +kernel) fun h =>
  let h0 := neg h (eq367 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2

theorem seed825 (r : Model) : Yes (asgn r) (seeds 825) :=
  moveClause r 825 (sparseMask 0x41017d02dc) (by decide +kernel) fun h =>
  let h0 := pos h (eq367 r) rfl
  let h1 := neg h (eq34 r) rfl
  let h2 := neg h (eq192 r) rfl
  h0 ⟨h1,h2⟩

theorem seed826 (r : Model) : Yes (asgn r) (seeds 826) :=
  moveClause r 826 (sparseMask 0x4c02dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq368 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.1

theorem seed827 (r : Model) : Yes (asgn r) (seeds 827) :=
  moveClause r 827 (sparseMask 0x19e02dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq368 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2

theorem seed828 (r : Model) : Yes (asgn r) (seeds 828) :=
  moveClause r 828 (sparseMask 0x4b019d02de) (by decide +kernel) fun h =>
  let h0 := pos h (eq368 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq208 r) rfl
  h0 ⟨h1,h2⟩

theorem seed829 (r : Model) : Yes (asgn r) (seeds 829) :=
  moveClause r 829 (sparseMask 0x5602df) (by decide +kernel) fun h =>
  let h0 := neg h (eq369 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.1

theorem seed830 (r : Model) : Yes (asgn r) (seeds 830) :=
  moveClause r 830 (sparseMask 0x1b802df) (by decide +kernel) fun h =>
  let h0 := neg h (eq369 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2

theorem seed831 (r : Model) : Yes (asgn r) (seeds 831) :=
  moveClause r 831 (sparseMask 0x5501b702e0) (by decide +kernel) fun h =>
  let h0 := pos h (eq369 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq221 r) rfl
  h0 ⟨h1,h2⟩

theorem seed832 (r : Model) : Yes (asgn r) (seeds 832) :=
  moveClause r 832 (sparseMask 0x2df02e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq370 r) rfl
  let h1 := neg h (eq369 r) rfl
  h0.1 h1

theorem seed833 (r : Model) : Yes (asgn r) (seeds 833) :=
  moveClause r 833 (sparseMask 0x2dd02e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq370 r) rfl
  let h1 := neg h (eq368 r) rfl
  h0.2.1 h1

theorem seed834 (r : Model) : Yes (asgn r) (seeds 834) :=
  moveClause r 834 (sparseMask 0x2db02e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq370 r) rfl
  let h1 := neg h (eq367 r) rfl
  h0.2.2.1 h1

theorem seed835 (r : Model) : Yes (asgn r) (seeds 835) :=
  moveClause r 835 (sparseMask 0x2d902e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq370 r) rfl
  let h1 := neg h (eq366 r) rfl
  h0.2.2.2.1 h1

theorem seed836 (r : Model) : Yes (asgn r) (seeds 836) :=
  moveClause r 836 (sparseMask 0x2d702e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq370 r) rfl
  let h1 := neg h (eq365 r) rfl
  h0.2.2.2.2 h1

theorem seed837 (r : Model) : Yes (asgn r) (seeds 837) :=
  moveClause r 837 (sparseMask 0x2d802da02dc02de02e002e2) (by decide +kernel) fun h =>
  let h0 := pos h (eq370 r) rfl
  let h1 := pos h (eq369 r) rfl
  let h2 := pos h (eq368 r) rfl
  let h3 := pos h (eq367 r) rfl
  let h4 := pos h (eq366 r) rfl
  let h5 := pos h (eq365 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed838 (r : Model) : Yes (asgn r) (seeds 838) :=
  moveClause r 838 (sparseMask 0x1fb02e2) (by decide +kernel) fun h =>
  let h0 := neg h (eq255 r) rfl
  let h1 := pos h (eq370 r) rfl
  h1 ⟨(fun x : q369 r => r.q.forward 1 10 9 h0 x.1 x.2),(fun x : q368 r => r.q.forward 1 10 8 h0 x.1 x.2),(fun x : q367 r => r.q.forward 1 10 7 h0 x.1 x.2),(fun x : q366 r => r.q.forward 1 10 6 h0 x.1 x.2),(fun x : q365 r => r.q.forward 1 10 5 h0 x.1 x.2)⟩

theorem seed839 (r : Model) : Yes (asgn r) (seeds 839) :=
  moveClause r 839 0x6000000000000000000000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq57 r) rfl
  let h1 := pos h (eq56 r) rfl
  h1 (swap r 2 0 (r.q.sub 2 0 h0))

theorem seed840 (r : Model) : Yes (asgn r) (seeds 840) :=
  moveClause r 840 0x4400000000000000000000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq57 r) rfl
  let h1 := neg h (eq55 r) rfl
  r.q.asymm 2 0 h0 h1

theorem seed841 (r : Model) : Yes (asgn r) (seeds 841) :=
  moveClause r 841 (sparseMask 0x3002e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq371 r) rfl
  let h1 := pos h (eq25 r) rfl
  h1 h0.1

theorem seed842 (r : Model) : Yes (asgn r) (seeds 842) :=
  moveClause r 842 (sparseMask 0x8c02e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq371 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2

theorem seed843 (r : Model) : Yes (asgn r) (seeds 843) :=
  moveClause r 843 (sparseMask 0x2f008b02e4) (by decide +kernel) fun h =>
  let h0 := pos h (eq371 r) rfl
  let h1 := neg h (eq25 r) rfl
  let h2 := neg h (eq71 r) rfl
  h0 ⟨h1,h2⟩

theorem seed844 (r : Model) : Yes (asgn r) (seeds 844) :=
  moveClause r 844 (sparseMask 0x3a02e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq372 r) rfl
  let h1 := pos h (eq30 r) rfl
  h1 h0.1

theorem seed845 (r : Model) : Yes (asgn r) (seeds 845) :=
  moveClause r 845 (sparseMask 0x9002e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq372 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2

theorem seed846 (r : Model) : Yes (asgn r) (seeds 846) :=
  moveClause r 846 (sparseMask 0x39008f02e6) (by decide +kernel) fun h =>
  let h0 := pos h (eq372 r) rfl
  let h1 := neg h (eq30 r) rfl
  let h2 := neg h (eq73 r) rfl
  h0 ⟨h1,h2⟩

theorem seed847 (r : Model) : Yes (asgn r) (seeds 847) :=
  moveClause r 847 (sparseMask 0x4402e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq373 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.1

theorem seed848 (r : Model) : Yes (asgn r) (seeds 848) :=
  moveClause r 848 (sparseMask 0x9402e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq373 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2

theorem seed849 (r : Model) : Yes (asgn r) (seeds 849) :=
  moveClause r 849 (sparseMask 0x43009302e8) (by decide +kernel) fun h =>
  let h0 := pos h (eq373 r) rfl
  let h1 := neg h (eq35 r) rfl
  let h2 := neg h (eq75 r) rfl
  h0 ⟨h1,h2⟩

theorem seed850 (r : Model) : Yes (asgn r) (seeds 850) :=
  moveClause r 850 (sparseMask 0x4e02e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq374 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.1

theorem seed851 (r : Model) : Yes (asgn r) (seeds 851) :=
  moveClause r 851 (sparseMask 0x9802e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq374 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2

theorem seed852 (r : Model) : Yes (asgn r) (seeds 852) :=
  moveClause r 852 (sparseMask 0x4d009702ea) (by decide +kernel) fun h =>
  let h0 := pos h (eq374 r) rfl
  let h1 := neg h (eq40 r) rfl
  let h2 := neg h (eq77 r) rfl
  h0 ⟨h1,h2⟩

theorem seed853 (r : Model) : Yes (asgn r) (seeds 853) :=
  moveClause r 853 (sparseMask 0x5802eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq375 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.1

theorem seed854 (r : Model) : Yes (asgn r) (seeds 854) :=
  moveClause r 854 (sparseMask 0x9c02eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq375 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2

theorem seed855 (r : Model) : Yes (asgn r) (seeds 855) :=
  moveClause r 855 (sparseMask 0x57009b02ec) (by decide +kernel) fun h =>
  let h0 := pos h (eq375 r) rfl
  let h1 := neg h (eq45 r) rfl
  let h2 := neg h (eq79 r) rfl
  h0 ⟨h1,h2⟩

theorem seed856 (r : Model) : Yes (asgn r) (seeds 856) :=
  moveClause r 856 (sparseMask 0x6202ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq376 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.1

theorem seed857 (r : Model) : Yes (asgn r) (seeds 857) :=
  moveClause r 857 (sparseMask 0xa002ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq376 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2

theorem seed858 (r : Model) : Yes (asgn r) (seeds 858) :=
  moveClause r 858 (sparseMask 0x61009f02ee) (by decide +kernel) fun h =>
  let h0 := pos h (eq376 r) rfl
  let h1 := neg h (eq50 r) rfl
  let h2 := neg h (eq81 r) rfl
  h0 ⟨h1,h2⟩

theorem seed859 (r : Model) : Yes (asgn r) (seeds 859) :=
  moveClause r 859 (sparseMask 0x2ed02ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq377 r) rfl
  let h1 := neg h (eq376 r) rfl
  h0.1 h1

theorem seed860 (r : Model) : Yes (asgn r) (seeds 860) :=
  moveClause r 860 (sparseMask 0x2eb02ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq377 r) rfl
  let h1 := neg h (eq375 r) rfl
  h0.2.1 h1

theorem seed861 (r : Model) : Yes (asgn r) (seeds 861) :=
  moveClause r 861 (sparseMask 0x2e902ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq377 r) rfl
  let h1 := neg h (eq374 r) rfl
  h0.2.2.1 h1

theorem seed862 (r : Model) : Yes (asgn r) (seeds 862) :=
  moveClause r 862 (sparseMask 0x2e702ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq377 r) rfl
  let h1 := neg h (eq373 r) rfl
  h0.2.2.2.1 h1

theorem seed863 (r : Model) : Yes (asgn r) (seeds 863) :=
  moveClause r 863 (sparseMask 0x2e502ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq377 r) rfl
  let h1 := neg h (eq372 r) rfl
  h0.2.2.2.2.1 h1

theorem seed864 (r : Model) : Yes (asgn r) (seeds 864) :=
  moveClause r 864 (sparseMask 0x2e302ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq377 r) rfl
  let h1 := neg h (eq371 r) rfl
  h0.2.2.2.2.2 h1

theorem seed865 (r : Model) : Yes (asgn r) (seeds 865) :=
  moveClause r 865 (sparseMask 0x2e402e602e802ea02ec02ee02f0) (by decide +kernel) fun h =>
  let h0 := pos h (eq377 r) rfl
  let h1 := pos h (eq376 r) rfl
  let h2 := pos h (eq375 r) rfl
  let h3 := pos h (eq374 r) rfl
  let h4 := pos h (eq373 r) rfl
  let h5 := pos h (eq372 r) rfl
  let h6 := pos h (eq371 r) rfl
  h0 ⟨h1,h2,h3,h4,h5,h6⟩

theorem seed866 (r : Model) : Yes (asgn r) (seeds 866) :=
  moveClause r 866 (sparseMask 0x6f02f0) (by decide +kernel) fun h =>
  let h0 := neg h (eq57 r) rfl
  let h1 := pos h (eq377 r) rfl
  h1 ⟨(fun x : q376 r => r.q.forward 2 0 10 h0 x.2 (swap r 0 10 x.1)),(fun x : q375 r => r.q.forward 2 0 9 h0 x.2 (swap r 0 9 x.1)),(fun x : q374 r => r.q.forward 2 0 8 h0 x.2 (swap r 0 8 x.1)),(fun x : q373 r => r.q.forward 2 0 7 h0 x.2 (swap r 0 7 x.1)),(fun x : q372 r => r.q.forward 2 0 6 h0 x.2 (swap r 0 6 x.1)),(fun x : q371 r => r.q.forward 2 0 5 h0 x.2 (swap r 0 5 x.1))⟩

theorem seed867 (r : Model) : Yes (asgn r) (seeds 867) :=
  moveClause r 867 (sparseMask 0x2f102f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq378 r) rfl
  h0.1 h1

theorem seed868 (r : Model) : Yes (asgn r) (seeds 868) :=
  moveClause r 868 (sparseMask 0x7202f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := pos h (eq58 r) rfl
  h1 h0.2

theorem seed869 (r : Model) : Yes (asgn r) (seeds 869) :=
  moveClause r 869 (sparseMask 0x7102f202f4) (by decide +kernel) fun h =>
  let h0 := pos h (eq379 r) rfl
  let h1 := pos h (eq378 r) rfl
  let h2 := neg h (eq58 r) rfl
  h0 ⟨h1,h2⟩

theorem seed870 (r : Model) : Yes (asgn r) (seeds 870) :=
  moveClause r 870 (sparseMask 0x802f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq380 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.1

theorem seed871 (r : Model) : Yes (asgn r) (seeds 871) :=
  moveClause r 871 (sparseMask 0x2f402f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq380 r) rfl
  let h1 := pos h (eq379 r) rfl
  h1 h0.2

theorem seed872 (r : Model) : Yes (asgn r) (seeds 872) :=
  moveClause r 872 (sparseMask 0x702f302f6) (by decide +kernel) fun h =>
  let h0 := pos h (eq380 r) rfl
  let h1 := neg h (eq5 r) rfl
  let h2 := neg h (eq379 r) rfl
  h0 ⟨h1,h2⟩

theorem seed873 (r : Model) : Yes (asgn r) (seeds 873) :=
  moveClause r 873 (sparseMask 0x2f702f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq381 r) rfl
  h0.1 h1

theorem seed874 (r : Model) : Yes (asgn r) (seeds 874) :=
  moveClause r 874 (sparseMask 0x7602f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := pos h (eq60 r) rfl
  h1 h0.2

theorem seed875 (r : Model) : Yes (asgn r) (seeds 875) :=
  moveClause r 875 (sparseMask 0x7502f802fa) (by decide +kernel) fun h =>
  let h0 := pos h (eq382 r) rfl
  let h1 := pos h (eq381 r) rfl
  let h2 := neg h (eq60 r) rfl
  h0 ⟨h1,h2⟩

theorem seed876 (r : Model) : Yes (asgn r) (seeds 876) :=
  moveClause r 876 (sparseMask 0xe02fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq383 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.1

theorem seed877 (r : Model) : Yes (asgn r) (seeds 877) :=
  moveClause r 877 (sparseMask 0x2fa02fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq383 r) rfl
  let h1 := pos h (eq382 r) rfl
  h1 h0.2

theorem seed878 (r : Model) : Yes (asgn r) (seeds 878) :=
  moveClause r 878 (sparseMask 0xd02f902fc) (by decide +kernel) fun h =>
  let h0 := pos h (eq383 r) rfl
  let h1 := neg h (eq8 r) rfl
  let h2 := neg h (eq382 r) rfl
  h0 ⟨h1,h2⟩

theorem seed879 (r : Model) : Yes (asgn r) (seeds 879) :=
  moveClause r 879 (sparseMask 0x2fd02ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq384 r) rfl
  h0.1 h1

theorem seed880 (r : Model) : Yes (asgn r) (seeds 880) :=
  moveClause r 880 (sparseMask 0x7a02ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2

theorem seed881 (r : Model) : Yes (asgn r) (seeds 881) :=
  moveClause r 881 (sparseMask 0x7902fe0300) (by decide +kernel) fun h =>
  let h0 := pos h (eq385 r) rfl
  let h1 := pos h (eq384 r) rfl
  let h2 := neg h (eq62 r) rfl
  h0 ⟨h1,h2⟩

theorem seed882 (r : Model) : Yes (asgn r) (seeds 882) :=
  moveClause r 882 (sparseMask 0x140301) (by decide +kernel) fun h =>
  let h0 := neg h (eq386 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.1

theorem seed883 (r : Model) : Yes (asgn r) (seeds 883) :=
  moveClause r 883 (sparseMask 0x3000301) (by decide +kernel) fun h =>
  let h0 := neg h (eq386 r) rfl
  let h1 := pos h (eq385 r) rfl
  h1 h0.2

theorem seed884 (r : Model) : Yes (asgn r) (seeds 884) :=
  moveClause r 884 (sparseMask 0x1302ff0302) (by decide +kernel) fun h =>
  let h0 := pos h (eq386 r) rfl
  let h1 := neg h (eq11 r) rfl
  let h2 := neg h (eq385 r) rfl
  h0 ⟨h1,h2⟩

theorem seed885 (r : Model) : Yes (asgn r) (seeds 885) :=
  moveClause r 885 (sparseMask 0x3030305) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq387 r) rfl
  h0.1 h1

theorem seed886 (r : Model) : Yes (asgn r) (seeds 886) :=
  moveClause r 886 (sparseMask 0x7e0305) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2

theorem seed887 (r : Model) : Yes (asgn r) (seeds 887) :=
  moveClause r 887 (sparseMask 0x7d03040306) (by decide +kernel) fun h =>
  let h0 := pos h (eq388 r) rfl
  let h1 := pos h (eq387 r) rfl
  let h2 := neg h (eq64 r) rfl
  h0 ⟨h1,h2⟩

theorem seed888 (r : Model) : Yes (asgn r) (seeds 888) :=
  moveClause r 888 (sparseMask 0x1a0307) (by decide +kernel) fun h =>
  let h0 := neg h (eq389 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.1

theorem seed889 (r : Model) : Yes (asgn r) (seeds 889) :=
  moveClause r 889 (sparseMask 0x3060307) (by decide +kernel) fun h =>
  let h0 := neg h (eq389 r) rfl
  let h1 := pos h (eq388 r) rfl
  h1 h0.2

theorem seed890 (r : Model) : Yes (asgn r) (seeds 890) :=
  moveClause r 890 (sparseMask 0x1903050308) (by decide +kernel) fun h =>
  let h0 := pos h (eq389 r) rfl
  let h1 := neg h (eq14 r) rfl
  let h2 := neg h (eq388 r) rfl
  h0 ⟨h1,h2⟩

theorem seed891 (r : Model) : Yes (asgn r) (seeds 891) :=
  moveClause r 891 (sparseMask 0x309030b) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq390 r) rfl
  h0.1 h1

theorem seed892 (r : Model) : Yes (asgn r) (seeds 892) :=
  moveClause r 892 (sparseMask 0x82030b) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2

theorem seed893 (r : Model) : Yes (asgn r) (seeds 893) :=
  moveClause r 893 (sparseMask 0x81030a030c) (by decide +kernel) fun h =>
  let h0 := pos h (eq391 r) rfl
  let h1 := pos h (eq390 r) rfl
  let h2 := neg h (eq66 r) rfl
  h0 ⟨h1,h2⟩

theorem seed894 (r : Model) : Yes (asgn r) (seeds 894) :=
  moveClause r 894 (sparseMask 0x20030d) (by decide +kernel) fun h =>
  let h0 := neg h (eq392 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.1

theorem seed895 (r : Model) : Yes (asgn r) (seeds 895) :=
  moveClause r 895 (sparseMask 0x30c030d) (by decide +kernel) fun h =>
  let h0 := neg h (eq392 r) rfl
  let h1 := pos h (eq391 r) rfl
  h1 h0.2

theorem seed896 (r : Model) : Yes (asgn r) (seeds 896) :=
  moveClause r 896 (sparseMask 0x1f030b030e) (by decide +kernel) fun h =>
  let h0 := pos h (eq392 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq391 r) rfl
  h0 ⟨h1,h2⟩

theorem seed897 (r : Model) : Yes (asgn r) (seeds 897) :=
  moveClause r 897 (sparseMask 0x30f0311) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq393 r) rfl
  h0.1 h1

theorem seed898 (r : Model) : Yes (asgn r) (seeds 898) :=
  moveClause r 898 (sparseMask 0x860311) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2

theorem seed899 (r : Model) : Yes (asgn r) (seeds 899) :=
  moveClause r 899 (sparseMask 0x8503100312) (by decide +kernel) fun h =>
  let h0 := pos h (eq394 r) rfl
  let h1 := pos h (eq393 r) rfl
  let h2 := neg h (eq68 r) rfl
  h0 ⟨h1,h2⟩

end ElevenFiveSAT
