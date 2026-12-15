import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed17640 (r : Model) : Yes (asgn r) (seeds 17640) :=
  moveClause r 17640 (sparseMask 0xa422539) (by decide +kernel) fun h =>
  let h0 := neg h (eq5008 r) rfl
  let h1 := pos h (eq1314 r) rfl
  h1 h0.1

theorem seed17641 (r : Model) : Yes (asgn r) (seeds 17641) :=
  moveClause r 17641 (sparseMask 0x24982539) (by decide +kernel) fun h =>
  let h0 := neg h (eq5008 r) rfl
  let h1 := pos h (eq4927 r) rfl
  h1 h0.2

theorem seed17642 (r : Model) : Yes (asgn r) (seeds 17642) :=
  moveClause r 17642 (sparseMask 0xa412497253a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5008 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq4927 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17643 (r : Model) : Yes (asgn r) (seeds 17643) :=
  moveClause r 17643 (sparseMask 0xaaa253b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5009 r) rfl
  let h1 := pos h (eq1366 r) rfl
  h1 h0.1

theorem seed17644 (r : Model) : Yes (asgn r) (seeds 17644) :=
  moveClause r 17644 (sparseMask 0x249a253b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5009 r) rfl
  let h1 := pos h (eq4928 r) rfl
  h1 h0.2

theorem seed17645 (r : Model) : Yes (asgn r) (seeds 17645) :=
  moveClause r 17645 (sparseMask 0xaa92499253c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5009 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq4928 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17646 (r : Model) : Yes (asgn r) (seeds 17646) :=
  moveClause r 17646 (sparseMask 0x249c253d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5010 r) rfl
  let h1 := pos h (eq4929 r) rfl
  h1 h0.2

theorem seed17647 (r : Model) : Yes (asgn r) (seeds 17647) :=
  moveClause r 17647 (sparseMask 0xb6c253f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5011 r) rfl
  let h1 := pos h (eq1463 r) rfl
  h1 h0.1

theorem seed17648 (r : Model) : Yes (asgn r) (seeds 17648) :=
  moveClause r 17648 (sparseMask 0x249e253f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5011 r) rfl
  let h1 := pos h (eq4930 r) rfl
  h1 h0.2

theorem seed17649 (r : Model) : Yes (asgn r) (seeds 17649) :=
  moveClause r 17649 (sparseMask 0xb6b249d2540) (by decide +kernel) fun h =>
  let h0 := pos h (eq5011 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq4930 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17650 (r : Model) : Yes (asgn r) (seeds 17650) :=
  moveClause r 17650 (sparseMask 0x8662541) (by decide +kernel) fun h =>
  let h0 := neg h (eq5012 r) rfl
  let h1 := pos h (eq1076 r) rfl
  h1 h0.1

theorem seed17651 (r : Model) : Yes (asgn r) (seeds 17651) :=
  moveClause r 17651 (sparseMask 0x24a02541) (by decide +kernel) fun h =>
  let h0 := neg h (eq5012 r) rfl
  let h1 := pos h (eq4931 r) rfl
  h1 h0.2

theorem seed17652 (r : Model) : Yes (asgn r) (seeds 17652) :=
  moveClause r 17652 (sparseMask 0x865249f2542) (by decide +kernel) fun h =>
  let h0 := pos h (eq5012 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq4931 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17653 (r : Model) : Yes (asgn r) (seeds 17653) :=
  moveClause r 17653 (sparseMask 0x86a2543) (by decide +kernel) fun h =>
  let h0 := neg h (eq5013 r) rfl
  let h1 := pos h (eq1078 r) rfl
  h1 h0.1

theorem seed17654 (r : Model) : Yes (asgn r) (seeds 17654) :=
  moveClause r 17654 (sparseMask 0x24a22543) (by decide +kernel) fun h =>
  let h0 := neg h (eq5013 r) rfl
  let h1 := pos h (eq4932 r) rfl
  h1 h0.2

theorem seed17655 (r : Model) : Yes (asgn r) (seeds 17655) :=
  moveClause r 17655 (sparseMask 0x86924a12544) (by decide +kernel) fun h =>
  let h0 := pos h (eq5013 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq4932 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17656 (r : Model) : Yes (asgn r) (seeds 17656) :=
  moveClause r 17656 (sparseMask 0x86e2545) (by decide +kernel) fun h =>
  let h0 := neg h (eq5014 r) rfl
  let h1 := pos h (eq1080 r) rfl
  h1 h0.1

theorem seed17657 (r : Model) : Yes (asgn r) (seeds 17657) :=
  moveClause r 17657 (sparseMask 0x24a42545) (by decide +kernel) fun h =>
  let h0 := neg h (eq5014 r) rfl
  let h1 := pos h (eq4933 r) rfl
  h1 h0.2

theorem seed17658 (r : Model) : Yes (asgn r) (seeds 17658) :=
  moveClause r 17658 (sparseMask 0x86d24a32546) (by decide +kernel) fun h =>
  let h0 := pos h (eq5014 r) rfl
  let h1 := neg h (eq1080 r) rfl
  let h2 := neg h (eq4933 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17659 (r : Model) : Yes (asgn r) (seeds 17659) :=
  moveClause r 17659 (sparseMask 0x8742547) (by decide +kernel) fun h =>
  let h0 := neg h (eq5015 r) rfl
  let h1 := pos h (eq1083 r) rfl
  h1 h0.1

theorem seed17660 (r : Model) : Yes (asgn r) (seeds 17660) :=
  moveClause r 17660 (sparseMask 0x24a82547) (by decide +kernel) fun h =>
  let h0 := neg h (eq5015 r) rfl
  let h1 := pos h (eq4935 r) rfl
  h1 h0.2

theorem seed17661 (r : Model) : Yes (asgn r) (seeds 17661) :=
  moveClause r 17661 (sparseMask 0x87324a72548) (by decide +kernel) fun h =>
  let h0 := pos h (eq5015 r) rfl
  let h1 := neg h (eq1083 r) rfl
  let h2 := neg h (eq4935 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17662 (r : Model) : Yes (asgn r) (seeds 17662) :=
  moveClause r 17662 (sparseMask 0x87a2549) (by decide +kernel) fun h =>
  let h0 := neg h (eq5016 r) rfl
  let h1 := pos h (eq1086 r) rfl
  h1 h0.1

theorem seed17663 (r : Model) : Yes (asgn r) (seeds 17663) :=
  moveClause r 17663 (sparseMask 0x24aa2549) (by decide +kernel) fun h =>
  let h0 := neg h (eq5016 r) rfl
  let h1 := pos h (eq4936 r) rfl
  h1 h0.2

theorem seed17664 (r : Model) : Yes (asgn r) (seeds 17664) :=
  moveClause r 17664 (sparseMask 0x87924a9254a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5016 r) rfl
  let h1 := neg h (eq1086 r) rfl
  let h2 := neg h (eq4936 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17665 (r : Model) : Yes (asgn r) (seeds 17665) :=
  moveClause r 17665 (sparseMask 0x24a62538253a253c253e25402542254425462548254a) (by decide +kernel) fun h =>
  let h0 := pos h (eq4934 r) rfl
  let h1 := pos h (eq5007 r) rfl
  let h2 := pos h (eq5008 r) rfl
  let h3 := pos h (eq5009 r) rfl
  let h4 := pos h (eq5010 r) rfl
  let h5 := pos h (eq5011 r) rfl
  let h6 := pos h (eq5012 r) rfl
  let h7 := pos h (eq5013 r) rfl
  let h8 := pos h (eq5014 r) rfl
  let h9 := pos h (eq5015 r) rfl
  let h10 := pos h (eq5016 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 3 (by decide)).2.2.2.2 8 (by decide) h0
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1 ⟨⟨b.2,b.1⟩,t⟩
    · exact h2 ⟨⟨b.2,b.1⟩,t⟩
    · exact h3 ⟨⟨b.2,b.1⟩,t⟩
    · exact h4 ⟨⟨b.2,b.1⟩,t⟩
    · exact h5 ⟨⟨b.2,b.1⟩,t⟩
    · exact h6 ⟨⟨b.2,b.1⟩,t⟩
    · exact h7 ⟨⟨b.2,b.1⟩,t⟩
    · exact h8 ⟨⟨b.2,b.1⟩,t⟩
    · exact r.q.gir 8 b.1
    · exact h9 ⟨⟨b.2,(swap r 9 8 b.1)⟩,t⟩
    · exact h10 ⟨⟨b.2,(swap r 10 8 b.1)⟩,t⟩

theorem seed17666 (r : Model) : Yes (asgn r) (seeds 17666) :=
  moveClause r 17666 (sparseMask 0x4d249524a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4934 r) rfl
  let h1 := neg h (eq4926 r) rfl
  let h2 := neg h (eq40 r) rfl
  (r.wit 3 (by decide)).1 8 0 h0 h1 (swap r 0 8 h2)

theorem seed17667 (r : Model) : Yes (asgn r) (seeds 17667) :=
  moveClause r 17667 (sparseMask 0x1b249724a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4934 r) rfl
  let h1 := neg h (eq4927 r) rfl
  let h2 := neg h (eq15 r) rfl
  (r.wit 3 (by decide)).1 8 1 h0 h1 (swap r 1 8 h2)

theorem seed17668 (r : Model) : Yes (asgn r) (seeds 17668) :=
  moveClause r 17668 (sparseMask 0x7d249924a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4934 r) rfl
  let h1 := neg h (eq4928 r) rfl
  let h2 := neg h (eq64 r) rfl
  (r.wit 3 (by decide)).1 8 2 h0 h1 (swap r 2 8 h2)

theorem seed17669 (r : Model) : Yes (asgn r) (seeds 17669) :=
  moveClause r 17669 (sparseMask 0xf1249d24a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4934 r) rfl
  let h1 := neg h (eq4930 r) rfl
  let h2 := neg h (eq122 r) rfl
  (r.wit 3 (by decide)).1 8 4 h0 h1 (swap r 4 8 h2)

theorem seed17670 (r : Model) : Yes (asgn r) (seeds 17670) :=
  moveClause r 17670 (sparseMask 0x123249f24a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4934 r) rfl
  let h1 := neg h (eq4931 r) rfl
  let h2 := neg h (eq147 r) rfl
  (r.wit 3 (by decide)).1 8 5 h0 h1 (swap r 5 8 h2)

theorem seed17671 (r : Model) : Yes (asgn r) (seeds 17671) :=
  moveClause r 17671 (sparseMask 0x14f24a124a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4934 r) rfl
  let h1 := neg h (eq4932 r) rfl
  let h2 := neg h (eq169 r) rfl
  (r.wit 3 (by decide)).1 8 6 h0 h1 (swap r 6 8 h2)

theorem seed17672 (r : Model) : Yes (asgn r) (seeds 17672) :=
  moveClause r 17672 (sparseMask 0x17524a324a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4934 r) rfl
  let h1 := neg h (eq4933 r) rfl
  let h2 := neg h (eq188 r) rfl
  (r.wit 3 (by decide)).1 8 7 h0 h1 (swap r 7 8 h2)

theorem seed17673 (r : Model) : Yes (asgn r) (seeds 17673) :=
  moveClause r 17673 (sparseMask 0x41924a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4935 r) rfl
  let h1 := neg h (eq526 r) rfl
  (r.wit 3 (by decide)).2.2.2.1 9 h0 ⟨(swap r 3 9 h1.2),h1.1⟩

theorem seed17674 (r : Model) : Yes (asgn r) (seeds 17674) :=
  moveClause r 17674 (sparseMask 0xd524a8) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := pos h (eq4935 r) rfl
  h1 ((r.wit 3 (by decide)).2.2.1 9 h0)

theorem seed17675 (r : Model) : Yes (asgn r) (seeds 17675) :=
  moveClause r 17675 (sparseMask 0xc8e254b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5017 r) rfl
  let h1 := pos h (eq1608 r) rfl
  h1 h0.1

theorem seed17676 (r : Model) : Yes (asgn r) (seeds 17676) :=
  moveClause r 17676 (sparseMask 0x2496254b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5017 r) rfl
  let h1 := pos h (eq4926 r) rfl
  h1 h0.2

theorem seed17677 (r : Model) : Yes (asgn r) (seeds 17677) :=
  moveClause r 17677 (sparseMask 0xc8d2495254c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5017 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq4926 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17678 (r : Model) : Yes (asgn r) (seeds 17678) :=
  moveClause r 17678 (sparseMask 0xa4a254d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5018 r) rfl
  let h1 := pos h (eq1318 r) rfl
  h1 h0.1

theorem seed17679 (r : Model) : Yes (asgn r) (seeds 17679) :=
  moveClause r 17679 (sparseMask 0x2498254d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5018 r) rfl
  let h1 := pos h (eq4927 r) rfl
  h1 h0.2

theorem seed17680 (r : Model) : Yes (asgn r) (seeds 17680) :=
  moveClause r 17680 (sparseMask 0xa492497254e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5018 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq4927 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17681 (r : Model) : Yes (asgn r) (seeds 17681) :=
  moveClause r 17681 (sparseMask 0xab0254f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5019 r) rfl
  let h1 := pos h (eq1369 r) rfl
  h1 h0.1

theorem seed17682 (r : Model) : Yes (asgn r) (seeds 17682) :=
  moveClause r 17682 (sparseMask 0x249a254f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5019 r) rfl
  let h1 := pos h (eq4928 r) rfl
  h1 h0.2

theorem seed17683 (r : Model) : Yes (asgn r) (seeds 17683) :=
  moveClause r 17683 (sparseMask 0xaaf24992550) (by decide +kernel) fun h =>
  let h0 := pos h (eq5019 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq4928 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17684 (r : Model) : Yes (asgn r) (seeds 17684) :=
  moveClause r 17684 (sparseMask 0x249c2551) (by decide +kernel) fun h =>
  let h0 := neg h (eq5020 r) rfl
  let h1 := pos h (eq4929 r) rfl
  h1 h0.2

theorem seed17685 (r : Model) : Yes (asgn r) (seeds 17685) :=
  moveClause r 17685 (sparseMask 0xb722553) (by decide +kernel) fun h =>
  let h0 := neg h (eq5021 r) rfl
  let h1 := pos h (eq1466 r) rfl
  h1 h0.1

theorem seed17686 (r : Model) : Yes (asgn r) (seeds 17686) :=
  moveClause r 17686 (sparseMask 0x249e2553) (by decide +kernel) fun h =>
  let h0 := neg h (eq5021 r) rfl
  let h1 := pos h (eq4930 r) rfl
  h1 h0.2

theorem seed17687 (r : Model) : Yes (asgn r) (seeds 17687) :=
  moveClause r 17687 (sparseMask 0xb71249d2554) (by decide +kernel) fun h =>
  let h0 := pos h (eq5021 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq4930 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17688 (r : Model) : Yes (asgn r) (seeds 17688) :=
  moveClause r 17688 (sparseMask 0x8fe2555) (by decide +kernel) fun h =>
  let h0 := neg h (eq5022 r) rfl
  let h1 := pos h (eq1152 r) rfl
  h1 h0.1

theorem seed17689 (r : Model) : Yes (asgn r) (seeds 17689) :=
  moveClause r 17689 (sparseMask 0x24a02555) (by decide +kernel) fun h =>
  let h0 := neg h (eq5022 r) rfl
  let h1 := pos h (eq4931 r) rfl
  h1 h0.2

theorem seed17690 (r : Model) : Yes (asgn r) (seeds 17690) :=
  moveClause r 17690 (sparseMask 0x8fd249f2556) (by decide +kernel) fun h =>
  let h0 := pos h (eq5022 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq4931 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17691 (r : Model) : Yes (asgn r) (seeds 17691) :=
  moveClause r 17691 (sparseMask 0x9022557) (by decide +kernel) fun h =>
  let h0 := neg h (eq5023 r) rfl
  let h1 := pos h (eq1154 r) rfl
  h1 h0.1

theorem seed17692 (r : Model) : Yes (asgn r) (seeds 17692) :=
  moveClause r 17692 (sparseMask 0x24a22557) (by decide +kernel) fun h =>
  let h0 := neg h (eq5023 r) rfl
  let h1 := pos h (eq4932 r) rfl
  h1 h0.2

theorem seed17693 (r : Model) : Yes (asgn r) (seeds 17693) :=
  moveClause r 17693 (sparseMask 0x90124a12558) (by decide +kernel) fun h =>
  let h0 := pos h (eq5023 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq4932 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17694 (r : Model) : Yes (asgn r) (seeds 17694) :=
  moveClause r 17694 (sparseMask 0x9062559) (by decide +kernel) fun h =>
  let h0 := neg h (eq5024 r) rfl
  let h1 := pos h (eq1156 r) rfl
  h1 h0.1

theorem seed17695 (r : Model) : Yes (asgn r) (seeds 17695) :=
  moveClause r 17695 (sparseMask 0x24a42559) (by decide +kernel) fun h =>
  let h0 := neg h (eq5024 r) rfl
  let h1 := pos h (eq4933 r) rfl
  h1 h0.2

theorem seed17696 (r : Model) : Yes (asgn r) (seeds 17696) :=
  moveClause r 17696 (sparseMask 0x90524a3255a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5024 r) rfl
  let h1 := neg h (eq1156 r) rfl
  let h2 := neg h (eq4933 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17697 (r : Model) : Yes (asgn r) (seeds 17697) :=
  moveClause r 17697 (sparseMask 0x90a255b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5025 r) rfl
  let h1 := pos h (eq1158 r) rfl
  h1 h0.1

theorem seed17698 (r : Model) : Yes (asgn r) (seeds 17698) :=
  moveClause r 17698 (sparseMask 0x24a6255b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5025 r) rfl
  let h1 := pos h (eq4934 r) rfl
  h1 h0.2

theorem seed17699 (r : Model) : Yes (asgn r) (seeds 17699) :=
  moveClause r 17699 (sparseMask 0x90924a5255c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5025 r) rfl
  let h1 := neg h (eq1158 r) rfl
  let h2 := neg h (eq4934 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17700 (r : Model) : Yes (asgn r) (seeds 17700) :=
  moveClause r 17700 (sparseMask 0x910255d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5026 r) rfl
  let h1 := pos h (eq1161 r) rfl
  h1 h0.1

theorem seed17701 (r : Model) : Yes (asgn r) (seeds 17701) :=
  moveClause r 17701 (sparseMask 0x24aa255d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5026 r) rfl
  let h1 := pos h (eq4936 r) rfl
  h1 h0.2

theorem seed17702 (r : Model) : Yes (asgn r) (seeds 17702) :=
  moveClause r 17702 (sparseMask 0x90f24a9255e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5026 r) rfl
  let h1 := neg h (eq1161 r) rfl
  let h2 := neg h (eq4936 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17703 (r : Model) : Yes (asgn r) (seeds 17703) :=
  moveClause r 17703 (sparseMask 0x24a8254c254e25502552255425562558255a255c255e) (by decide +kernel) fun h =>
  let h0 := pos h (eq4935 r) rfl
  let h1 := pos h (eq5017 r) rfl
  let h2 := pos h (eq5018 r) rfl
  let h3 := pos h (eq5019 r) rfl
  let h4 := pos h (eq5020 r) rfl
  let h5 := pos h (eq5021 r) rfl
  let h6 := pos h (eq5022 r) rfl
  let h7 := pos h (eq5023 r) rfl
  let h8 := pos h (eq5024 r) rfl
  let h9 := pos h (eq5025 r) rfl
  let h10 := pos h (eq5026 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 3 (by decide)).2.2.2.2 9 (by decide) h0
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1 ⟨⟨b.2,b.1⟩,t⟩
    · exact h2 ⟨⟨b.2,b.1⟩,t⟩
    · exact h3 ⟨⟨b.2,b.1⟩,t⟩
    · exact h4 ⟨⟨b.2,b.1⟩,t⟩
    · exact h5 ⟨⟨b.2,b.1⟩,t⟩
    · exact h6 ⟨⟨b.2,b.1⟩,t⟩
    · exact h7 ⟨⟨b.2,b.1⟩,t⟩
    · exact h8 ⟨⟨b.2,b.1⟩,t⟩
    · exact h9 ⟨⟨b.2,b.1⟩,t⟩
    · exact r.q.gir 9 b.1
    · exact h10 ⟨⟨b.2,(swap r 10 9 b.1)⟩,t⟩

theorem seed17704 (r : Model) : Yes (asgn r) (seeds 17704) :=
  moveClause r 17704 (sparseMask 0x57249524a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4935 r) rfl
  let h1 := neg h (eq4926 r) rfl
  let h2 := neg h (eq45 r) rfl
  (r.wit 3 (by decide)).1 9 0 h0 h1 (swap r 0 9 h2)

theorem seed17705 (r : Model) : Yes (asgn r) (seeds 17705) :=
  moveClause r 17705 (sparseMask 0x21249724a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4935 r) rfl
  let h1 := neg h (eq4927 r) rfl
  let h2 := neg h (eq18 r) rfl
  (r.wit 3 (by decide)).1 9 1 h0 h1 (swap r 1 9 h2)

theorem seed17706 (r : Model) : Yes (asgn r) (seeds 17706) :=
  moveClause r 17706 (sparseMask 0x81249924a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4935 r) rfl
  let h1 := neg h (eq4928 r) rfl
  let h2 := neg h (eq66 r) rfl
  (r.wit 3 (by decide)).1 9 2 h0 h1 (swap r 2 9 h2)

theorem seed17707 (r : Model) : Yes (asgn r) (seeds 17707) :=
  moveClause r 17707 (sparseMask 0xf5249d24a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4935 r) rfl
  let h1 := neg h (eq4930 r) rfl
  let h2 := neg h (eq124 r) rfl
  (r.wit 3 (by decide)).1 9 4 h0 h1 (swap r 4 9 h2)

theorem seed17708 (r : Model) : Yes (asgn r) (seeds 17708) :=
  moveClause r 17708 (sparseMask 0x127249f24a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4935 r) rfl
  let h1 := neg h (eq4931 r) rfl
  let h2 := neg h (eq149 r) rfl
  (r.wit 3 (by decide)).1 9 5 h0 h1 (swap r 5 9 h2)

theorem seed17709 (r : Model) : Yes (asgn r) (seeds 17709) :=
  moveClause r 17709 (sparseMask 0x15324a124a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4935 r) rfl
  let h1 := neg h (eq4932 r) rfl
  let h2 := neg h (eq171 r) rfl
  (r.wit 3 (by decide)).1 9 6 h0 h1 (swap r 6 9 h2)

theorem seed17710 (r : Model) : Yes (asgn r) (seeds 17710) :=
  moveClause r 17710 (sparseMask 0x17924a324a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4935 r) rfl
  let h1 := neg h (eq4933 r) rfl
  let h2 := neg h (eq190 r) rfl
  (r.wit 3 (by decide)).1 9 7 h0 h1 (swap r 7 9 h2)

theorem seed17711 (r : Model) : Yes (asgn r) (seeds 17711) :=
  moveClause r 17711 (sparseMask 0x19924a524a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4935 r) rfl
  let h1 := neg h (eq4934 r) rfl
  let h2 := neg h (eq206 r) rfl
  (r.wit 3 (by decide)).1 9 8 h0 h1 (swap r 8 9 h2)

theorem seed17712 (r : Model) : Yes (asgn r) (seeds 17712) :=
  moveClause r 17712 (sparseMask 0x41f24a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4936 r) rfl
  let h1 := neg h (eq529 r) rfl
  (r.wit 3 (by decide)).2.2.2.1 10 h0 ⟨(swap r 3 10 h1.2),h1.1⟩

theorem seed17713 (r : Model) : Yes (asgn r) (seeds 17713) :=
  moveClause r 17713 (sparseMask 0xd924aa) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := pos h (eq4936 r) rfl
  h1 ((r.wit 3 (by decide)).2.2.1 10 h0)

theorem seed17714 (r : Model) : Yes (asgn r) (seeds 17714) :=
  moveClause r 17714 (sparseMask 0xccc255f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5027 r) rfl
  let h1 := pos h (eq1639 r) rfl
  h1 h0.1

theorem seed17715 (r : Model) : Yes (asgn r) (seeds 17715) :=
  moveClause r 17715 (sparseMask 0x2496255f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5027 r) rfl
  let h1 := pos h (eq4926 r) rfl
  h1 h0.2

theorem seed17716 (r : Model) : Yes (asgn r) (seeds 17716) :=
  moveClause r 17716 (sparseMask 0xccb24952560) (by decide +kernel) fun h =>
  let h0 := pos h (eq5027 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq4926 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17717 (r : Model) : Yes (asgn r) (seeds 17717) :=
  moveClause r 17717 (sparseMask 0xa4e2561) (by decide +kernel) fun h =>
  let h0 := neg h (eq5028 r) rfl
  let h1 := pos h (eq1320 r) rfl
  h1 h0.1

theorem seed17718 (r : Model) : Yes (asgn r) (seeds 17718) :=
  moveClause r 17718 (sparseMask 0x24982561) (by decide +kernel) fun h =>
  let h0 := neg h (eq5028 r) rfl
  let h1 := pos h (eq4927 r) rfl
  h1 h0.2

theorem seed17719 (r : Model) : Yes (asgn r) (seeds 17719) :=
  moveClause r 17719 (sparseMask 0xa4d24972562) (by decide +kernel) fun h =>
  let h0 := pos h (eq5028 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq4927 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17720 (r : Model) : Yes (asgn r) (seeds 17720) :=
  moveClause r 17720 (sparseMask 0xab42563) (by decide +kernel) fun h =>
  let h0 := neg h (eq5029 r) rfl
  let h1 := pos h (eq1371 r) rfl
  h1 h0.1

theorem seed17721 (r : Model) : Yes (asgn r) (seeds 17721) :=
  moveClause r 17721 (sparseMask 0x249a2563) (by decide +kernel) fun h =>
  let h0 := neg h (eq5029 r) rfl
  let h1 := pos h (eq4928 r) rfl
  h1 h0.2

theorem seed17722 (r : Model) : Yes (asgn r) (seeds 17722) :=
  moveClause r 17722 (sparseMask 0xab324992564) (by decide +kernel) fun h =>
  let h0 := pos h (eq5029 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq4928 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17723 (r : Model) : Yes (asgn r) (seeds 17723) :=
  moveClause r 17723 (sparseMask 0x249c2565) (by decide +kernel) fun h =>
  let h0 := neg h (eq5030 r) rfl
  let h1 := pos h (eq4929 r) rfl
  h1 h0.2

theorem seed17724 (r : Model) : Yes (asgn r) (seeds 17724) :=
  moveClause r 17724 (sparseMask 0xb762567) (by decide +kernel) fun h =>
  let h0 := neg h (eq5031 r) rfl
  let h1 := pos h (eq1468 r) rfl
  h1 h0.1

theorem seed17725 (r : Model) : Yes (asgn r) (seeds 17725) :=
  moveClause r 17725 (sparseMask 0x249e2567) (by decide +kernel) fun h =>
  let h0 := neg h (eq5031 r) rfl
  let h1 := pos h (eq4930 r) rfl
  h1 h0.2

theorem seed17726 (r : Model) : Yes (asgn r) (seeds 17726) :=
  moveClause r 17726 (sparseMask 0xb75249d2568) (by decide +kernel) fun h =>
  let h0 := pos h (eq5031 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq4930 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17727 (r : Model) : Yes (asgn r) (seeds 17727) :=
  moveClause r 17727 (sparseMask 0x9722569) (by decide +kernel) fun h =>
  let h0 := neg h (eq5032 r) rfl
  let h1 := pos h (eq1210 r) rfl
  h1 h0.1

theorem seed17728 (r : Model) : Yes (asgn r) (seeds 17728) :=
  moveClause r 17728 (sparseMask 0x24a02569) (by decide +kernel) fun h =>
  let h0 := neg h (eq5032 r) rfl
  let h1 := pos h (eq4931 r) rfl
  h1 h0.2

theorem seed17729 (r : Model) : Yes (asgn r) (seeds 17729) :=
  moveClause r 17729 (sparseMask 0x971249f256a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5032 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq4931 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17730 (r : Model) : Yes (asgn r) (seeds 17730) :=
  moveClause r 17730 (sparseMask 0x976256b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5033 r) rfl
  let h1 := pos h (eq1212 r) rfl
  h1 h0.1

theorem seed17731 (r : Model) : Yes (asgn r) (seeds 17731) :=
  moveClause r 17731 (sparseMask 0x24a2256b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5033 r) rfl
  let h1 := pos h (eq4932 r) rfl
  h1 h0.2

theorem seed17732 (r : Model) : Yes (asgn r) (seeds 17732) :=
  moveClause r 17732 (sparseMask 0x97524a1256c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5033 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq4932 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17733 (r : Model) : Yes (asgn r) (seeds 17733) :=
  moveClause r 17733 (sparseMask 0x97a256d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5034 r) rfl
  let h1 := pos h (eq1214 r) rfl
  h1 h0.1

theorem seed17734 (r : Model) : Yes (asgn r) (seeds 17734) :=
  moveClause r 17734 (sparseMask 0x24a4256d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5034 r) rfl
  let h1 := pos h (eq4933 r) rfl
  h1 h0.2

theorem seed17735 (r : Model) : Yes (asgn r) (seeds 17735) :=
  moveClause r 17735 (sparseMask 0x97924a3256e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5034 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq4933 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17736 (r : Model) : Yes (asgn r) (seeds 17736) :=
  moveClause r 17736 (sparseMask 0x97e256f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5035 r) rfl
  let h1 := pos h (eq1216 r) rfl
  h1 h0.1

theorem seed17737 (r : Model) : Yes (asgn r) (seeds 17737) :=
  moveClause r 17737 (sparseMask 0x24a6256f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5035 r) rfl
  let h1 := pos h (eq4934 r) rfl
  h1 h0.2

theorem seed17738 (r : Model) : Yes (asgn r) (seeds 17738) :=
  moveClause r 17738 (sparseMask 0x97d24a52570) (by decide +kernel) fun h =>
  let h0 := pos h (eq5035 r) rfl
  let h1 := neg h (eq1216 r) rfl
  let h2 := neg h (eq4934 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17739 (r : Model) : Yes (asgn r) (seeds 17739) :=
  moveClause r 17739 (sparseMask 0x9822571) (by decide +kernel) fun h =>
  let h0 := neg h (eq5036 r) rfl
  let h1 := pos h (eq1218 r) rfl
  h1 h0.1

theorem seed17740 (r : Model) : Yes (asgn r) (seeds 17740) :=
  moveClause r 17740 (sparseMask 0x24a82571) (by decide +kernel) fun h =>
  let h0 := neg h (eq5036 r) rfl
  let h1 := pos h (eq4935 r) rfl
  h1 h0.2

theorem seed17741 (r : Model) : Yes (asgn r) (seeds 17741) :=
  moveClause r 17741 (sparseMask 0x98124a72572) (by decide +kernel) fun h =>
  let h0 := pos h (eq5036 r) rfl
  let h1 := neg h (eq1218 r) rfl
  let h2 := neg h (eq4935 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17742 (r : Model) : Yes (asgn r) (seeds 17742) :=
  moveClause r 17742 (sparseMask 0x24aa25602562256425662568256a256c256e25702572) (by decide +kernel) fun h =>
  let h0 := pos h (eq4936 r) rfl
  let h1 := pos h (eq5027 r) rfl
  let h2 := pos h (eq5028 r) rfl
  let h3 := pos h (eq5029 r) rfl
  let h4 := pos h (eq5030 r) rfl
  let h5 := pos h (eq5031 r) rfl
  let h6 := pos h (eq5032 r) rfl
  let h7 := pos h (eq5033 r) rfl
  let h8 := pos h (eq5034 r) rfl
  let h9 := pos h (eq5035 r) rfl
  let h10 := pos h (eq5036 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 3 (by decide)).2.2.2.2 10 (by decide) h0
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1 ⟨⟨b.2,b.1⟩,t⟩
    · exact h2 ⟨⟨b.2,b.1⟩,t⟩
    · exact h3 ⟨⟨b.2,b.1⟩,t⟩
    · exact h4 ⟨⟨b.2,b.1⟩,t⟩
    · exact h5 ⟨⟨b.2,b.1⟩,t⟩
    · exact h6 ⟨⟨b.2,b.1⟩,t⟩
    · exact h7 ⟨⟨b.2,b.1⟩,t⟩
    · exact h8 ⟨⟨b.2,b.1⟩,t⟩
    · exact h9 ⟨⟨b.2,b.1⟩,t⟩
    · exact h10 ⟨⟨b.2,b.1⟩,t⟩
    · exact r.q.gir 10 b.1

theorem seed17743 (r : Model) : Yes (asgn r) (seeds 17743) :=
  moveClause r 17743 (sparseMask 0x61249524a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4936 r) rfl
  let h1 := neg h (eq4926 r) rfl
  let h2 := neg h (eq50 r) rfl
  (r.wit 3 (by decide)).1 10 0 h0 h1 (swap r 0 10 h2)

theorem seed17744 (r : Model) : Yes (asgn r) (seeds 17744) :=
  moveClause r 17744 (sparseMask 0x27249724a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4936 r) rfl
  let h1 := neg h (eq4927 r) rfl
  let h2 := neg h (eq21 r) rfl
  (r.wit 3 (by decide)).1 10 1 h0 h1 (swap r 1 10 h2)

theorem seed17745 (r : Model) : Yes (asgn r) (seeds 17745) :=
  moveClause r 17745 (sparseMask 0x85249924a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4936 r) rfl
  let h1 := neg h (eq4928 r) rfl
  let h2 := neg h (eq68 r) rfl
  (r.wit 3 (by decide)).1 10 2 h0 h1 (swap r 2 10 h2)

theorem seed17746 (r : Model) : Yes (asgn r) (seeds 17746) :=
  moveClause r 17746 (sparseMask 0xf9249d24a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4936 r) rfl
  let h1 := neg h (eq4930 r) rfl
  let h2 := neg h (eq126 r) rfl
  (r.wit 3 (by decide)).1 10 4 h0 h1 (swap r 4 10 h2)

theorem seed17747 (r : Model) : Yes (asgn r) (seeds 17747) :=
  moveClause r 17747 (sparseMask 0x12b249f24a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4936 r) rfl
  let h1 := neg h (eq4931 r) rfl
  let h2 := neg h (eq151 r) rfl
  (r.wit 3 (by decide)).1 10 5 h0 h1 (swap r 5 10 h2)

theorem seed17748 (r : Model) : Yes (asgn r) (seeds 17748) :=
  moveClause r 17748 (sparseMask 0x15724a124a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4936 r) rfl
  let h1 := neg h (eq4932 r) rfl
  let h2 := neg h (eq173 r) rfl
  (r.wit 3 (by decide)).1 10 6 h0 h1 (swap r 6 10 h2)

theorem seed17749 (r : Model) : Yes (asgn r) (seeds 17749) :=
  moveClause r 17749 (sparseMask 0x17d24a324a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4936 r) rfl
  let h1 := neg h (eq4933 r) rfl
  let h2 := neg h (eq192 r) rfl
  (r.wit 3 (by decide)).1 10 7 h0 h1 (swap r 7 10 h2)

theorem seed17750 (r : Model) : Yes (asgn r) (seeds 17750) :=
  moveClause r 17750 (sparseMask 0x19d24a524a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4936 r) rfl
  let h1 := neg h (eq4934 r) rfl
  let h2 := neg h (eq208 r) rfl
  (r.wit 3 (by decide)).1 10 8 h0 h1 (swap r 8 10 h2)

theorem seed17751 (r : Model) : Yes (asgn r) (seeds 17751) :=
  moveClause r 17751 (sparseMask 0x1b724a724a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4936 r) rfl
  let h1 := neg h (eq4935 r) rfl
  let h2 := neg h (eq221 r) rfl
  (r.wit 3 (by decide)).1 10 9 h0 h1 (swap r 9 10 h2)

theorem seed17752 (r : Model) : Yes (asgn r) (seeds 17752) :=
  moveClause r 17752 (sparseMask 0xe002480356045e0582059c05b405ca05de05ee) (by decide +kernel) fun h =>
  let h0 := pos h (eq113 r) rfl
  let h1 := pos h (eq293 r) rfl
  let h2 := pos h (eq428 r) rfl
  let h3 := pos h (eq560 r) rfl
  let h4 := pos h (eq706 r) rfl
  let h5 := pos h (eq719 r) rfl
  let h6 := pos h (eq731 r) rfl
  let h7 := pos h (eq742 r) rfl
  let h8 := pos h (eq752 r) rfl
  let h9 := pos h (eq760 r) rfl
  by
    obtain ⟨x,h⟩ := r.q.incoming 4
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h0 h
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · exact r.q.gir 4 (r.q.sub 4 4 h)
    · exact h4 h
    · exact h5 h
    · exact h6 h
    · exact h7 h
    · exact h8 h
    · exact h9 h

theorem seed17753 (r : Model) : Yes (asgn r) (seeds 17753) :=
  moveClause r 17753 (sparseMask 0xe4024c035a04620508050e0514051a05200526) (by decide +kernel) fun h =>
  let h0 := pos h (eq115 r) rfl
  let h1 := pos h (eq295 r) rfl
  let h2 := pos h (eq430 r) rfl
  let h3 := pos h (eq562 r) rfl
  let h4 := pos h (eq645 r) rfl
  let h5 := pos h (eq648 r) rfl
  let h6 := pos h (eq651 r) rfl
  let h7 := pos h (eq654 r) rfl
  let h8 := pos h (eq657 r) rfl
  let h9 := pos h (eq660 r) rfl
  by
    obtain ⟨x,h⟩ := r.q.sinkOut 4 (by decide)
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h0 h
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · exact r.q.gir 4 (r.q.sub 4 4 h)
    · exact h4 h
    · exact h5 h
    · exact h6 h
    · exact h7 h
    · exact h8 h
    · exact h9 h

theorem seed17754 (r : Model) : Yes (asgn r) (seeds 17754) :=
  moveClause r 17754 (sparseMask 0x257b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5041 r) rfl
  (r.wit 4 (by decide)).2.1 h0

theorem seed17755 (r : Model) : Yes (asgn r) (seeds 17755) :=
  moveClause r 17755 (sparseMask 0xb232573) (by decide +kernel) fun h =>
  let h0 := neg h (eq5037 r) rfl
  let h1 := neg h (eq1427 r) rfl
  (r.wit 4 (by decide)).2.2.2.1 0 h0 ⟨h1.2,h1.1⟩

theorem seed17756 (r : Model) : Yes (asgn r) (seeds 17756) :=
  moveClause r 17756 (sparseMask 0xa502589) (by decide +kernel) fun h =>
  let h0 := neg h (eq5048 r) rfl
  let h1 := pos h (eq1321 r) rfl
  h1 h0.1

theorem seed17757 (r : Model) : Yes (asgn r) (seeds 17757) :=
  moveClause r 17757 (sparseMask 0x25762589) (by decide +kernel) fun h =>
  let h0 := neg h (eq5048 r) rfl
  let h1 := pos h (eq5038 r) rfl
  h1 h0.2

theorem seed17758 (r : Model) : Yes (asgn r) (seeds 17758) :=
  moveClause r 17758 (sparseMask 0xa4f2575258a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5048 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq5038 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17759 (r : Model) : Yes (asgn r) (seeds 17759) :=
  moveClause r 17759 (sparseMask 0x9d2258b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5049 r) rfl
  let h1 := pos h (eq1258 r) rfl
  h1 h0.1

theorem seed17760 (r : Model) : Yes (asgn r) (seeds 17760) :=
  moveClause r 17760 (sparseMask 0x2578258b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5049 r) rfl
  let h1 := pos h (eq5039 r) rfl
  h1 h0.2

theorem seed17761 (r : Model) : Yes (asgn r) (seeds 17761) :=
  moveClause r 17761 (sparseMask 0x9d12577258c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5049 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq5039 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17762 (r : Model) : Yes (asgn r) (seeds 17762) :=
  moveClause r 17762 (sparseMask 0x9ea258d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5050 r) rfl
  let h1 := pos h (eq1270 r) rfl
  h1 h0.1

theorem seed17763 (r : Model) : Yes (asgn r) (seeds 17763) :=
  moveClause r 17763 (sparseMask 0x257a258d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5050 r) rfl
  let h1 := pos h (eq5040 r) rfl
  h1 h0.2

theorem seed17764 (r : Model) : Yes (asgn r) (seeds 17764) :=
  moveClause r 17764 (sparseMask 0x9e92579258e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5050 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq5040 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17765 (r : Model) : Yes (asgn r) (seeds 17765) :=
  moveClause r 17765 (sparseMask 0x257c258f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5051 r) rfl
  let h1 := pos h (eq5041 r) rfl
  h1 h0.2

theorem seed17766 (r : Model) : Yes (asgn r) (seeds 17766) :=
  moveClause r 17766 (sparseMask 0x342591) (by decide +kernel) fun h =>
  let h0 := neg h (eq5052 r) rfl
  let h1 := pos h (eq27 r) rfl
  h1 h0.1

theorem seed17767 (r : Model) : Yes (asgn r) (seeds 17767) :=
  moveClause r 17767 (sparseMask 0x257e2591) (by decide +kernel) fun h =>
  let h0 := neg h (eq5052 r) rfl
  let h1 := pos h (eq5042 r) rfl
  h1 h0.2

theorem seed17768 (r : Model) : Yes (asgn r) (seeds 17768) :=
  moveClause r 17768 (sparseMask 0x33257d2592) (by decide +kernel) fun h =>
  let h0 := pos h (eq5052 r) rfl
  let h1 := neg h (eq27 r) rfl
  let h2 := neg h (eq5042 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17769 (r : Model) : Yes (asgn r) (seeds 17769) :=
  moveClause r 17769 (sparseMask 0x3e2593) (by decide +kernel) fun h =>
  let h0 := neg h (eq5053 r) rfl
  let h1 := pos h (eq32 r) rfl
  h1 h0.1

theorem seed17770 (r : Model) : Yes (asgn r) (seeds 17770) :=
  moveClause r 17770 (sparseMask 0x25802593) (by decide +kernel) fun h =>
  let h0 := neg h (eq5053 r) rfl
  let h1 := pos h (eq5043 r) rfl
  h1 h0.2

theorem seed17771 (r : Model) : Yes (asgn r) (seeds 17771) :=
  moveClause r 17771 (sparseMask 0x3d257f2594) (by decide +kernel) fun h =>
  let h0 := pos h (eq5053 r) rfl
  let h1 := neg h (eq32 r) rfl
  let h2 := neg h (eq5043 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17772 (r : Model) : Yes (asgn r) (seeds 17772) :=
  moveClause r 17772 (sparseMask 0x482595) (by decide +kernel) fun h =>
  let h0 := neg h (eq5054 r) rfl
  let h1 := pos h (eq37 r) rfl
  h1 h0.1

theorem seed17773 (r : Model) : Yes (asgn r) (seeds 17773) :=
  moveClause r 17773 (sparseMask 0x25822595) (by decide +kernel) fun h =>
  let h0 := neg h (eq5054 r) rfl
  let h1 := pos h (eq5044 r) rfl
  h1 h0.2

theorem seed17774 (r : Model) : Yes (asgn r) (seeds 17774) :=
  moveClause r 17774 (sparseMask 0x4725812596) (by decide +kernel) fun h =>
  let h0 := pos h (eq5054 r) rfl
  let h1 := neg h (eq37 r) rfl
  let h2 := neg h (eq5044 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17775 (r : Model) : Yes (asgn r) (seeds 17775) :=
  moveClause r 17775 (sparseMask 0x522597) (by decide +kernel) fun h =>
  let h0 := neg h (eq5055 r) rfl
  let h1 := pos h (eq42 r) rfl
  h1 h0.1

theorem seed17776 (r : Model) : Yes (asgn r) (seeds 17776) :=
  moveClause r 17776 (sparseMask 0x25842597) (by decide +kernel) fun h =>
  let h0 := neg h (eq5055 r) rfl
  let h1 := pos h (eq5045 r) rfl
  h1 h0.2

theorem seed17777 (r : Model) : Yes (asgn r) (seeds 17777) :=
  moveClause r 17777 (sparseMask 0x5125832598) (by decide +kernel) fun h =>
  let h0 := pos h (eq5055 r) rfl
  let h1 := neg h (eq42 r) rfl
  let h2 := neg h (eq5045 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17778 (r : Model) : Yes (asgn r) (seeds 17778) :=
  moveClause r 17778 (sparseMask 0x5c2599) (by decide +kernel) fun h =>
  let h0 := neg h (eq5056 r) rfl
  let h1 := pos h (eq47 r) rfl
  h1 h0.1

theorem seed17779 (r : Model) : Yes (asgn r) (seeds 17779) :=
  moveClause r 17779 (sparseMask 0x25862599) (by decide +kernel) fun h =>
  let h0 := neg h (eq5056 r) rfl
  let h1 := pos h (eq5046 r) rfl
  h1 h0.2

theorem seed17780 (r : Model) : Yes (asgn r) (seeds 17780) :=
  moveClause r 17780 (sparseMask 0x5b2585259a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5056 r) rfl
  let h1 := neg h (eq47 r) rfl
  let h2 := neg h (eq5046 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17781 (r : Model) : Yes (asgn r) (seeds 17781) :=
  moveClause r 17781 (sparseMask 0x66259b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5057 r) rfl
  let h1 := pos h (eq52 r) rfl
  h1 h0.1

theorem seed17782 (r : Model) : Yes (asgn r) (seeds 17782) :=
  moveClause r 17782 (sparseMask 0x2588259b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5057 r) rfl
  let h1 := pos h (eq5047 r) rfl
  h1 h0.2

theorem seed17783 (r : Model) : Yes (asgn r) (seeds 17783) :=
  moveClause r 17783 (sparseMask 0x652587259c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5057 r) rfl
  let h1 := neg h (eq52 r) rfl
  let h2 := neg h (eq5047 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17784 (r : Model) : Yes (asgn r) (seeds 17784) :=
  moveClause r 17784 (sparseMask 0x2574258a258c258e25902592259425962598259a259c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5037 r) rfl
  let h1 := pos h (eq5048 r) rfl
  let h2 := pos h (eq5049 r) rfl
  let h3 := pos h (eq5050 r) rfl
  let h4 := pos h (eq5051 r) rfl
  let h5 := pos h (eq5052 r) rfl
  let h6 := pos h (eq5053 r) rfl
  let h7 := pos h (eq5054 r) rfl
  let h8 := pos h (eq5055 r) rfl
  let h9 := pos h (eq5056 r) rfl
  let h10 := pos h (eq5057 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 4 (by decide)).2.2.2.2 0 (by decide) h0
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact r.q.gir 0 b.1
    · exact h1 ⟨⟨b.2,(swap r 1 0 b.1)⟩,t⟩
    · exact h2 ⟨⟨b.2,(swap r 2 0 b.1)⟩,t⟩
    · exact h3 ⟨⟨b.2,(swap r 3 0 b.1)⟩,t⟩
    · exact h4 ⟨⟨b.2,(swap r 4 0 b.1)⟩,t⟩
    · exact h5 ⟨⟨b.2,(swap r 5 0 b.1)⟩,t⟩
    · exact h6 ⟨⟨b.2,(swap r 6 0 b.1)⟩,t⟩
    · exact h7 ⟨⟨b.2,(swap r 7 0 b.1)⟩,t⟩
    · exact h8 ⟨⟨b.2,(swap r 8 0 b.1)⟩,t⟩
    · exact h9 ⟨⟨b.2,(swap r 9 0 b.1)⟩,t⟩
    · exact h10 ⟨⟨b.2,(swap r 10 0 b.1)⟩,t⟩

theorem seed17785 (r : Model) : Yes (asgn r) (seeds 17785) :=
  moveClause r 17785 (sparseMask 0xa0d2575) (by decide +kernel) fun h =>
  let h0 := neg h (eq5038 r) rfl
  let h1 := neg h (eq1288 r) rfl
  (r.wit 4 (by decide)).2.2.2.1 1 h0 ⟨h1.2,h1.1⟩

theorem seed17786 (r : Model) : Yes (asgn r) (seeds 17786) :=
  moveClause r 17786 (sparseMask 0x9e2259d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5058 r) rfl
  let h1 := pos h (eq1266 r) rfl
  h1 h0.1

theorem seed17787 (r : Model) : Yes (asgn r) (seeds 17787) :=
  moveClause r 17787 (sparseMask 0x2574259d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5058 r) rfl
  let h1 := pos h (eq5037 r) rfl
  h1 h0.2

theorem seed17788 (r : Model) : Yes (asgn r) (seeds 17788) :=
  moveClause r 17788 (sparseMask 0x9e12573259e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5058 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq5037 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17789 (r : Model) : Yes (asgn r) (seeds 17789) :=
  moveClause r 17789 (sparseMask 0xa60259f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5059 r) rfl
  let h1 := pos h (eq1329 r) rfl
  h1 h0.1

theorem seed17790 (r : Model) : Yes (asgn r) (seeds 17790) :=
  moveClause r 17790 (sparseMask 0x2578259f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5059 r) rfl
  let h1 := pos h (eq5039 r) rfl
  h1 h0.2

theorem seed17791 (r : Model) : Yes (asgn r) (seeds 17791) :=
  moveClause r 17791 (sparseMask 0xa5f257725a0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5059 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq5039 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17792 (r : Model) : Yes (asgn r) (seeds 17792) :=
  moveClause r 17792 (sparseMask 0xac425a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5060 r) rfl
  let h1 := pos h (eq1379 r) rfl
  h1 h0.1

theorem seed17793 (r : Model) : Yes (asgn r) (seeds 17793) :=
  moveClause r 17793 (sparseMask 0x257a25a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5060 r) rfl
  let h1 := pos h (eq5040 r) rfl
  h1 h0.2

theorem seed17794 (r : Model) : Yes (asgn r) (seeds 17794) :=
  moveClause r 17794 (sparseMask 0xac3257925a2) (by decide +kernel) fun h =>
  let h0 := pos h (eq5060 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq5040 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17795 (r : Model) : Yes (asgn r) (seeds 17795) :=
  moveClause r 17795 (sparseMask 0x257c25a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5061 r) rfl
  let h1 := pos h (eq5041 r) rfl
  h1 h0.2

theorem seed17796 (r : Model) : Yes (asgn r) (seeds 17796) :=
  moveClause r 17796 (sparseMask 0x1e025a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5062 r) rfl
  let h1 := pos h (eq241 r) rfl
  h1 h0.1

theorem seed17797 (r : Model) : Yes (asgn r) (seeds 17797) :=
  moveClause r 17797 (sparseMask 0x257e25a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5062 r) rfl
  let h1 := pos h (eq5042 r) rfl
  h1 h0.2

theorem seed17798 (r : Model) : Yes (asgn r) (seeds 17798) :=
  moveClause r 17798 (sparseMask 0x1df257d25a6) (by decide +kernel) fun h =>
  let h0 := pos h (eq5062 r) rfl
  let h1 := neg h (eq241 r) rfl
  let h2 := neg h (eq5042 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17799 (r : Model) : Yes (asgn r) (seeds 17799) :=
  moveClause r 17799 (sparseMask 0x1e625a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5063 r) rfl
  let h1 := pos h (eq244 r) rfl
  h1 h0.1

theorem seed17800 (r : Model) : Yes (asgn r) (seeds 17800) :=
  moveClause r 17800 (sparseMask 0x258025a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5063 r) rfl
  let h1 := pos h (eq5043 r) rfl
  h1 h0.2

theorem seed17801 (r : Model) : Yes (asgn r) (seeds 17801) :=
  moveClause r 17801 (sparseMask 0x1e5257f25a8) (by decide +kernel) fun h =>
  let h0 := pos h (eq5063 r) rfl
  let h1 := neg h (eq244 r) rfl
  let h2 := neg h (eq5043 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17802 (r : Model) : Yes (asgn r) (seeds 17802) :=
  moveClause r 17802 (sparseMask 0x1ec25a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5064 r) rfl
  let h1 := pos h (eq247 r) rfl
  h1 h0.1

theorem seed17803 (r : Model) : Yes (asgn r) (seeds 17803) :=
  moveClause r 17803 (sparseMask 0x258225a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5064 r) rfl
  let h1 := pos h (eq5044 r) rfl
  h1 h0.2

theorem seed17804 (r : Model) : Yes (asgn r) (seeds 17804) :=
  moveClause r 17804 (sparseMask 0x1eb258125aa) (by decide +kernel) fun h =>
  let h0 := pos h (eq5064 r) rfl
  let h1 := neg h (eq247 r) rfl
  let h2 := neg h (eq5044 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17805 (r : Model) : Yes (asgn r) (seeds 17805) :=
  moveClause r 17805 (sparseMask 0x1f225ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq5065 r) rfl
  let h1 := pos h (eq250 r) rfl
  h1 h0.1

theorem seed17806 (r : Model) : Yes (asgn r) (seeds 17806) :=
  moveClause r 17806 (sparseMask 0x258425ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq5065 r) rfl
  let h1 := pos h (eq5045 r) rfl
  h1 h0.2

theorem seed17807 (r : Model) : Yes (asgn r) (seeds 17807) :=
  moveClause r 17807 (sparseMask 0x1f1258325ac) (by decide +kernel) fun h =>
  let h0 := pos h (eq5065 r) rfl
  let h1 := neg h (eq250 r) rfl
  let h2 := neg h (eq5045 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17808 (r : Model) : Yes (asgn r) (seeds 17808) :=
  moveClause r 17808 (sparseMask 0x1f825ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq5066 r) rfl
  let h1 := pos h (eq253 r) rfl
  h1 h0.1

theorem seed17809 (r : Model) : Yes (asgn r) (seeds 17809) :=
  moveClause r 17809 (sparseMask 0x258625ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq5066 r) rfl
  let h1 := pos h (eq5046 r) rfl
  h1 h0.2

theorem seed17810 (r : Model) : Yes (asgn r) (seeds 17810) :=
  moveClause r 17810 (sparseMask 0x1f7258525ae) (by decide +kernel) fun h =>
  let h0 := pos h (eq5066 r) rfl
  let h1 := neg h (eq253 r) rfl
  let h2 := neg h (eq5046 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17811 (r : Model) : Yes (asgn r) (seeds 17811) :=
  moveClause r 17811 (sparseMask 0x1fe25af) (by decide +kernel) fun h =>
  let h0 := neg h (eq5067 r) rfl
  let h1 := pos h (eq256 r) rfl
  h1 h0.1

theorem seed17812 (r : Model) : Yes (asgn r) (seeds 17812) :=
  moveClause r 17812 (sparseMask 0x258825af) (by decide +kernel) fun h =>
  let h0 := neg h (eq5067 r) rfl
  let h1 := pos h (eq5047 r) rfl
  h1 h0.2

theorem seed17813 (r : Model) : Yes (asgn r) (seeds 17813) :=
  moveClause r 17813 (sparseMask 0x1fd258725b0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5067 r) rfl
  let h1 := neg h (eq256 r) rfl
  let h2 := neg h (eq5047 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17814 (r : Model) : Yes (asgn r) (seeds 17814) :=
  moveClause r 17814 (sparseMask 0x2576259e25a025a225a425a625a825aa25ac25ae25b0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5038 r) rfl
  let h1 := pos h (eq5058 r) rfl
  let h2 := pos h (eq5059 r) rfl
  let h3 := pos h (eq5060 r) rfl
  let h4 := pos h (eq5061 r) rfl
  let h5 := pos h (eq5062 r) rfl
  let h6 := pos h (eq5063 r) rfl
  let h7 := pos h (eq5064 r) rfl
  let h8 := pos h (eq5065 r) rfl
  let h9 := pos h (eq5066 r) rfl
  let h10 := pos h (eq5067 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 4 (by decide)).2.2.2.2 1 (by decide) h0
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

theorem seed17815 (r : Model) : Yes (asgn r) (seeds 17815) :=
  moveClause r 17815 (sparseMask 0x325732575) (by decide +kernel) fun h =>
  let h0 := neg h (eq5038 r) rfl
  let h1 := neg h (eq5037 r) rfl
  let h2 := neg h (eq3 r) rfl
  (r.wit 4 (by decide)).1 1 0 h0 h1 (swap r 0 1 h2)

theorem seed17816 (r : Model) : Yes (asgn r) (seeds 17816) :=
  moveClause r 17816 (sparseMask 0xa7d2577) (by decide +kernel) fun h =>
  let h0 := neg h (eq5039 r) rfl
  let h1 := neg h (eq1344 r) rfl
  (r.wit 4 (by decide)).2.2.2.1 2 h0 ⟨h1.2,h1.1⟩

theorem seed17817 (r : Model) : Yes (asgn r) (seeds 17817) :=
  moveClause r 17817 (sparseMask 0xa5e25b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5068 r) rfl
  let h1 := pos h (eq1328 r) rfl
  h1 h0.1

theorem seed17818 (r : Model) : Yes (asgn r) (seeds 17818) :=
  moveClause r 17818 (sparseMask 0x257425b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5068 r) rfl
  let h1 := pos h (eq5037 r) rfl
  h1 h0.2

theorem seed17819 (r : Model) : Yes (asgn r) (seeds 17819) :=
  moveClause r 17819 (sparseMask 0xa5d257325b2) (by decide +kernel) fun h =>
  let h0 := pos h (eq5068 r) rfl
  let h1 := neg h (eq1328 r) rfl
  let h2 := neg h (eq5037 r) rfl
  h0 ⟨h1,h2⟩

end ElevenFiveSAT
