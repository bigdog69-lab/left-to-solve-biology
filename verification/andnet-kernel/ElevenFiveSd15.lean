import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed2700 (r : Model) : Yes (asgn r) (seeds 2700) :=
  moveClause r 2700 (sparseMask 0x6fa072b) (by decide +kernel) fun h =>
  let h0 := neg h (eq919 r) rfl
  let h1 := pos h (eq894 r) rfl
  h1 h0.2

theorem seed2701 (r : Model) : Yes (asgn r) (seeds 2701) :=
  moveClause r 2701 (sparseMask 0x9b06f9072c) (by decide +kernel) fun h =>
  let h0 := pos h (eq919 r) rfl
  let h1 := neg h (eq79 r) rfl
  let h2 := neg h (eq894 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2702 (r : Model) : Yes (asgn r) (seeds 2702) :=
  moveClause r 2702 (sparseMask 0xa0072d) (by decide +kernel) fun h =>
  let h0 := neg h (eq920 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.1

theorem seed2703 (r : Model) : Yes (asgn r) (seeds 2703) :=
  moveClause r 2703 (sparseMask 0x700072d) (by decide +kernel) fun h =>
  let h0 := neg h (eq920 r) rfl
  let h1 := pos h (eq897 r) rfl
  h1 h0.2

theorem seed2704 (r : Model) : Yes (asgn r) (seeds 2704) :=
  moveClause r 2704 (sparseMask 0x9f06ff072e) (by decide +kernel) fun h =>
  let h0 := pos h (eq920 r) rfl
  let h1 := neg h (eq81 r) rfl
  let h2 := neg h (eq897 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2705 (r : Model) : Yes (asgn r) (seeds 2705) :=
  moveClause r 2705 (sparseMask 0x72d072f) (by decide +kernel) fun h =>
  let h0 := neg h (eq921 r) rfl
  let h1 := neg h (eq920 r) rfl
  h0.1 h1

theorem seed2706 (r : Model) : Yes (asgn r) (seeds 2706) :=
  moveClause r 2706 (sparseMask 0x72b072f) (by decide +kernel) fun h =>
  let h0 := neg h (eq921 r) rfl
  let h1 := neg h (eq919 r) rfl
  h0.2.1 h1

theorem seed2707 (r : Model) : Yes (asgn r) (seeds 2707) :=
  moveClause r 2707 (sparseMask 0x729072f) (by decide +kernel) fun h =>
  let h0 := neg h (eq921 r) rfl
  let h1 := neg h (eq918 r) rfl
  h0.2.2.1 h1

theorem seed2708 (r : Model) : Yes (asgn r) (seeds 2708) :=
  moveClause r 2708 (sparseMask 0x727072f) (by decide +kernel) fun h =>
  let h0 := neg h (eq921 r) rfl
  let h1 := neg h (eq917 r) rfl
  h0.2.2.2.1 h1

theorem seed2709 (r : Model) : Yes (asgn r) (seeds 2709) :=
  moveClause r 2709 (sparseMask 0x725072f) (by decide +kernel) fun h =>
  let h0 := neg h (eq921 r) rfl
  let h1 := neg h (eq916 r) rfl
  h0.2.2.2.2 h1

theorem seed2710 (r : Model) : Yes (asgn r) (seeds 2710) :=
  moveClause r 2710 (sparseMask 0x7260728072a072c072e0730) (by decide +kernel) fun h =>
  let h0 := pos h (eq921 r) rfl
  let h1 := pos h (eq920 r) rfl
  let h2 := pos h (eq919 r) rfl
  let h3 := pos h (eq918 r) rfl
  let h4 := pos h (eq917 r) rfl
  let h5 := pos h (eq916 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed2711 (r : Model) : Yes (asgn r) (seeds 2711) :=
  moveClause r 2711 (sparseMask 0x3910730) (by decide +kernel) fun h =>
  let h0 := neg h (eq458 r) rfl
  let h1 := pos h (eq921 r) rfl
  h1 ⟨(fun x : q920 r => r.q.back 6 2 10 h0 x.1 ⟨(swap r 6 10 x.2.2),x.2.1⟩),(fun x : q919 r => r.q.back 6 2 9 h0 x.1 ⟨(swap r 6 9 x.2.2),x.2.1⟩),(fun x : q918 r => r.q.back 6 2 8 h0 x.1 ⟨(swap r 6 8 x.2.2),x.2.1⟩),(fun x : q917 r => r.q.back 6 2 7 h0 x.1 ⟨(swap r 6 7 x.2.2),x.2.1⟩),(fun x : q916 r => r.q.back 6 2 5 h0 x.1 ⟨x.2.2,x.2.1⟩)⟩

theorem seed2712 (r : Model) : Yes (asgn r) (seeds 2712) :=
  moveClause r 2712 (sparseMask 0xb00499) (by decide +kernel) fun h =>
  let h0 := neg h (eq590 r) rfl
  let h1 := pos h (eq89 r) rfl
  h1 (swap r 6 3 (r.q.sub 6 3 h0))

theorem seed2713 (r : Model) : Yes (asgn r) (seeds 2713) :=
  moveClause r 2713 (sparseMask 0x4050499) (by decide +kernel) fun h =>
  let h0 := neg h (eq590 r) rfl
  let h1 := neg h (eq516 r) rfl
  r.q.asymm 6 3 h0 h1

theorem seed2714 (r : Model) : Yes (asgn r) (seeds 2714) :=
  moveClause r 2714 (sparseMask 0xaf00c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq89 r) rfl
  r.q.gap 6 3 h0 (swap r 3 6 h1)

theorem seed2715 (r : Model) : Yes (asgn r) (seeds 2715) :=
  moveClause r 2715 (sparseMask 0xb40731) (by decide +kernel) fun h =>
  let h0 := neg h (eq922 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.1

theorem seed2716 (r : Model) : Yes (asgn r) (seeds 2716) :=
  moveClause r 2716 (sparseMask 0x15e0731) (by decide +kernel) fun h =>
  let h0 := neg h (eq922 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2

theorem seed2717 (r : Model) : Yes (asgn r) (seeds 2717) :=
  moveClause r 2717 (sparseMask 0xb3015d0732) (by decide +kernel) fun h =>
  let h0 := pos h (eq922 r) rfl
  let h1 := neg h (eq91 r) rfl
  let h2 := neg h (eq176 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2718 (r : Model) : Yes (asgn r) (seeds 2718) :=
  moveClause r 2718 (sparseMask 0xb80733) (by decide +kernel) fun h =>
  let h0 := neg h (eq923 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.1

theorem seed2719 (r : Model) : Yes (asgn r) (seeds 2719) :=
  moveClause r 2719 (sparseMask 0x1620733) (by decide +kernel) fun h =>
  let h0 := neg h (eq923 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2

theorem seed2720 (r : Model) : Yes (asgn r) (seeds 2720) :=
  moveClause r 2720 (sparseMask 0xb701610734) (by decide +kernel) fun h =>
  let h0 := pos h (eq923 r) rfl
  let h1 := neg h (eq93 r) rfl
  let h2 := neg h (eq178 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2721 (r : Model) : Yes (asgn r) (seeds 2721) :=
  moveClause r 2721 (sparseMask 0xbc0735) (by decide +kernel) fun h =>
  let h0 := neg h (eq924 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.1

theorem seed2722 (r : Model) : Yes (asgn r) (seeds 2722) :=
  moveClause r 2722 (sparseMask 0x1660735) (by decide +kernel) fun h =>
  let h0 := neg h (eq924 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2

theorem seed2723 (r : Model) : Yes (asgn r) (seeds 2723) :=
  moveClause r 2723 (sparseMask 0xbb01650736) (by decide +kernel) fun h =>
  let h0 := pos h (eq924 r) rfl
  let h1 := neg h (eq95 r) rfl
  let h2 := neg h (eq180 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2724 (r : Model) : Yes (asgn r) (seeds 2724) :=
  moveClause r 2724 (sparseMask 0xc00737) (by decide +kernel) fun h =>
  let h0 := neg h (eq925 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.1

theorem seed2725 (r : Model) : Yes (asgn r) (seeds 2725) :=
  moveClause r 2725 (sparseMask 0x16a0737) (by decide +kernel) fun h =>
  let h0 := neg h (eq925 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2

theorem seed2726 (r : Model) : Yes (asgn r) (seeds 2726) :=
  moveClause r 2726 (sparseMask 0xbf01690738) (by decide +kernel) fun h =>
  let h0 := pos h (eq925 r) rfl
  let h1 := neg h (eq97 r) rfl
  let h2 := neg h (eq182 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2727 (r : Model) : Yes (asgn r) (seeds 2727) :=
  moveClause r 2727 (sparseMask 0x7370739) (by decide +kernel) fun h =>
  let h0 := neg h (eq926 r) rfl
  let h1 := neg h (eq925 r) rfl
  h0.1 h1

theorem seed2728 (r : Model) : Yes (asgn r) (seeds 2728) :=
  moveClause r 2728 (sparseMask 0x7350739) (by decide +kernel) fun h =>
  let h0 := neg h (eq926 r) rfl
  let h1 := neg h (eq924 r) rfl
  h0.2.1 h1

theorem seed2729 (r : Model) : Yes (asgn r) (seeds 2729) :=
  moveClause r 2729 (sparseMask 0x7330739) (by decide +kernel) fun h =>
  let h0 := neg h (eq926 r) rfl
  let h1 := neg h (eq923 r) rfl
  h0.2.2.1 h1

theorem seed2730 (r : Model) : Yes (asgn r) (seeds 2730) :=
  moveClause r 2730 (sparseMask 0x7310739) (by decide +kernel) fun h =>
  let h0 := neg h (eq926 r) rfl
  let h1 := neg h (eq922 r) rfl
  h0.2.2.2 h1

theorem seed2731 (r : Model) : Yes (asgn r) (seeds 2731) :=
  moveClause r 2731 (sparseMask 0x732073407360738073a) (by decide +kernel) fun h =>
  let h0 := pos h (eq926 r) rfl
  let h1 := pos h (eq925 r) rfl
  let h2 := pos h (eq924 r) rfl
  let h3 := pos h (eq923 r) rfl
  let h4 := pos h (eq922 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed2732 (r : Model) : Yes (asgn r) (seeds 2732) :=
  moveClause r 2732 (sparseMask 0x499073a) (by decide +kernel) fun h =>
  let h0 := neg h (eq590 r) rfl
  let h1 := pos h (eq926 r) rfl
  h1 ⟨(fun x : q925 r => r.q.forward 6 3 10 h0 x.2 (swap r 3 10 x.1)),(fun x : q924 r => r.q.forward 6 3 9 h0 x.2 (swap r 3 9 x.1)),(fun x : q923 r => r.q.forward 6 3 8 h0 x.2 (swap r 3 8 x.1)),(fun x : q922 r => r.q.forward 6 3 7 h0 x.2 (swap r 3 7 x.1))⟩

theorem seed2733 (r : Model) : Yes (asgn r) (seeds 2733) :=
  moveClause r 2733 (sparseMask 0xc6073b) (by decide +kernel) fun h =>
  let h0 := neg h (eq927 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.1

theorem seed2734 (r : Model) : Yes (asgn r) (seeds 2734) :=
  moveClause r 2734 (sparseMask 0x6e8073b) (by decide +kernel) fun h =>
  let h0 := neg h (eq927 r) rfl
  let h1 := pos h (eq885 r) rfl
  h1 h0.2

theorem seed2735 (r : Model) : Yes (asgn r) (seeds 2735) :=
  moveClause r 2735 (sparseMask 0xc506e7073c) (by decide +kernel) fun h =>
  let h0 := pos h (eq927 r) rfl
  let h1 := neg h (eq100 r) rfl
  let h2 := neg h (eq885 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2736 (r : Model) : Yes (asgn r) (seeds 2736) :=
  moveClause r 2736 (sparseMask 0xce073d) (by decide +kernel) fun h =>
  let h0 := neg h (eq928 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.1

theorem seed2737 (r : Model) : Yes (asgn r) (seeds 2737) :=
  moveClause r 2737 (sparseMask 0x6ee073d) (by decide +kernel) fun h =>
  let h0 := neg h (eq928 r) rfl
  let h1 := pos h (eq888 r) rfl
  h1 h0.2

theorem seed2738 (r : Model) : Yes (asgn r) (seeds 2738) :=
  moveClause r 2738 (sparseMask 0xcd06ed073e) (by decide +kernel) fun h =>
  let h0 := pos h (eq928 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq888 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2739 (r : Model) : Yes (asgn r) (seeds 2739) :=
  moveClause r 2739 (sparseMask 0xd2073f) (by decide +kernel) fun h =>
  let h0 := neg h (eq929 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.1

theorem seed2740 (r : Model) : Yes (asgn r) (seeds 2740) :=
  moveClause r 2740 (sparseMask 0x6f4073f) (by decide +kernel) fun h =>
  let h0 := neg h (eq929 r) rfl
  let h1 := pos h (eq891 r) rfl
  h1 h0.2

theorem seed2741 (r : Model) : Yes (asgn r) (seeds 2741) :=
  moveClause r 2741 (sparseMask 0xd106f30740) (by decide +kernel) fun h =>
  let h0 := pos h (eq929 r) rfl
  let h1 := neg h (eq106 r) rfl
  let h2 := neg h (eq891 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2742 (r : Model) : Yes (asgn r) (seeds 2742) :=
  moveClause r 2742 (sparseMask 0xd60741) (by decide +kernel) fun h =>
  let h0 := neg h (eq930 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.1

theorem seed2743 (r : Model) : Yes (asgn r) (seeds 2743) :=
  moveClause r 2743 (sparseMask 0x6fa0741) (by decide +kernel) fun h =>
  let h0 := neg h (eq930 r) rfl
  let h1 := pos h (eq894 r) rfl
  h1 h0.2

theorem seed2744 (r : Model) : Yes (asgn r) (seeds 2744) :=
  moveClause r 2744 (sparseMask 0xd506f90742) (by decide +kernel) fun h =>
  let h0 := pos h (eq930 r) rfl
  let h1 := neg h (eq108 r) rfl
  let h2 := neg h (eq894 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2745 (r : Model) : Yes (asgn r) (seeds 2745) :=
  moveClause r 2745 (sparseMask 0xda0743) (by decide +kernel) fun h =>
  let h0 := neg h (eq931 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.1

theorem seed2746 (r : Model) : Yes (asgn r) (seeds 2746) :=
  moveClause r 2746 (sparseMask 0x7000743) (by decide +kernel) fun h =>
  let h0 := neg h (eq931 r) rfl
  let h1 := pos h (eq897 r) rfl
  h1 h0.2

theorem seed2747 (r : Model) : Yes (asgn r) (seeds 2747) :=
  moveClause r 2747 (sparseMask 0xd906ff0744) (by decide +kernel) fun h =>
  let h0 := pos h (eq931 r) rfl
  let h1 := neg h (eq110 r) rfl
  let h2 := neg h (eq897 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2748 (r : Model) : Yes (asgn r) (seeds 2748) :=
  moveClause r 2748 (sparseMask 0x7430745) (by decide +kernel) fun h =>
  let h0 := neg h (eq932 r) rfl
  let h1 := neg h (eq931 r) rfl
  h0.1 h1

theorem seed2749 (r : Model) : Yes (asgn r) (seeds 2749) :=
  moveClause r 2749 (sparseMask 0x7410745) (by decide +kernel) fun h =>
  let h0 := neg h (eq932 r) rfl
  let h1 := neg h (eq930 r) rfl
  h0.2.1 h1

theorem seed2750 (r : Model) : Yes (asgn r) (seeds 2750) :=
  moveClause r 2750 (sparseMask 0x73f0745) (by decide +kernel) fun h =>
  let h0 := neg h (eq932 r) rfl
  let h1 := neg h (eq929 r) rfl
  h0.2.2.1 h1

theorem seed2751 (r : Model) : Yes (asgn r) (seeds 2751) :=
  moveClause r 2751 (sparseMask 0x73d0745) (by decide +kernel) fun h =>
  let h0 := neg h (eq932 r) rfl
  let h1 := neg h (eq928 r) rfl
  h0.2.2.2.1 h1

theorem seed2752 (r : Model) : Yes (asgn r) (seeds 2752) :=
  moveClause r 2752 (sparseMask 0x73b0745) (by decide +kernel) fun h =>
  let h0 := neg h (eq932 r) rfl
  let h1 := neg h (eq927 r) rfl
  h0.2.2.2.2 h1

theorem seed2753 (r : Model) : Yes (asgn r) (seeds 2753) :=
  moveClause r 2753 (sparseMask 0x73c073e0740074207440746) (by decide +kernel) fun h =>
  let h0 := pos h (eq932 r) rfl
  let h1 := pos h (eq931 r) rfl
  let h2 := pos h (eq930 r) rfl
  let h3 := pos h (eq929 r) rfl
  let h4 := pos h (eq928 r) rfl
  let h5 := pos h (eq927 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed2754 (r : Model) : Yes (asgn r) (seeds 2754) :=
  moveClause r 2754 (sparseMask 0x4990746) (by decide +kernel) fun h =>
  let h0 := neg h (eq590 r) rfl
  let h1 := pos h (eq932 r) rfl
  h1 ⟨(fun x : q931 r => r.q.back 6 3 10 h0 x.1 ⟨(swap r 6 10 x.2.2),x.2.1⟩),(fun x : q930 r => r.q.back 6 3 9 h0 x.1 ⟨(swap r 6 9 x.2.2),x.2.1⟩),(fun x : q929 r => r.q.back 6 3 8 h0 x.1 ⟨(swap r 6 8 x.2.2),x.2.1⟩),(fun x : q928 r => r.q.back 6 3 7 h0 x.1 ⟨(swap r 6 7 x.2.2),x.2.1⟩),(fun x : q927 r => r.q.back 6 3 5 h0 x.1 ⟨x.2.2,x.2.1⟩)⟩

theorem seed2755 (r : Model) : Yes (asgn r) (seeds 2755) :=
  moveClause r 2755 (sparseMask 0xea059b) (by decide +kernel) fun h =>
  let h0 := neg h (eq719 r) rfl
  let h1 := pos h (eq118 r) rfl
  h1 (swap r 6 4 (r.q.sub 6 4 h0))

theorem seed2756 (r : Model) : Yes (asgn r) (seeds 2756) :=
  moveClause r 2756 (sparseMask 0x50d059b) (by decide +kernel) fun h =>
  let h0 := neg h (eq719 r) rfl
  let h1 := neg h (eq648 r) rfl
  r.q.asymm 6 4 h0 h1

theorem seed2757 (r : Model) : Yes (asgn r) (seeds 2757) :=
  moveClause r 2757 (sparseMask 0xe90103) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq118 r) rfl
  r.q.gap 6 4 h0 (swap r 4 6 h1)

theorem seed2758 (r : Model) : Yes (asgn r) (seeds 2758) :=
  moveClause r 2758 (sparseMask 0xee0747) (by decide +kernel) fun h =>
  let h0 := neg h (eq933 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.1

theorem seed2759 (r : Model) : Yes (asgn r) (seeds 2759) :=
  moveClause r 2759 (sparseMask 0x15e0747) (by decide +kernel) fun h =>
  let h0 := neg h (eq933 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2

theorem seed2760 (r : Model) : Yes (asgn r) (seeds 2760) :=
  moveClause r 2760 (sparseMask 0xed015d0748) (by decide +kernel) fun h =>
  let h0 := pos h (eq933 r) rfl
  let h1 := neg h (eq120 r) rfl
  let h2 := neg h (eq176 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2761 (r : Model) : Yes (asgn r) (seeds 2761) :=
  moveClause r 2761 (sparseMask 0xf20749) (by decide +kernel) fun h =>
  let h0 := neg h (eq934 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.1

theorem seed2762 (r : Model) : Yes (asgn r) (seeds 2762) :=
  moveClause r 2762 (sparseMask 0x1620749) (by decide +kernel) fun h =>
  let h0 := neg h (eq934 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2

theorem seed2763 (r : Model) : Yes (asgn r) (seeds 2763) :=
  moveClause r 2763 (sparseMask 0xf10161074a) (by decide +kernel) fun h =>
  let h0 := pos h (eq934 r) rfl
  let h1 := neg h (eq122 r) rfl
  let h2 := neg h (eq178 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2764 (r : Model) : Yes (asgn r) (seeds 2764) :=
  moveClause r 2764 (sparseMask 0xf6074b) (by decide +kernel) fun h =>
  let h0 := neg h (eq935 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.1

theorem seed2765 (r : Model) : Yes (asgn r) (seeds 2765) :=
  moveClause r 2765 (sparseMask 0x166074b) (by decide +kernel) fun h =>
  let h0 := neg h (eq935 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2

theorem seed2766 (r : Model) : Yes (asgn r) (seeds 2766) :=
  moveClause r 2766 (sparseMask 0xf50165074c) (by decide +kernel) fun h =>
  let h0 := pos h (eq935 r) rfl
  let h1 := neg h (eq124 r) rfl
  let h2 := neg h (eq180 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2767 (r : Model) : Yes (asgn r) (seeds 2767) :=
  moveClause r 2767 (sparseMask 0xfa074d) (by decide +kernel) fun h =>
  let h0 := neg h (eq936 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.1

theorem seed2768 (r : Model) : Yes (asgn r) (seeds 2768) :=
  moveClause r 2768 (sparseMask 0x16a074d) (by decide +kernel) fun h =>
  let h0 := neg h (eq936 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2

theorem seed2769 (r : Model) : Yes (asgn r) (seeds 2769) :=
  moveClause r 2769 (sparseMask 0xf90169074e) (by decide +kernel) fun h =>
  let h0 := pos h (eq936 r) rfl
  let h1 := neg h (eq126 r) rfl
  let h2 := neg h (eq182 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2770 (r : Model) : Yes (asgn r) (seeds 2770) :=
  moveClause r 2770 (sparseMask 0x74d074f) (by decide +kernel) fun h =>
  let h0 := neg h (eq937 r) rfl
  let h1 := neg h (eq936 r) rfl
  h0.1 h1

theorem seed2771 (r : Model) : Yes (asgn r) (seeds 2771) :=
  moveClause r 2771 (sparseMask 0x74b074f) (by decide +kernel) fun h =>
  let h0 := neg h (eq937 r) rfl
  let h1 := neg h (eq935 r) rfl
  h0.2.1 h1

theorem seed2772 (r : Model) : Yes (asgn r) (seeds 2772) :=
  moveClause r 2772 (sparseMask 0x749074f) (by decide +kernel) fun h =>
  let h0 := neg h (eq937 r) rfl
  let h1 := neg h (eq934 r) rfl
  h0.2.2.1 h1

theorem seed2773 (r : Model) : Yes (asgn r) (seeds 2773) :=
  moveClause r 2773 (sparseMask 0x747074f) (by decide +kernel) fun h =>
  let h0 := neg h (eq937 r) rfl
  let h1 := neg h (eq933 r) rfl
  h0.2.2.2 h1

theorem seed2774 (r : Model) : Yes (asgn r) (seeds 2774) :=
  moveClause r 2774 (sparseMask 0x748074a074c074e0750) (by decide +kernel) fun h =>
  let h0 := pos h (eq937 r) rfl
  let h1 := pos h (eq936 r) rfl
  let h2 := pos h (eq935 r) rfl
  let h3 := pos h (eq934 r) rfl
  let h4 := pos h (eq933 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed2775 (r : Model) : Yes (asgn r) (seeds 2775) :=
  moveClause r 2775 (sparseMask 0x59b0750) (by decide +kernel) fun h =>
  let h0 := neg h (eq719 r) rfl
  let h1 := pos h (eq937 r) rfl
  h1 ⟨(fun x : q936 r => r.q.forward 6 4 10 h0 x.2 (swap r 4 10 x.1)),(fun x : q935 r => r.q.forward 6 4 9 h0 x.2 (swap r 4 9 x.1)),(fun x : q934 r => r.q.forward 6 4 8 h0 x.2 (swap r 4 8 x.1)),(fun x : q933 r => r.q.forward 6 4 7 h0 x.2 (swap r 4 7 x.1))⟩

theorem seed2776 (r : Model) : Yes (asgn r) (seeds 2776) :=
  moveClause r 2776 (sparseMask 0x1000751) (by decide +kernel) fun h =>
  let h0 := neg h (eq938 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.1

theorem seed2777 (r : Model) : Yes (asgn r) (seeds 2777) :=
  moveClause r 2777 (sparseMask 0x6e80751) (by decide +kernel) fun h =>
  let h0 := neg h (eq938 r) rfl
  let h1 := pos h (eq885 r) rfl
  h1 h0.2

theorem seed2778 (r : Model) : Yes (asgn r) (seeds 2778) :=
  moveClause r 2778 (sparseMask 0xff06e70752) (by decide +kernel) fun h =>
  let h0 := pos h (eq938 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq885 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2779 (r : Model) : Yes (asgn r) (seeds 2779) :=
  moveClause r 2779 (sparseMask 0x1080753) (by decide +kernel) fun h =>
  let h0 := neg h (eq939 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.1

theorem seed2780 (r : Model) : Yes (asgn r) (seeds 2780) :=
  moveClause r 2780 (sparseMask 0x6ee0753) (by decide +kernel) fun h =>
  let h0 := neg h (eq939 r) rfl
  let h1 := pos h (eq888 r) rfl
  h1 h0.2

theorem seed2781 (r : Model) : Yes (asgn r) (seeds 2781) :=
  moveClause r 2781 (sparseMask 0x10706ed0754) (by decide +kernel) fun h =>
  let h0 := pos h (eq939 r) rfl
  let h1 := neg h (eq133 r) rfl
  let h2 := neg h (eq888 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2782 (r : Model) : Yes (asgn r) (seeds 2782) :=
  moveClause r 2782 (sparseMask 0x10c0755) (by decide +kernel) fun h =>
  let h0 := neg h (eq940 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.1

theorem seed2783 (r : Model) : Yes (asgn r) (seeds 2783) :=
  moveClause r 2783 (sparseMask 0x6f40755) (by decide +kernel) fun h =>
  let h0 := neg h (eq940 r) rfl
  let h1 := pos h (eq891 r) rfl
  h1 h0.2

theorem seed2784 (r : Model) : Yes (asgn r) (seeds 2784) :=
  moveClause r 2784 (sparseMask 0x10b06f30756) (by decide +kernel) fun h =>
  let h0 := pos h (eq940 r) rfl
  let h1 := neg h (eq135 r) rfl
  let h2 := neg h (eq891 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2785 (r : Model) : Yes (asgn r) (seeds 2785) :=
  moveClause r 2785 (sparseMask 0x1100757) (by decide +kernel) fun h =>
  let h0 := neg h (eq941 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.1

theorem seed2786 (r : Model) : Yes (asgn r) (seeds 2786) :=
  moveClause r 2786 (sparseMask 0x6fa0757) (by decide +kernel) fun h =>
  let h0 := neg h (eq941 r) rfl
  let h1 := pos h (eq894 r) rfl
  h1 h0.2

theorem seed2787 (r : Model) : Yes (asgn r) (seeds 2787) :=
  moveClause r 2787 (sparseMask 0x10f06f90758) (by decide +kernel) fun h =>
  let h0 := pos h (eq941 r) rfl
  let h1 := neg h (eq137 r) rfl
  let h2 := neg h (eq894 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2788 (r : Model) : Yes (asgn r) (seeds 2788) :=
  moveClause r 2788 (sparseMask 0x1140759) (by decide +kernel) fun h =>
  let h0 := neg h (eq942 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.1

theorem seed2789 (r : Model) : Yes (asgn r) (seeds 2789) :=
  moveClause r 2789 (sparseMask 0x7000759) (by decide +kernel) fun h =>
  let h0 := neg h (eq942 r) rfl
  let h1 := pos h (eq897 r) rfl
  h1 h0.2

theorem seed2790 (r : Model) : Yes (asgn r) (seeds 2790) :=
  moveClause r 2790 (sparseMask 0x11306ff075a) (by decide +kernel) fun h =>
  let h0 := pos h (eq942 r) rfl
  let h1 := neg h (eq139 r) rfl
  let h2 := neg h (eq897 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2791 (r : Model) : Yes (asgn r) (seeds 2791) :=
  moveClause r 2791 (sparseMask 0x759075b) (by decide +kernel) fun h =>
  let h0 := neg h (eq943 r) rfl
  let h1 := neg h (eq942 r) rfl
  h0.1 h1

theorem seed2792 (r : Model) : Yes (asgn r) (seeds 2792) :=
  moveClause r 2792 (sparseMask 0x757075b) (by decide +kernel) fun h =>
  let h0 := neg h (eq943 r) rfl
  let h1 := neg h (eq941 r) rfl
  h0.2.1 h1

theorem seed2793 (r : Model) : Yes (asgn r) (seeds 2793) :=
  moveClause r 2793 (sparseMask 0x755075b) (by decide +kernel) fun h =>
  let h0 := neg h (eq943 r) rfl
  let h1 := neg h (eq940 r) rfl
  h0.2.2.1 h1

theorem seed2794 (r : Model) : Yes (asgn r) (seeds 2794) :=
  moveClause r 2794 (sparseMask 0x753075b) (by decide +kernel) fun h =>
  let h0 := neg h (eq943 r) rfl
  let h1 := neg h (eq939 r) rfl
  h0.2.2.2.1 h1

theorem seed2795 (r : Model) : Yes (asgn r) (seeds 2795) :=
  moveClause r 2795 (sparseMask 0x751075b) (by decide +kernel) fun h =>
  let h0 := neg h (eq943 r) rfl
  let h1 := neg h (eq938 r) rfl
  h0.2.2.2.2 h1

theorem seed2796 (r : Model) : Yes (asgn r) (seeds 2796) :=
  moveClause r 2796 (sparseMask 0x752075407560758075a075c) (by decide +kernel) fun h =>
  let h0 := pos h (eq943 r) rfl
  let h1 := pos h (eq942 r) rfl
  let h2 := pos h (eq941 r) rfl
  let h3 := pos h (eq940 r) rfl
  let h4 := pos h (eq939 r) rfl
  let h5 := pos h (eq938 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed2797 (r : Model) : Yes (asgn r) (seeds 2797) :=
  moveClause r 2797 (sparseMask 0x59b075c) (by decide +kernel) fun h =>
  let h0 := neg h (eq719 r) rfl
  let h1 := pos h (eq943 r) rfl
  h1 ⟨(fun x : q942 r => r.q.back 6 4 10 h0 x.1 ⟨(swap r 6 10 x.2.2),x.2.1⟩),(fun x : q941 r => r.q.back 6 4 9 h0 x.1 ⟨(swap r 6 9 x.2.2),x.2.1⟩),(fun x : q940 r => r.q.back 6 4 8 h0 x.1 ⟨(swap r 6 8 x.2.2),x.2.1⟩),(fun x : q939 r => r.q.back 6 4 7 h0 x.1 ⟨(swap r 6 7 x.2.2),x.2.1⟩),(fun x : q938 r => r.q.back 6 4 5 h0 x.1 ⟨x.2.2,x.2.1⟩)⟩

theorem seed2798 (r : Model) : Yes (asgn r) (seeds 2798) :=
  moveClause r 2798 (sparseMask 0x11c0687) (by decide +kernel) fun h =>
  let h0 := neg h (eq837 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 (swap r 6 5 (r.q.sub 6 5 h0))

theorem seed2799 (r : Model) : Yes (asgn r) (seeds 2799) :=
  moveClause r 2799 (sparseMask 0x6070687) (by decide +kernel) fun h =>
  let h0 := neg h (eq837 r) rfl
  let h1 := neg h (eq773 r) rfl
  r.q.asymm 6 5 h0 h1

theorem seed2800 (r : Model) : Yes (asgn r) (seeds 2800) :=
  moveClause r 2800 (sparseMask 0x11b0131) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq143 r) rfl
  r.q.gap 6 5 h0 (swap r 5 6 h1)

theorem seed2801 (r : Model) : Yes (asgn r) (seeds 2801) :=
  moveClause r 2801 (sparseMask 0x120075d) (by decide +kernel) fun h =>
  let h0 := neg h (eq944 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.1

theorem seed2802 (r : Model) : Yes (asgn r) (seeds 2802) :=
  moveClause r 2802 (sparseMask 0x15e075d) (by decide +kernel) fun h =>
  let h0 := neg h (eq944 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2

theorem seed2803 (r : Model) : Yes (asgn r) (seeds 2803) :=
  moveClause r 2803 (sparseMask 0x11f015d075e) (by decide +kernel) fun h =>
  let h0 := pos h (eq944 r) rfl
  let h1 := neg h (eq145 r) rfl
  let h2 := neg h (eq176 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2804 (r : Model) : Yes (asgn r) (seeds 2804) :=
  moveClause r 2804 (sparseMask 0x124075f) (by decide +kernel) fun h =>
  let h0 := neg h (eq945 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.1

theorem seed2805 (r : Model) : Yes (asgn r) (seeds 2805) :=
  moveClause r 2805 (sparseMask 0x162075f) (by decide +kernel) fun h =>
  let h0 := neg h (eq945 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2

theorem seed2806 (r : Model) : Yes (asgn r) (seeds 2806) :=
  moveClause r 2806 (sparseMask 0x12301610760) (by decide +kernel) fun h =>
  let h0 := pos h (eq945 r) rfl
  let h1 := neg h (eq147 r) rfl
  let h2 := neg h (eq178 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2807 (r : Model) : Yes (asgn r) (seeds 2807) :=
  moveClause r 2807 (sparseMask 0x1280761) (by decide +kernel) fun h =>
  let h0 := neg h (eq946 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.1

theorem seed2808 (r : Model) : Yes (asgn r) (seeds 2808) :=
  moveClause r 2808 (sparseMask 0x1660761) (by decide +kernel) fun h =>
  let h0 := neg h (eq946 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2

theorem seed2809 (r : Model) : Yes (asgn r) (seeds 2809) :=
  moveClause r 2809 (sparseMask 0x12701650762) (by decide +kernel) fun h =>
  let h0 := pos h (eq946 r) rfl
  let h1 := neg h (eq149 r) rfl
  let h2 := neg h (eq180 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2810 (r : Model) : Yes (asgn r) (seeds 2810) :=
  moveClause r 2810 (sparseMask 0x12c0763) (by decide +kernel) fun h =>
  let h0 := neg h (eq947 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.1

theorem seed2811 (r : Model) : Yes (asgn r) (seeds 2811) :=
  moveClause r 2811 (sparseMask 0x16a0763) (by decide +kernel) fun h =>
  let h0 := neg h (eq947 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2

theorem seed2812 (r : Model) : Yes (asgn r) (seeds 2812) :=
  moveClause r 2812 (sparseMask 0x12b01690764) (by decide +kernel) fun h =>
  let h0 := pos h (eq947 r) rfl
  let h1 := neg h (eq151 r) rfl
  let h2 := neg h (eq182 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2813 (r : Model) : Yes (asgn r) (seeds 2813) :=
  moveClause r 2813 (sparseMask 0x7630765) (by decide +kernel) fun h =>
  let h0 := neg h (eq948 r) rfl
  let h1 := neg h (eq947 r) rfl
  h0.1 h1

theorem seed2814 (r : Model) : Yes (asgn r) (seeds 2814) :=
  moveClause r 2814 (sparseMask 0x7610765) (by decide +kernel) fun h =>
  let h0 := neg h (eq948 r) rfl
  let h1 := neg h (eq946 r) rfl
  h0.2.1 h1

theorem seed2815 (r : Model) : Yes (asgn r) (seeds 2815) :=
  moveClause r 2815 (sparseMask 0x75f0765) (by decide +kernel) fun h =>
  let h0 := neg h (eq948 r) rfl
  let h1 := neg h (eq945 r) rfl
  h0.2.2.1 h1

theorem seed2816 (r : Model) : Yes (asgn r) (seeds 2816) :=
  moveClause r 2816 (sparseMask 0x75d0765) (by decide +kernel) fun h =>
  let h0 := neg h (eq948 r) rfl
  let h1 := neg h (eq944 r) rfl
  h0.2.2.2 h1

theorem seed2817 (r : Model) : Yes (asgn r) (seeds 2817) :=
  moveClause r 2817 (sparseMask 0x75e0760076207640766) (by decide +kernel) fun h =>
  let h0 := pos h (eq948 r) rfl
  let h1 := pos h (eq947 r) rfl
  let h2 := pos h (eq946 r) rfl
  let h3 := pos h (eq945 r) rfl
  let h4 := pos h (eq944 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed2818 (r : Model) : Yes (asgn r) (seeds 2818) :=
  moveClause r 2818 (sparseMask 0x6870766) (by decide +kernel) fun h =>
  let h0 := neg h (eq837 r) rfl
  let h1 := pos h (eq948 r) rfl
  h1 ⟨(fun x : q947 r => r.q.forward 6 5 10 h0 x.2 (swap r 5 10 x.1)),(fun x : q946 r => r.q.forward 6 5 9 h0 x.2 (swap r 5 9 x.1)),(fun x : q945 r => r.q.forward 6 5 8 h0 x.2 (swap r 5 8 x.1)),(fun x : q944 r => r.q.forward 6 5 7 h0 x.2 (swap r 5 7 x.1))⟩

theorem seed2819 (r : Model) : Yes (asgn r) (seeds 2819) :=
  moveClause r 2819 (sparseMask 0x1360767) (by decide +kernel) fun h =>
  let h0 := neg h (eq949 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.1

theorem seed2820 (r : Model) : Yes (asgn r) (seeds 2820) :=
  moveClause r 2820 (sparseMask 0x6ee0767) (by decide +kernel) fun h =>
  let h0 := neg h (eq949 r) rfl
  let h1 := pos h (eq888 r) rfl
  h1 h0.2

theorem seed2821 (r : Model) : Yes (asgn r) (seeds 2821) :=
  moveClause r 2821 (sparseMask 0x13506ed0768) (by decide +kernel) fun h =>
  let h0 := pos h (eq949 r) rfl
  let h1 := neg h (eq156 r) rfl
  let h2 := neg h (eq888 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2822 (r : Model) : Yes (asgn r) (seeds 2822) :=
  moveClause r 2822 (sparseMask 0x13a0769) (by decide +kernel) fun h =>
  let h0 := neg h (eq950 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.1

theorem seed2823 (r : Model) : Yes (asgn r) (seeds 2823) :=
  moveClause r 2823 (sparseMask 0x6f40769) (by decide +kernel) fun h =>
  let h0 := neg h (eq950 r) rfl
  let h1 := pos h (eq891 r) rfl
  h1 h0.2

theorem seed2824 (r : Model) : Yes (asgn r) (seeds 2824) :=
  moveClause r 2824 (sparseMask 0x13906f3076a) (by decide +kernel) fun h =>
  let h0 := pos h (eq950 r) rfl
  let h1 := neg h (eq158 r) rfl
  let h2 := neg h (eq891 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2825 (r : Model) : Yes (asgn r) (seeds 2825) :=
  moveClause r 2825 (sparseMask 0x13e076b) (by decide +kernel) fun h =>
  let h0 := neg h (eq951 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.1

theorem seed2826 (r : Model) : Yes (asgn r) (seeds 2826) :=
  moveClause r 2826 (sparseMask 0x6fa076b) (by decide +kernel) fun h =>
  let h0 := neg h (eq951 r) rfl
  let h1 := pos h (eq894 r) rfl
  h1 h0.2

theorem seed2827 (r : Model) : Yes (asgn r) (seeds 2827) :=
  moveClause r 2827 (sparseMask 0x13d06f9076c) (by decide +kernel) fun h =>
  let h0 := pos h (eq951 r) rfl
  let h1 := neg h (eq160 r) rfl
  let h2 := neg h (eq894 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2828 (r : Model) : Yes (asgn r) (seeds 2828) :=
  moveClause r 2828 (sparseMask 0x142076d) (by decide +kernel) fun h =>
  let h0 := neg h (eq952 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.1

theorem seed2829 (r : Model) : Yes (asgn r) (seeds 2829) :=
  moveClause r 2829 (sparseMask 0x700076d) (by decide +kernel) fun h =>
  let h0 := neg h (eq952 r) rfl
  let h1 := pos h (eq897 r) rfl
  h1 h0.2

theorem seed2830 (r : Model) : Yes (asgn r) (seeds 2830) :=
  moveClause r 2830 (sparseMask 0x14106ff076e) (by decide +kernel) fun h =>
  let h0 := pos h (eq952 r) rfl
  let h1 := neg h (eq162 r) rfl
  let h2 := neg h (eq897 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2831 (r : Model) : Yes (asgn r) (seeds 2831) :=
  moveClause r 2831 (sparseMask 0x76d076f) (by decide +kernel) fun h =>
  let h0 := neg h (eq953 r) rfl
  let h1 := neg h (eq952 r) rfl
  h0.1 h1

theorem seed2832 (r : Model) : Yes (asgn r) (seeds 2832) :=
  moveClause r 2832 (sparseMask 0x76b076f) (by decide +kernel) fun h =>
  let h0 := neg h (eq953 r) rfl
  let h1 := neg h (eq951 r) rfl
  h0.2.1 h1

theorem seed2833 (r : Model) : Yes (asgn r) (seeds 2833) :=
  moveClause r 2833 (sparseMask 0x769076f) (by decide +kernel) fun h =>
  let h0 := neg h (eq953 r) rfl
  let h1 := neg h (eq950 r) rfl
  h0.2.2.1 h1

theorem seed2834 (r : Model) : Yes (asgn r) (seeds 2834) :=
  moveClause r 2834 (sparseMask 0x767076f) (by decide +kernel) fun h =>
  let h0 := neg h (eq953 r) rfl
  let h1 := neg h (eq949 r) rfl
  h0.2.2.2 h1

theorem seed2835 (r : Model) : Yes (asgn r) (seeds 2835) :=
  moveClause r 2835 (sparseMask 0x768076a076c076e0770) (by decide +kernel) fun h =>
  let h0 := pos h (eq953 r) rfl
  let h1 := pos h (eq952 r) rfl
  let h2 := pos h (eq951 r) rfl
  let h3 := pos h (eq950 r) rfl
  let h4 := pos h (eq949 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed2836 (r : Model) : Yes (asgn r) (seeds 2836) :=
  moveClause r 2836 (sparseMask 0x6870770) (by decide +kernel) fun h =>
  let h0 := neg h (eq837 r) rfl
  let h1 := pos h (eq953 r) rfl
  h1 ⟨(fun x : q952 r => r.q.back 6 5 10 h0 x.1 ⟨(swap r 6 10 x.2.2),x.2.1⟩),(fun x : q951 r => r.q.back 6 5 9 h0 x.1 ⟨(swap r 6 9 x.2.2),x.2.1⟩),(fun x : q950 r => r.q.back 6 5 8 h0 x.1 ⟨(swap r 6 8 x.2.2),x.2.1⟩),(fun x : q949 r => r.q.back 6 5 7 h0 x.1 ⟨(swap r 6 7 x.2.2),x.2.1⟩)⟩

theorem seed2837 (r : Model) : Yes (asgn r) (seeds 2837) :=
  moveClause r 2837 (sparseMask 0x14c06eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq887 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 ((r.q.sub 6 7 h0))

theorem seed2838 (r : Model) : Yes (asgn r) (seeds 2838) :=
  moveClause r 2838 (sparseMask 0x6eb0771) (by decide +kernel) fun h =>
  let h0 := neg h (eq887 r) rfl
  let h1 := neg h (eq954 r) rfl
  r.q.asymm 6 7 h0 h1

theorem seed2839 (r : Model) : Yes (asgn r) (seeds 2839) :=
  moveClause r 2839 (sparseMask 0x1620773) (by decide +kernel) fun h =>
  let h0 := neg h (eq955 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.1

theorem seed2840 (r : Model) : Yes (asgn r) (seeds 2840) :=
  moveClause r 2840 (sparseMask 0x1760773) (by decide +kernel) fun h =>
  let h0 := neg h (eq955 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2

theorem seed2841 (r : Model) : Yes (asgn r) (seeds 2841) :=
  moveClause r 2841 (sparseMask 0x16101750774) (by decide +kernel) fun h =>
  let h0 := pos h (eq955 r) rfl
  let h1 := neg h (eq178 r) rfl
  let h2 := neg h (eq188 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2842 (r : Model) : Yes (asgn r) (seeds 2842) :=
  moveClause r 2842 (sparseMask 0x1660775) (by decide +kernel) fun h =>
  let h0 := neg h (eq956 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.1

theorem seed2843 (r : Model) : Yes (asgn r) (seeds 2843) :=
  moveClause r 2843 (sparseMask 0x17a0775) (by decide +kernel) fun h =>
  let h0 := neg h (eq956 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2

theorem seed2844 (r : Model) : Yes (asgn r) (seeds 2844) :=
  moveClause r 2844 (sparseMask 0x16501790776) (by decide +kernel) fun h =>
  let h0 := pos h (eq956 r) rfl
  let h1 := neg h (eq180 r) rfl
  let h2 := neg h (eq190 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2845 (r : Model) : Yes (asgn r) (seeds 2845) :=
  moveClause r 2845 (sparseMask 0x16a0777) (by decide +kernel) fun h =>
  let h0 := neg h (eq957 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.1

theorem seed2846 (r : Model) : Yes (asgn r) (seeds 2846) :=
  moveClause r 2846 (sparseMask 0x17e0777) (by decide +kernel) fun h =>
  let h0 := neg h (eq957 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2

theorem seed2847 (r : Model) : Yes (asgn r) (seeds 2847) :=
  moveClause r 2847 (sparseMask 0x169017d0778) (by decide +kernel) fun h =>
  let h0 := pos h (eq957 r) rfl
  let h1 := neg h (eq182 r) rfl
  let h2 := neg h (eq192 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2848 (r : Model) : Yes (asgn r) (seeds 2848) :=
  moveClause r 2848 (sparseMask 0x7770779) (by decide +kernel) fun h =>
  let h0 := neg h (eq958 r) rfl
  let h1 := neg h (eq957 r) rfl
  h0.1 h1

theorem seed2849 (r : Model) : Yes (asgn r) (seeds 2849) :=
  moveClause r 2849 (sparseMask 0x7750779) (by decide +kernel) fun h =>
  let h0 := neg h (eq958 r) rfl
  let h1 := neg h (eq956 r) rfl
  h0.2.1 h1

theorem seed2850 (r : Model) : Yes (asgn r) (seeds 2850) :=
  moveClause r 2850 (sparseMask 0x7730779) (by decide +kernel) fun h =>
  let h0 := neg h (eq958 r) rfl
  let h1 := neg h (eq955 r) rfl
  h0.2.2 h1

theorem seed2851 (r : Model) : Yes (asgn r) (seeds 2851) :=
  moveClause r 2851 (sparseMask 0x77407760778077a) (by decide +kernel) fun h =>
  let h0 := pos h (eq958 r) rfl
  let h1 := pos h (eq957 r) rfl
  let h2 := pos h (eq956 r) rfl
  let h3 := pos h (eq955 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed2852 (r : Model) : Yes (asgn r) (seeds 2852) :=
  moveClause r 2852 (sparseMask 0x6eb077a) (by decide +kernel) fun h =>
  let h0 := neg h (eq887 r) rfl
  let h1 := pos h (eq958 r) rfl
  h1 ⟨(fun x : q957 r => r.q.forward 6 7 10 h0 x.1 (swap r 7 10 x.2)),(fun x : q956 r => r.q.forward 6 7 9 h0 x.1 (swap r 7 9 x.2)),(fun x : q955 r => r.q.forward 6 7 8 h0 x.1 (swap r 7 8 x.2))⟩

theorem seed2853 (r : Model) : Yes (asgn r) (seeds 2853) :=
  moveClause r 2853 (sparseMask 0x184077b) (by decide +kernel) fun h =>
  let h0 := neg h (eq959 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.1

theorem seed2854 (r : Model) : Yes (asgn r) (seeds 2854) :=
  moveClause r 2854 (sparseMask 0x6f4077b) (by decide +kernel) fun h =>
  let h0 := neg h (eq959 r) rfl
  let h1 := pos h (eq891 r) rfl
  h1 h0.2

theorem seed2855 (r : Model) : Yes (asgn r) (seeds 2855) :=
  moveClause r 2855 (sparseMask 0x18306f3077c) (by decide +kernel) fun h =>
  let h0 := pos h (eq959 r) rfl
  let h1 := neg h (eq195 r) rfl
  let h2 := neg h (eq891 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2856 (r : Model) : Yes (asgn r) (seeds 2856) :=
  moveClause r 2856 (sparseMask 0x188077d) (by decide +kernel) fun h =>
  let h0 := neg h (eq960 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.1

theorem seed2857 (r : Model) : Yes (asgn r) (seeds 2857) :=
  moveClause r 2857 (sparseMask 0x6fa077d) (by decide +kernel) fun h =>
  let h0 := neg h (eq960 r) rfl
  let h1 := pos h (eq894 r) rfl
  h1 h0.2

theorem seed2858 (r : Model) : Yes (asgn r) (seeds 2858) :=
  moveClause r 2858 (sparseMask 0x18706f9077e) (by decide +kernel) fun h =>
  let h0 := pos h (eq960 r) rfl
  let h1 := neg h (eq197 r) rfl
  let h2 := neg h (eq894 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2859 (r : Model) : Yes (asgn r) (seeds 2859) :=
  moveClause r 2859 (sparseMask 0x18c077f) (by decide +kernel) fun h =>
  let h0 := neg h (eq961 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.1

theorem seed2860 (r : Model) : Yes (asgn r) (seeds 2860) :=
  moveClause r 2860 (sparseMask 0x700077f) (by decide +kernel) fun h =>
  let h0 := neg h (eq961 r) rfl
  let h1 := pos h (eq897 r) rfl
  h1 h0.2

theorem seed2861 (r : Model) : Yes (asgn r) (seeds 2861) :=
  moveClause r 2861 (sparseMask 0x18b06ff0780) (by decide +kernel) fun h =>
  let h0 := pos h (eq961 r) rfl
  let h1 := neg h (eq199 r) rfl
  let h2 := neg h (eq897 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2862 (r : Model) : Yes (asgn r) (seeds 2862) :=
  moveClause r 2862 (sparseMask 0x77f0781) (by decide +kernel) fun h =>
  let h0 := neg h (eq962 r) rfl
  let h1 := neg h (eq961 r) rfl
  h0.1 h1

theorem seed2863 (r : Model) : Yes (asgn r) (seeds 2863) :=
  moveClause r 2863 (sparseMask 0x77d0781) (by decide +kernel) fun h =>
  let h0 := neg h (eq962 r) rfl
  let h1 := neg h (eq960 r) rfl
  h0.2.1 h1

theorem seed2864 (r : Model) : Yes (asgn r) (seeds 2864) :=
  moveClause r 2864 (sparseMask 0x77b0781) (by decide +kernel) fun h =>
  let h0 := neg h (eq962 r) rfl
  let h1 := neg h (eq959 r) rfl
  h0.2.2 h1

theorem seed2865 (r : Model) : Yes (asgn r) (seeds 2865) :=
  moveClause r 2865 (sparseMask 0x77c077e07800782) (by decide +kernel) fun h =>
  let h0 := pos h (eq962 r) rfl
  let h1 := pos h (eq961 r) rfl
  let h2 := pos h (eq960 r) rfl
  let h3 := pos h (eq959 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed2866 (r : Model) : Yes (asgn r) (seeds 2866) :=
  moveClause r 2866 (sparseMask 0x6eb0782) (by decide +kernel) fun h =>
  let h0 := neg h (eq887 r) rfl
  let h1 := pos h (eq962 r) rfl
  h1 ⟨(fun x : q961 r => r.q.back 6 7 10 h0 x.1 ⟨(swap r 6 10 x.2.2),x.2.1⟩),(fun x : q960 r => r.q.back 6 7 9 h0 x.1 ⟨(swap r 6 9 x.2.2),x.2.1⟩),(fun x : q959 r => r.q.back 6 7 8 h0 x.1 ⟨(swap r 6 8 x.2.2),x.2.1⟩)⟩

theorem seed2867 (r : Model) : Yes (asgn r) (seeds 2867) :=
  moveClause r 2867 (sparseMask 0x15006f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq890 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 ((r.q.sub 6 8 h0))

theorem seed2868 (r : Model) : Yes (asgn r) (seeds 2868) :=
  moveClause r 2868 (sparseMask 0x6f10783) (by decide +kernel) fun h =>
  let h0 := neg h (eq890 r) rfl
  let h1 := neg h (eq963 r) rfl
  r.q.asymm 6 8 h0 h1

theorem seed2869 (r : Model) : Yes (asgn r) (seeds 2869) :=
  moveClause r 2869 (sparseMask 0x15e0785) (by decide +kernel) fun h =>
  let h0 := neg h (eq964 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.1

theorem seed2870 (r : Model) : Yes (asgn r) (seeds 2870) :=
  moveClause r 2870 (sparseMask 0x1760785) (by decide +kernel) fun h =>
  let h0 := neg h (eq964 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2

theorem seed2871 (r : Model) : Yes (asgn r) (seeds 2871) :=
  moveClause r 2871 (sparseMask 0x15d01750786) (by decide +kernel) fun h =>
  let h0 := pos h (eq964 r) rfl
  let h1 := neg h (eq176 r) rfl
  let h2 := neg h (eq188 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2872 (r : Model) : Yes (asgn r) (seeds 2872) :=
  moveClause r 2872 (sparseMask 0x1660787) (by decide +kernel) fun h =>
  let h0 := neg h (eq965 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.1

theorem seed2873 (r : Model) : Yes (asgn r) (seeds 2873) :=
  moveClause r 2873 (sparseMask 0x19a0787) (by decide +kernel) fun h =>
  let h0 := neg h (eq965 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2

theorem seed2874 (r : Model) : Yes (asgn r) (seeds 2874) :=
  moveClause r 2874 (sparseMask 0x16501990788) (by decide +kernel) fun h =>
  let h0 := pos h (eq965 r) rfl
  let h1 := neg h (eq180 r) rfl
  let h2 := neg h (eq206 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2875 (r : Model) : Yes (asgn r) (seeds 2875) :=
  moveClause r 2875 (sparseMask 0x16a0789) (by decide +kernel) fun h =>
  let h0 := neg h (eq966 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.1

theorem seed2876 (r : Model) : Yes (asgn r) (seeds 2876) :=
  moveClause r 2876 (sparseMask 0x19e0789) (by decide +kernel) fun h =>
  let h0 := neg h (eq966 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2

theorem seed2877 (r : Model) : Yes (asgn r) (seeds 2877) :=
  moveClause r 2877 (sparseMask 0x169019d078a) (by decide +kernel) fun h =>
  let h0 := pos h (eq966 r) rfl
  let h1 := neg h (eq182 r) rfl
  let h2 := neg h (eq208 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2878 (r : Model) : Yes (asgn r) (seeds 2878) :=
  moveClause r 2878 (sparseMask 0x789078b) (by decide +kernel) fun h =>
  let h0 := neg h (eq967 r) rfl
  let h1 := neg h (eq966 r) rfl
  h0.1 h1

theorem seed2879 (r : Model) : Yes (asgn r) (seeds 2879) :=
  moveClause r 2879 (sparseMask 0x787078b) (by decide +kernel) fun h =>
  let h0 := neg h (eq967 r) rfl
  let h1 := neg h (eq965 r) rfl
  h0.2.1 h1

end ElevenFiveSAT
