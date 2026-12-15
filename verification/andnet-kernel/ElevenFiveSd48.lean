import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed8641 (r : Model) : Yes (asgn r) (seeds 8641) :=
  moveClause r 8641 (sparseMask 0xc61541) (by decide +kernel) fun h =>
  let h0 := neg h (eq2778 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.1

theorem seed8642 (r : Model) : Yes (asgn r) (seeds 8642) :=
  moveClause r 8642 (sparseMask 0xee1543) (by decide +kernel) fun h =>
  let h0 := neg h (eq2779 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2.2

theorem seed8643 (r : Model) : Yes (asgn r) (seeds 8643) :=
  moveClause r 8643 (sparseMask 0xf21545) (by decide +kernel) fun h =>
  let h0 := neg h (eq2780 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.2

theorem seed8644 (r : Model) : Yes (asgn r) (seeds 8644) :=
  moveClause r 8644 (sparseMask 0xf61547) (by decide +kernel) fun h =>
  let h0 := neg h (eq2781 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.2

theorem seed8645 (r : Model) : Yes (asgn r) (seeds 8645) :=
  moveClause r 8645 (sparseMask 0xfa1549) (by decide +kernel) fun h =>
  let h0 := neg h (eq2782 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.2

theorem seed8647 (r : Model) : Yes (asgn r) (seeds 8647) :=
  moveClause r 8647 (sparseMask 0x50d05810687) (by decide +kernel) fun h =>
  let h0 := neg h (eq648 r) rfl
  let h1 := neg h (eq837 r) rfl
  let h2 := neg h (eq706 r) rfl
  r.q.triangle 4 6 5 h0 h1 h2

theorem seed8649 (r : Model) : Yes (asgn r) (seeds 8649) :=
  moveClause r 8649 (sparseMask 0x136154b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2783 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.2

theorem seed8650 (r : Model) : Yes (asgn r) (seeds 8650) :=
  moveClause r 8650 (sparseMask 0x14f154d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2784 r) rfl
  let h1 := neg h (eq169 r) rfl
  h0.1 h1

theorem seed8651 (r : Model) : Yes (asgn r) (seeds 8651) :=
  moveClause r 8651 (sparseMask 0xf2154d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2784 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.1

theorem seed8652 (r : Model) : Yes (asgn r) (seeds 8652) :=
  moveClause r 8652 (sparseMask 0xf6154f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2785 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.1

theorem seed8653 (r : Model) : Yes (asgn r) (seeds 8653) :=
  moveClause r 8653 (sparseMask 0xfa1551) (by decide +kernel) fun h =>
  let h0 := neg h (eq2786 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.1

theorem seed8655 (r : Model) : Yes (asgn r) (seeds 8655) :=
  moveClause r 8655 (sparseMask 0x50d05b306eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq648 r) rfl
  let h1 := neg h (eq887 r) rfl
  let h2 := neg h (eq731 r) rfl
  r.q.triangle 4 6 7 h0 h1 h2

theorem seed8657 (r : Model) : Yes (asgn r) (seeds 8657) :=
  moveClause r 8657 (sparseMask 0xf21553) (by decide +kernel) fun h =>
  let h0 := neg h (eq2787 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.1

theorem seed8658 (r : Model) : Yes (asgn r) (seeds 8658) :=
  moveClause r 8658 (sparseMask 0x1841553) (by decide +kernel) fun h =>
  let h0 := neg h (eq2787 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed8659 (r : Model) : Yes (asgn r) (seeds 8659) :=
  moveClause r 8659 (sparseMask 0xf61555) (by decide +kernel) fun h =>
  let h0 := neg h (eq2788 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.1

theorem seed8660 (r : Model) : Yes (asgn r) (seeds 8660) :=
  moveClause r 8660 (sparseMask 0x1881555) (by decide +kernel) fun h =>
  let h0 := neg h (eq2788 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed8661 (r : Model) : Yes (asgn r) (seeds 8661) :=
  moveClause r 8661 (sparseMask 0x1571557) (by decide +kernel) fun h =>
  let h0 := neg h (eq2789 r) rfl
  let h1 := neg h (eq173 r) rfl
  h0.1 h1

theorem seed8662 (r : Model) : Yes (asgn r) (seeds 8662) :=
  moveClause r 8662 (sparseMask 0xfa1557) (by decide +kernel) fun h =>
  let h0 := neg h (eq2789 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.1

theorem seed8663 (r : Model) : Yes (asgn r) (seeds 8663) :=
  moveClause r 8663 (sparseMask 0x18c1557) (by decide +kernel) fun h =>
  let h0 := neg h (eq2789 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed8666 (r : Model) : Yes (asgn r) (seeds 8666) :=
  moveClause r 8666 (sparseMask 0x50d05c906f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq648 r) rfl
  let h1 := neg h (eq890 r) rfl
  let h2 := neg h (eq742 r) rfl
  r.q.triangle 4 6 8 h0 h1 h2

theorem seed8668 (r : Model) : Yes (asgn r) (seeds 8668) :=
  moveClause r 8668 (sparseMask 0xf61559) (by decide +kernel) fun h =>
  let h0 := neg h (eq2790 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.1

theorem seed8669 (r : Model) : Yes (asgn r) (seeds 8669) :=
  moveClause r 8669 (sparseMask 0x1a41559) (by decide +kernel) fun h =>
  let h0 := neg h (eq2790 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed8670 (r : Model) : Yes (asgn r) (seeds 8670) :=
  moveClause r 8670 (sparseMask 0xfa155b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2791 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.1

theorem seed8671 (r : Model) : Yes (asgn r) (seeds 8671) :=
  moveClause r 8671 (sparseMask 0x1a8155b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2791 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed8674 (r : Model) : Yes (asgn r) (seeds 8674) :=
  moveClause r 8674 (sparseMask 0x50d05dd06f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq648 r) rfl
  let h1 := neg h (eq893 r) rfl
  let h2 := neg h (eq752 r) rfl
  r.q.triangle 4 6 9 h0 h1 h2

theorem seed8676 (r : Model) : Yes (asgn r) (seeds 8676) :=
  moveClause r 8676 (sparseMask 0x157155d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2792 r) rfl
  let h1 := neg h (eq173 r) rfl
  h0.1 h1

theorem seed8677 (r : Model) : Yes (asgn r) (seeds 8677) :=
  moveClause r 8677 (sparseMask 0x1be155d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2792 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed8680 (r : Model) : Yes (asgn r) (seeds 8680) :=
  moveClause r 8680 (sparseMask 0x50d05ed06fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq648 r) rfl
  let h1 := neg h (eq896 r) rfl
  let h2 := neg h (eq760 r) rfl
  r.q.triangle 4 6 10 h0 h1 h2

theorem seed8685 (r : Model) : Yes (asgn r) (seeds 8685) :=
  moveClause r 8685 (sparseMask 0x247029b0513) (by decide +kernel) fun h =>
  let h0 := neg h (eq651 r) rfl
  let h1 := neg h (eq335 r) rfl
  let h2 := neg h (eq293 r) rfl
  r.q.triangle 4 7 1 h0 h1 h2

theorem seed8687 (r : Model) : Yes (asgn r) (seeds 8687) :=
  moveClause r 8687 (sparseMask 0x35503a90513) (by decide +kernel) fun h =>
  let h0 := neg h (eq651 r) rfl
  let h1 := neg h (eq470 r) rfl
  let h2 := neg h (eq428 r) rfl
  r.q.triangle 4 7 2 h0 h1 h2

theorem seed8689 (r : Model) : Yes (asgn r) (seeds 8689) :=
  moveClause r 8689 (sparseMask 0xe6155f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2803 r) rfl
  let h1 := pos h (eq116 r) rfl
  h1 h0.2.2

theorem seed8690 (r : Model) : Yes (asgn r) (seeds 8690) :=
  moveClause r 8690 (sparseMask 0xea1561) (by decide +kernel) fun h =>
  let h0 := neg h (eq2804 r) rfl
  let h1 := pos h (eq118 r) rfl
  h1 h0.2.2

theorem seed8691 (r : Model) : Yes (asgn r) (seeds 8691) :=
  moveClause r 8691 (sparseMask 0x981563) (by decide +kernel) fun h =>
  let h0 := neg h (eq2805 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.1

theorem seed8692 (r : Model) : Yes (asgn r) (seeds 8692) :=
  moveClause r 8692 (sparseMask 0x9c1565) (by decide +kernel) fun h =>
  let h0 := neg h (eq2806 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed8693 (r : Model) : Yes (asgn r) (seeds 8693) :=
  moveClause r 8693 (sparseMask 0xa01567) (by decide +kernel) fun h =>
  let h0 := neg h (eq2807 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.1

theorem seed8695 (r : Model) : Yes (asgn r) (seeds 8695) :=
  moveClause r 8695 (sparseMask 0x45d04b10513) (by decide +kernel) fun h =>
  let h0 := neg h (eq651 r) rfl
  let h1 := neg h (eq602 r) rfl
  let h2 := neg h (eq560 r) rfl
  r.q.triangle 4 7 3 h0 h1 h2

theorem seed8697 (r : Model) : Yes (asgn r) (seeds 8697) :=
  moveClause r 8697 (sparseMask 0x5130581069d) (by decide +kernel) fun h =>
  let h0 := neg h (eq651 r) rfl
  let h1 := neg h (eq848 r) rfl
  let h2 := neg h (eq706 r) rfl
  r.q.triangle 4 7 5 h0 h1 h2

theorem seed8699 (r : Model) : Yes (asgn r) (seeds 8699) :=
  moveClause r 8699 (sparseMask 0x1321569) (by decide +kernel) fun h =>
  let h0 := neg h (eq2813 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.2

theorem seed8700 (r : Model) : Yes (asgn r) (seeds 8700) :=
  moveClause r 8700 (sparseMask 0xf2156b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2814 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.1

theorem seed8701 (r : Model) : Yes (asgn r) (seeds 8701) :=
  moveClause r 8701 (sparseMask 0xf6156d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2815 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.1

theorem seed8702 (r : Model) : Yes (asgn r) (seeds 8702) :=
  moveClause r 8702 (sparseMask 0xfa156f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2816 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.1

theorem seed8705 (r : Model) : Yes (asgn r) (seeds 8705) :=
  moveClause r 8705 (sparseMask 0x513059b0771) (by decide +kernel) fun h =>
  let h0 := neg h (eq651 r) rfl
  let h1 := neg h (eq954 r) rfl
  let h2 := neg h (eq719 r) rfl
  r.q.triangle 4 7 6 h0 h1 h2

theorem seed8707 (r : Model) : Yes (asgn r) (seeds 8707) :=
  moveClause r 8707 (sparseMask 0xf21571) (by decide +kernel) fun h =>
  let h0 := neg h (eq2817 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.1

theorem seed8708 (r : Model) : Yes (asgn r) (seeds 8708) :=
  moveClause r 8708 (sparseMask 0x1621571) (by decide +kernel) fun h =>
  let h0 := neg h (eq2817 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.2

theorem seed8709 (r : Model) : Yes (asgn r) (seeds 8709) :=
  moveClause r 8709 (sparseMask 0xf61573) (by decide +kernel) fun h =>
  let h0 := neg h (eq2818 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.1

theorem seed8710 (r : Model) : Yes (asgn r) (seeds 8710) :=
  moveClause r 8710 (sparseMask 0x1661573) (by decide +kernel) fun h =>
  let h0 := neg h (eq2818 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.2

theorem seed8711 (r : Model) : Yes (asgn r) (seeds 8711) :=
  moveClause r 8711 (sparseMask 0x17d1575) (by decide +kernel) fun h =>
  let h0 := neg h (eq2819 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed8712 (r : Model) : Yes (asgn r) (seeds 8712) :=
  moveClause r 8712 (sparseMask 0xfa1575) (by decide +kernel) fun h =>
  let h0 := neg h (eq2819 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.1

theorem seed8715 (r : Model) : Yes (asgn r) (seeds 8715) :=
  moveClause r 8715 (sparseMask 0x51305c907b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq651 r) rfl
  let h1 := neg h (eq990 r) rfl
  let h2 := neg h (eq742 r) rfl
  r.q.triangle 4 7 8 h0 h1 h2

theorem seed8717 (r : Model) : Yes (asgn r) (seeds 8717) :=
  moveClause r 8717 (sparseMask 0x1a41577) (by decide +kernel) fun h =>
  let h0 := neg h (eq2820 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed8718 (r : Model) : Yes (asgn r) (seeds 8718) :=
  moveClause r 8718 (sparseMask 0x1a81579) (by decide +kernel) fun h =>
  let h0 := neg h (eq2821 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed8721 (r : Model) : Yes (asgn r) (seeds 8721) :=
  moveClause r 8721 (sparseMask 0x51305dd07bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq651 r) rfl
  let h1 := neg h (eq993 r) rfl
  let h2 := neg h (eq752 r) rfl
  r.q.triangle 4 7 9 h0 h1 h2

theorem seed8723 (r : Model) : Yes (asgn r) (seeds 8723) :=
  moveClause r 8723 (sparseMask 0x1be157b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2822 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed8726 (r : Model) : Yes (asgn r) (seeds 8726) :=
  moveClause r 8726 (sparseMask 0x51305ed07c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq651 r) rfl
  let h1 := neg h (eq996 r) rfl
  let h2 := neg h (eq760 r) rfl
  r.q.triangle 4 7 10 h0 h1 h2

theorem seed8731 (r : Model) : Yes (asgn r) (seeds 8731) :=
  moveClause r 8731 (sparseMask 0x8157d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2823 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed8732 (r : Model) : Yes (asgn r) (seeds 8732) :=
  moveClause r 8732 (sparseMask 0xe157f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2824 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed8733 (r : Model) : Yes (asgn r) (seeds 8733) :=
  moveClause r 8733 (sparseMask 0x141581) (by decide +kernel) fun h =>
  let h0 := neg h (eq2825 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed8734 (r : Model) : Yes (asgn r) (seeds 8734) :=
  moveClause r 8734 (sparseMask 0xf61583) (by decide +kernel) fun h =>
  let h0 := neg h (eq2826 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.2

theorem seed8735 (r : Model) : Yes (asgn r) (seeds 8735) :=
  moveClause r 8735 (sparseMask 0xfa1585) (by decide +kernel) fun h =>
  let h0 := neg h (eq2827 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.2

theorem seed8737 (r : Model) : Yes (asgn r) (seeds 8737) :=
  moveClause r 8737 (sparseMask 0x24702b10519) (by decide +kernel) fun h =>
  let h0 := neg h (eq654 r) rfl
  let h1 := neg h (eq346 r) rfl
  let h2 := neg h (eq293 r) rfl
  r.q.triangle 4 8 1 h0 h1 h2

theorem seed8740 (r : Model) : Yes (asgn r) (seeds 8740) :=
  moveClause r 8740 (sparseMask 0x45d04c70519) (by decide +kernel) fun h =>
  let h0 := neg h (eq654 r) rfl
  let h1 := neg h (eq613 r) rfl
  let h2 := neg h (eq560 r) rfl
  r.q.triangle 4 8 3 h0 h1 h2

theorem seed8742 (r : Model) : Yes (asgn r) (seeds 8742) :=
  moveClause r 8742 (sparseMask 0x1231587) (by decide +kernel) fun h =>
  let h0 := neg h (eq2838 r) rfl
  let h1 := neg h (eq147 r) rfl
  h0.1 h1

theorem seed8743 (r : Model) : Yes (asgn r) (seeds 8743) :=
  moveClause r 8743 (sparseMask 0xe61587) (by decide +kernel) fun h =>
  let h0 := neg h (eq2838 r) rfl
  let h1 := pos h (eq116 r) rfl
  h1 h0.2.2

theorem seed8744 (r : Model) : Yes (asgn r) (seeds 8744) :=
  moveClause r 8744 (sparseMask 0x14f1589) (by decide +kernel) fun h =>
  let h0 := neg h (eq2839 r) rfl
  let h1 := neg h (eq169 r) rfl
  h0.1 h1

theorem seed8745 (r : Model) : Yes (asgn r) (seeds 8745) :=
  moveClause r 8745 (sparseMask 0xea1589) (by decide +kernel) fun h =>
  let h0 := neg h (eq2839 r) rfl
  let h1 := pos h (eq118 r) rfl
  h1 h0.2.2

theorem seed8746 (r : Model) : Yes (asgn r) (seeds 8746) :=
  moveClause r 8746 (sparseMask 0x175158b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2840 r) rfl
  let h1 := neg h (eq188 r) rfl
  h0.1 h1

theorem seed8747 (r : Model) : Yes (asgn r) (seeds 8747) :=
  moveClause r 8747 (sparseMask 0xd6158d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2841 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.1

theorem seed8748 (r : Model) : Yes (asgn r) (seeds 8748) :=
  moveClause r 8748 (sparseMask 0xf6158d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2841 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.2

theorem seed8749 (r : Model) : Yes (asgn r) (seeds 8749) :=
  moveClause r 8749 (sparseMask 0x19d158f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2842 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed8750 (r : Model) : Yes (asgn r) (seeds 8750) :=
  moveClause r 8750 (sparseMask 0xda158f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2842 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.1

theorem seed8752 (r : Model) : Yes (asgn r) (seeds 8752) :=
  moveClause r 8752 (sparseMask 0x519058106b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq654 r) rfl
  let h1 := neg h (eq858 r) rfl
  let h2 := neg h (eq706 r) rfl
  r.q.triangle 4 8 5 h0 h1 h2

theorem seed8754 (r : Model) : Yes (asgn r) (seeds 8754) :=
  moveClause r 8754 (sparseMask 0x519059b0783) (by decide +kernel) fun h =>
  let h0 := neg h (eq654 r) rfl
  let h1 := neg h (eq963 r) rfl
  let h2 := neg h (eq719 r) rfl
  r.q.triangle 4 8 6 h0 h1 h2

theorem seed8756 (r : Model) : Yes (asgn r) (seeds 8756) :=
  moveClause r 8756 (sparseMask 0x1751591) (by decide +kernel) fun h =>
  let h0 := neg h (eq2847 r) rfl
  let h1 := neg h (eq188 r) rfl
  h0.1 h1

theorem seed8757 (r : Model) : Yes (asgn r) (seeds 8757) :=
  moveClause r 8757 (sparseMask 0x15e1591) (by decide +kernel) fun h =>
  let h0 := neg h (eq2847 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.2

theorem seed8758 (r : Model) : Yes (asgn r) (seeds 8758) :=
  moveClause r 8758 (sparseMask 0x1991593) (by decide +kernel) fun h =>
  let h0 := neg h (eq2848 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed8759 (r : Model) : Yes (asgn r) (seeds 8759) :=
  moveClause r 8759 (sparseMask 0xf61593) (by decide +kernel) fun h =>
  let h0 := neg h (eq2848 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.1

theorem seed8760 (r : Model) : Yes (asgn r) (seeds 8760) :=
  moveClause r 8760 (sparseMask 0x1661593) (by decide +kernel) fun h =>
  let h0 := neg h (eq2848 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.2

theorem seed8761 (r : Model) : Yes (asgn r) (seeds 8761) :=
  moveClause r 8761 (sparseMask 0x19d1595) (by decide +kernel) fun h =>
  let h0 := neg h (eq2849 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed8762 (r : Model) : Yes (asgn r) (seeds 8762) :=
  moveClause r 8762 (sparseMask 0xfa1595) (by decide +kernel) fun h =>
  let h0 := neg h (eq2849 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.1

theorem seed8763 (r : Model) : Yes (asgn r) (seeds 8763) :=
  moveClause r 8763 (sparseMask 0x16a1595) (by decide +kernel) fun h =>
  let h0 := neg h (eq2849 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.2

theorem seed8766 (r : Model) : Yes (asgn r) (seeds 8766) :=
  moveClause r 8766 (sparseMask 0x51905b3083f) (by decide +kernel) fun h =>
  let h0 := neg h (eq654 r) rfl
  let h1 := neg h (eq1057 r) rfl
  let h2 := neg h (eq731 r) rfl
  r.q.triangle 4 8 7 h0 h1 h2

theorem seed8768 (r : Model) : Yes (asgn r) (seeds 8768) :=
  moveClause r 8768 (sparseMask 0x1991597) (by decide +kernel) fun h =>
  let h0 := neg h (eq2850 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed8769 (r : Model) : Yes (asgn r) (seeds 8769) :=
  moveClause r 8769 (sparseMask 0xf61597) (by decide +kernel) fun h =>
  let h0 := neg h (eq2850 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.1

theorem seed8770 (r : Model) : Yes (asgn r) (seeds 8770) :=
  moveClause r 8770 (sparseMask 0x1881597) (by decide +kernel) fun h =>
  let h0 := neg h (eq2850 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed8771 (r : Model) : Yes (asgn r) (seeds 8771) :=
  moveClause r 8771 (sparseMask 0x19d1599) (by decide +kernel) fun h =>
  let h0 := neg h (eq2851 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed8772 (r : Model) : Yes (asgn r) (seeds 8772) :=
  moveClause r 8772 (sparseMask 0xfa1599) (by decide +kernel) fun h =>
  let h0 := neg h (eq2851 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.1

theorem seed8773 (r : Model) : Yes (asgn r) (seeds 8773) :=
  moveClause r 8773 (sparseMask 0x18c1599) (by decide +kernel) fun h =>
  let h0 := neg h (eq2851 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed8776 (r : Model) : Yes (asgn r) (seeds 8776) :=
  moveClause r 8776 (sparseMask 0x51905dd0871) (by decide +kernel) fun h =>
  let h0 := neg h (eq654 r) rfl
  let h1 := neg h (eq1082 r) rfl
  let h2 := neg h (eq752 r) rfl
  r.q.triangle 4 8 9 h0 h1 h2

theorem seed8778 (r : Model) : Yes (asgn r) (seeds 8778) :=
  moveClause r 8778 (sparseMask 0x19d159b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2852 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed8779 (r : Model) : Yes (asgn r) (seeds 8779) :=
  moveClause r 8779 (sparseMask 0x1be159b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2852 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed8782 (r : Model) : Yes (asgn r) (seeds 8782) :=
  moveClause r 8782 (sparseMask 0x51905ed0877) (by decide +kernel) fun h =>
  let h0 := neg h (eq654 r) rfl
  let h1 := neg h (eq1085 r) rfl
  let h2 := neg h (eq760 r) rfl
  r.q.triangle 4 8 10 h0 h1 h2

theorem seed8786 (r : Model) : Yes (asgn r) (seeds 8786) :=
  moveClause r 8786 (sparseMask 0xdf01ad051f) (by decide +kernel) fun h =>
  let h0 := neg h (eq657 r) rfl
  let h1 := neg h (eq216 r) rfl
  let h2 := neg h (eq113 r) rfl
  r.q.triangle 4 9 0 h0 h1 h2

theorem seed8788 (r : Model) : Yes (asgn r) (seeds 8788) :=
  moveClause r 8788 (sparseMask 0x8159d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2853 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed8789 (r : Model) : Yes (asgn r) (seeds 8789) :=
  moveClause r 8789 (sparseMask 0xe159f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2854 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed8790 (r : Model) : Yes (asgn r) (seeds 8790) :=
  moveClause r 8790 (sparseMask 0x1415a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2855 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed8791 (r : Model) : Yes (asgn r) (seeds 8791) :=
  moveClause r 8791 (sparseMask 0x1a15a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2856 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed8792 (r : Model) : Yes (asgn r) (seeds 8792) :=
  moveClause r 8792 (sparseMask 0x1b715a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2857 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed8793 (r : Model) : Yes (asgn r) (seeds 8793) :=
  moveClause r 8793 (sparseMask 0xfa15a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2857 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.2

theorem seed8795 (r : Model) : Yes (asgn r) (seeds 8795) :=
  moveClause r 8795 (sparseMask 0x24702c5051f) (by decide +kernel) fun h =>
  let h0 := neg h (eq657 r) rfl
  let h1 := neg h (eq356 r) rfl
  let h2 := neg h (eq293 r) rfl
  r.q.triangle 4 9 1 h0 h1 h2

theorem seed8797 (r : Model) : Yes (asgn r) (seeds 8797) :=
  moveClause r 8797 (sparseMask 0x2e15a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2858 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed8798 (r : Model) : Yes (asgn r) (seeds 8798) :=
  moveClause r 8798 (sparseMask 0x3815a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2859 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed8799 (r : Model) : Yes (asgn r) (seeds 8799) :=
  moveClause r 8799 (sparseMask 0xea15a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2859 r) rfl
  let h1 := pos h (eq118 r) rfl
  h1 h0.2.2

theorem seed8800 (r : Model) : Yes (asgn r) (seeds 8800) :=
  moveClause r 8800 (sparseMask 0x4215ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq2860 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed8801 (r : Model) : Yes (asgn r) (seeds 8801) :=
  moveClause r 8801 (sparseMask 0xee15ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq2860 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2.2

theorem seed8802 (r : Model) : Yes (asgn r) (seeds 8802) :=
  moveClause r 8802 (sparseMask 0x4c15ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq2861 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed8803 (r : Model) : Yes (asgn r) (seeds 8803) :=
  moveClause r 8803 (sparseMask 0xf215ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq2861 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.2

theorem seed8804 (r : Model) : Yes (asgn r) (seeds 8804) :=
  moveClause r 8804 (sparseMask 0x6015af) (by decide +kernel) fun h =>
  let h0 := neg h (eq2862 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed8807 (r : Model) : Yes (asgn r) (seeds 8807) :=
  moveClause r 8807 (sparseMask 0x8c15b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2863 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed8808 (r : Model) : Yes (asgn r) (seeds 8808) :=
  moveClause r 8808 (sparseMask 0x9015b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2864 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed8809 (r : Model) : Yes (asgn r) (seeds 8809) :=
  moveClause r 8809 (sparseMask 0xea15b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2864 r) rfl
  let h1 := pos h (eq118 r) rfl
  h1 h0.2.2

theorem seed8810 (r : Model) : Yes (asgn r) (seeds 8810) :=
  moveClause r 8810 (sparseMask 0xee15b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2865 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2.2

theorem seed8811 (r : Model) : Yes (asgn r) (seeds 8811) :=
  moveClause r 8811 (sparseMask 0x9815b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2866 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.1

theorem seed8812 (r : Model) : Yes (asgn r) (seeds 8812) :=
  moveClause r 8812 (sparseMask 0xf215b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2866 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.2

theorem seed8813 (r : Model) : Yes (asgn r) (seeds 8813) :=
  moveClause r 8813 (sparseMask 0x1b715b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2867 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed8814 (r : Model) : Yes (asgn r) (seeds 8814) :=
  moveClause r 8814 (sparseMask 0xa015b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2867 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.1

theorem seed8816 (r : Model) : Yes (asgn r) (seeds 8816) :=
  moveClause r 8816 (sparseMask 0x45d04db051f) (by decide +kernel) fun h =>
  let h0 := neg h (eq657 r) rfl
  let h1 := neg h (eq623 r) rfl
  let h2 := neg h (eq560 r) rfl
  r.q.triangle 4 9 3 h0 h1 h2

theorem seed8818 (r : Model) : Yes (asgn r) (seeds 8818) :=
  moveClause r 8818 (sparseMask 0xe615bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2868 r) rfl
  let h1 := pos h (eq116 r) rfl
  h1 h0.2.2

theorem seed8819 (r : Model) : Yes (asgn r) (seeds 8819) :=
  moveClause r 8819 (sparseMask 0xea15bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2869 r) rfl
  let h1 := pos h (eq118 r) rfl
  h1 h0.2.2

end ElevenFiveSAT
