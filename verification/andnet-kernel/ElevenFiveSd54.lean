import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed9720 (r : Model) : Yes (asgn r) (seeds 9720) :=
  moveClause r 9720 (sparseMask 0x15817e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3197 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed9722 (r : Model) : Yes (asgn r) (seeds 9722) :=
  moveClause r 9722 (sparseMask 0xd006f0391) (by decide +kernel) fun h =>
  let h0 := neg h (eq8 r) rfl
  let h1 := neg h (eq458 r) rfl
  let h2 := neg h (eq57 r) rfl
  r.q.route 6 0 2 h0 h1 h2

theorem seed9724 (r : Model) : Yes (asgn r) (seeds 9724) :=
  moveClause r 9724 (sparseMask 0x2f17eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3198 r) rfl
  let h1 := neg h (eq25 r) rfl
  h0.1 h1

theorem seed9725 (r : Model) : Yes (asgn r) (seeds 9725) :=
  moveClause r 9725 (sparseMask 0x8c17eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3198 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed9726 (r : Model) : Yes (asgn r) (seeds 9726) :=
  moveClause r 9726 (sparseMask 0x11c17eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3198 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2.2

theorem seed9727 (r : Model) : Yes (asgn r) (seeds 9727) :=
  moveClause r 9727 (sparseMask 0x4317ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq3199 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.1 h1

theorem seed9728 (r : Model) : Yes (asgn r) (seeds 9728) :=
  moveClause r 9728 (sparseMask 0x9417ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq3199 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed9729 (r : Model) : Yes (asgn r) (seeds 9729) :=
  moveClause r 9729 (sparseMask 0x14c17ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq3199 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed9730 (r : Model) : Yes (asgn r) (seeds 9730) :=
  moveClause r 9730 (sparseMask 0x4d17ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq3200 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed9731 (r : Model) : Yes (asgn r) (seeds 9731) :=
  moveClause r 9731 (sparseMask 0x9817ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq3200 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.1

theorem seed9732 (r : Model) : Yes (asgn r) (seeds 9732) :=
  moveClause r 9732 (sparseMask 0x15017ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq3200 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed9733 (r : Model) : Yes (asgn r) (seeds 9733) :=
  moveClause r 9733 (sparseMask 0x9c17f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3201 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed9734 (r : Model) : Yes (asgn r) (seeds 9734) :=
  moveClause r 9734 (sparseMask 0x15417f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3201 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed9735 (r : Model) : Yes (asgn r) (seeds 9735) :=
  moveClause r 9735 (sparseMask 0xa017f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3202 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.1

theorem seed9736 (r : Model) : Yes (asgn r) (seeds 9736) :=
  moveClause r 9736 (sparseMask 0x15817f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3202 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed9738 (r : Model) : Yes (asgn r) (seeds 9738) :=
  moveClause r 9738 (sparseMask 0xd00a800af) (by decide +kernel) fun h =>
  let h0 := neg h (eq8 r) rfl
  let h1 := neg h (eq89 r) rfl
  let h2 := pos h (eq85 r) rfl
  h2 ((r.q.mono 6 0 3 h0 (swap r 3 6 h1)))

theorem seed9739 (r : Model) : Yes (asgn r) (seeds 9739) :=
  moveClause r 9739 (sparseMask 0xd00a90499) (by decide +kernel) fun h =>
  let h0 := neg h (eq8 r) rfl
  let h1 := neg h (eq590 r) rfl
  let h2 := neg h (eq86 r) rfl
  r.q.route 6 0 3 h0 h1 h2

theorem seed9741 (r : Model) : Yes (asgn r) (seeds 9741) :=
  moveClause r 9741 (sparseMask 0x2f17f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3203 r) rfl
  let h1 := neg h (eq25 r) rfl
  h0.1 h1

theorem seed9742 (r : Model) : Yes (asgn r) (seeds 9742) :=
  moveClause r 9742 (sparseMask 0xc617f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3203 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.1

theorem seed9743 (r : Model) : Yes (asgn r) (seeds 9743) :=
  moveClause r 9743 (sparseMask 0x11c17f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3203 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2.2

theorem seed9744 (r : Model) : Yes (asgn r) (seeds 9744) :=
  moveClause r 9744 (sparseMask 0x4317f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3204 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.1 h1

theorem seed9745 (r : Model) : Yes (asgn r) (seeds 9745) :=
  moveClause r 9745 (sparseMask 0x14c17f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3204 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed9746 (r : Model) : Yes (asgn r) (seeds 9746) :=
  moveClause r 9746 (sparseMask 0x4d17f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3205 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed9747 (r : Model) : Yes (asgn r) (seeds 9747) :=
  moveClause r 9747 (sparseMask 0xd217f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3205 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.1

theorem seed9748 (r : Model) : Yes (asgn r) (seeds 9748) :=
  moveClause r 9748 (sparseMask 0x15017f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3205 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed9749 (r : Model) : Yes (asgn r) (seeds 9749) :=
  moveClause r 9749 (sparseMask 0x5717fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3206 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

theorem seed9750 (r : Model) : Yes (asgn r) (seeds 9750) :=
  moveClause r 9750 (sparseMask 0xd617fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3206 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.1

theorem seed9751 (r : Model) : Yes (asgn r) (seeds 9751) :=
  moveClause r 9751 (sparseMask 0x15417fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3206 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed9752 (r : Model) : Yes (asgn r) (seeds 9752) :=
  moveClause r 9752 (sparseMask 0xda17fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3207 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.1

theorem seed9753 (r : Model) : Yes (asgn r) (seeds 9753) :=
  moveClause r 9753 (sparseMask 0x15817fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3207 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed9755 (r : Model) : Yes (asgn r) (seeds 9755) :=
  moveClause r 9755 (sparseMask 0xd00e200e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq8 r) rfl
  let h1 := neg h (eq118 r) rfl
  let h2 := pos h (eq114 r) rfl
  h2 ((r.q.mono 6 0 4 h0 (swap r 4 6 h1)))

theorem seed9756 (r : Model) : Yes (asgn r) (seeds 9756) :=
  moveClause r 9756 (sparseMask 0xd00e3059b) (by decide +kernel) fun h =>
  let h0 := neg h (eq8 r) rfl
  let h1 := neg h (eq719 r) rfl
  let h2 := neg h (eq115 r) rfl
  r.q.route 6 0 4 h0 h1 h2

theorem seed9758 (r : Model) : Yes (asgn r) (seeds 9758) :=
  moveClause r 9758 (sparseMask 0x2f17ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq3208 r) rfl
  let h1 := neg h (eq25 r) rfl
  h0.1 h1

theorem seed9759 (r : Model) : Yes (asgn r) (seeds 9759) :=
  moveClause r 9759 (sparseMask 0x10017ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq3208 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2.1

theorem seed9760 (r : Model) : Yes (asgn r) (seeds 9760) :=
  moveClause r 9760 (sparseMask 0x11c17ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq3208 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2.2

theorem seed9761 (r : Model) : Yes (asgn r) (seeds 9761) :=
  moveClause r 9761 (sparseMask 0x431801) (by decide +kernel) fun h =>
  let h0 := neg h (eq3209 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.1 h1

theorem seed9762 (r : Model) : Yes (asgn r) (seeds 9762) :=
  moveClause r 9762 (sparseMask 0x1081801) (by decide +kernel) fun h =>
  let h0 := neg h (eq3209 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.1

theorem seed9763 (r : Model) : Yes (asgn r) (seeds 9763) :=
  moveClause r 9763 (sparseMask 0x14c1801) (by decide +kernel) fun h =>
  let h0 := neg h (eq3209 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed9764 (r : Model) : Yes (asgn r) (seeds 9764) :=
  moveClause r 9764 (sparseMask 0x4d1803) (by decide +kernel) fun h =>
  let h0 := neg h (eq3210 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed9765 (r : Model) : Yes (asgn r) (seeds 9765) :=
  moveClause r 9765 (sparseMask 0x10c1803) (by decide +kernel) fun h =>
  let h0 := neg h (eq3210 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.1

theorem seed9766 (r : Model) : Yes (asgn r) (seeds 9766) :=
  moveClause r 9766 (sparseMask 0x1501803) (by decide +kernel) fun h =>
  let h0 := neg h (eq3210 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed9767 (r : Model) : Yes (asgn r) (seeds 9767) :=
  moveClause r 9767 (sparseMask 0x1101805) (by decide +kernel) fun h =>
  let h0 := neg h (eq3211 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.1

theorem seed9768 (r : Model) : Yes (asgn r) (seeds 9768) :=
  moveClause r 9768 (sparseMask 0x1541805) (by decide +kernel) fun h =>
  let h0 := neg h (eq3211 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed9769 (r : Model) : Yes (asgn r) (seeds 9769) :=
  moveClause r 9769 (sparseMask 0x611807) (by decide +kernel) fun h =>
  let h0 := neg h (eq3212 r) rfl
  let h1 := neg h (eq50 r) rfl
  h0.1 h1

theorem seed9770 (r : Model) : Yes (asgn r) (seeds 9770) :=
  moveClause r 9770 (sparseMask 0x1141807) (by decide +kernel) fun h =>
  let h0 := neg h (eq3212 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.1

theorem seed9771 (r : Model) : Yes (asgn r) (seeds 9771) :=
  moveClause r 9771 (sparseMask 0x1581807) (by decide +kernel) fun h =>
  let h0 := neg h (eq3212 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed9773 (r : Model) : Yes (asgn r) (seeds 9773) :=
  moveClause r 9773 (sparseMask 0xd0030011b) (by decide +kernel) fun h =>
  let h0 := neg h (eq8 r) rfl
  let h1 := neg h (eq143 r) rfl
  let h2 := pos h (eq25 r) rfl
  h2 ((r.q.mono 6 0 5 h0 (swap r 5 6 h1)))

theorem seed9774 (r : Model) : Yes (asgn r) (seeds 9774) :=
  moveClause r 9774 (sparseMask 0xd01190687) (by decide +kernel) fun h =>
  let h0 := neg h (eq8 r) rfl
  let h1 := neg h (eq837 r) rfl
  let h2 := neg h (eq142 r) rfl
  r.q.route 6 0 5 h0 h1 h2

theorem seed9776 (r : Model) : Yes (asgn r) (seeds 9776) :=
  moveClause r 9776 (sparseMask 0x431809) (by decide +kernel) fun h =>
  let h0 := neg h (eq3213 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.1 h1

theorem seed9777 (r : Model) : Yes (asgn r) (seeds 9777) :=
  moveClause r 9777 (sparseMask 0x1361809) (by decide +kernel) fun h =>
  let h0 := neg h (eq3213 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.1

theorem seed9778 (r : Model) : Yes (asgn r) (seeds 9778) :=
  moveClause r 9778 (sparseMask 0x14c1809) (by decide +kernel) fun h =>
  let h0 := neg h (eq3213 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed9779 (r : Model) : Yes (asgn r) (seeds 9779) :=
  moveClause r 9779 (sparseMask 0x4d180b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3214 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed9780 (r : Model) : Yes (asgn r) (seeds 9780) :=
  moveClause r 9780 (sparseMask 0x13a180b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3214 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.1

theorem seed9781 (r : Model) : Yes (asgn r) (seeds 9781) :=
  moveClause r 9781 (sparseMask 0x150180b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3214 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed9782 (r : Model) : Yes (asgn r) (seeds 9782) :=
  moveClause r 9782 (sparseMask 0x57180d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3215 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

theorem seed9783 (r : Model) : Yes (asgn r) (seeds 9783) :=
  moveClause r 9783 (sparseMask 0x13e180d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3215 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.1

theorem seed9784 (r : Model) : Yes (asgn r) (seeds 9784) :=
  moveClause r 9784 (sparseMask 0x154180d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3215 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed9785 (r : Model) : Yes (asgn r) (seeds 9785) :=
  moveClause r 9785 (sparseMask 0x142180f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3216 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.1

theorem seed9786 (r : Model) : Yes (asgn r) (seeds 9786) :=
  moveClause r 9786 (sparseMask 0x158180f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3216 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed9788 (r : Model) : Yes (asgn r) (seeds 9788) :=
  moveClause r 9788 (sparseMask 0x4501470771) (by decide +kernel) fun h =>
  let h0 := neg h (eq165 r) rfl
  let h1 := neg h (eq36 r) rfl
  let h2 := neg h (eq954 r) rfl
  r.q.triangle 6 0 7 h0 h1 h2

theorem seed9790 (r : Model) : Yes (asgn r) (seeds 9790) :=
  moveClause r 9790 (sparseMask 0x4d1811) (by decide +kernel) fun h =>
  let h0 := neg h (eq3217 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed9791 (r : Model) : Yes (asgn r) (seeds 9791) :=
  moveClause r 9791 (sparseMask 0x1501811) (by decide +kernel) fun h =>
  let h0 := neg h (eq3217 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.1

theorem seed9792 (r : Model) : Yes (asgn r) (seeds 9792) :=
  moveClause r 9792 (sparseMask 0x1841811) (by decide +kernel) fun h =>
  let h0 := neg h (eq3217 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed9793 (r : Model) : Yes (asgn r) (seeds 9793) :=
  moveClause r 9793 (sparseMask 0x1541813) (by decide +kernel) fun h =>
  let h0 := neg h (eq3218 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.1

theorem seed9794 (r : Model) : Yes (asgn r) (seeds 9794) :=
  moveClause r 9794 (sparseMask 0x1881813) (by decide +kernel) fun h =>
  let h0 := neg h (eq3218 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed9795 (r : Model) : Yes (asgn r) (seeds 9795) :=
  moveClause r 9795 (sparseMask 0x1581815) (by decide +kernel) fun h =>
  let h0 := neg h (eq3219 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.1

theorem seed9796 (r : Model) : Yes (asgn r) (seeds 9796) :=
  moveClause r 9796 (sparseMask 0x18c1815) (by decide +kernel) fun h =>
  let h0 := neg h (eq3219 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed9798 (r : Model) : Yes (asgn r) (seeds 9798) :=
  moveClause r 9798 (sparseMask 0xd004e014f) (by decide +kernel) fun h =>
  let h0 := neg h (eq8 r) rfl
  let h1 := neg h (eq169 r) rfl
  let h2 := pos h (eq40 r) rfl
  h2 ((r.q.mono 6 0 8 h0 h1))

theorem seed9799 (r : Model) : Yes (asgn r) (seeds 9799) :=
  moveClause r 9799 (sparseMask 0x4f01470783) (by decide +kernel) fun h =>
  let h0 := neg h (eq165 r) rfl
  let h1 := neg h (eq41 r) rfl
  let h2 := neg h (eq963 r) rfl
  r.q.triangle 6 0 8 h0 h1 h2

theorem seed9801 (r : Model) : Yes (asgn r) (seeds 9801) :=
  moveClause r 9801 (sparseMask 0x571817) (by decide +kernel) fun h =>
  let h0 := neg h (eq3220 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

theorem seed9802 (r : Model) : Yes (asgn r) (seeds 9802) :=
  moveClause r 9802 (sparseMask 0x1541817) (by decide +kernel) fun h =>
  let h0 := neg h (eq3220 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.1

theorem seed9803 (r : Model) : Yes (asgn r) (seeds 9803) :=
  moveClause r 9803 (sparseMask 0x1a41817) (by decide +kernel) fun h =>
  let h0 := neg h (eq3220 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed9804 (r : Model) : Yes (asgn r) (seeds 9804) :=
  moveClause r 9804 (sparseMask 0x1581819) (by decide +kernel) fun h =>
  let h0 := neg h (eq3221 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.1

theorem seed9805 (r : Model) : Yes (asgn r) (seeds 9805) :=
  moveClause r 9805 (sparseMask 0x1a81819) (by decide +kernel) fun h =>
  let h0 := neg h (eq3221 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed9807 (r : Model) : Yes (asgn r) (seeds 9807) :=
  moveClause r 9807 (sparseMask 0xd00580153) (by decide +kernel) fun h =>
  let h0 := neg h (eq8 r) rfl
  let h1 := neg h (eq171 r) rfl
  let h2 := pos h (eq45 r) rfl
  h2 ((r.q.mono 6 0 9 h0 h1))

theorem seed9808 (r : Model) : Yes (asgn r) (seeds 9808) :=
  moveClause r 9808 (sparseMask 0x5901470793) (by decide +kernel) fun h =>
  let h0 := neg h (eq165 r) rfl
  let h1 := neg h (eq46 r) rfl
  let h2 := neg h (eq971 r) rfl
  r.q.triangle 6 0 9 h0 h1 h2

theorem seed9810 (r : Model) : Yes (asgn r) (seeds 9810) :=
  moveClause r 9810 (sparseMask 0x158181b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3222 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.1

theorem seed9811 (r : Model) : Yes (asgn r) (seeds 9811) :=
  moveClause r 9811 (sparseMask 0x1be181b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3222 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed9813 (r : Model) : Yes (asgn r) (seeds 9813) :=
  moveClause r 9813 (sparseMask 0xd00620157) (by decide +kernel) fun h =>
  let h0 := neg h (eq8 r) rfl
  let h1 := neg h (eq173 r) rfl
  let h2 := pos h (eq50 r) rfl
  h2 ((r.q.mono 6 0 10 h0 h1))

theorem seed9814 (r : Model) : Yes (asgn r) (seeds 9814) :=
  moveClause r 9814 (sparseMask 0x100370147) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq165 r) rfl
  let h2 := neg h (eq2 r) rfl
  r.q.route 6 1 0 h0 h1 h2

theorem seed9816 (r : Model) : Yes (asgn r) (seeds 9816) :=
  moveClause r 9816 (sparseMask 0x8181d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3223 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed9817 (r : Model) : Yes (asgn r) (seeds 9817) :=
  moveClause r 9817 (sparseMask 0x14181f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3224 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed9818 (r : Model) : Yes (asgn r) (seeds 9818) :=
  moveClause r 9818 (sparseMask 0x1a1821) (by decide +kernel) fun h =>
  let h0 := neg h (eq3225 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed9819 (r : Model) : Yes (asgn r) (seeds 9819) :=
  moveClause r 9819 (sparseMask 0x1501821) (by decide +kernel) fun h =>
  let h0 := neg h (eq3225 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed9820 (r : Model) : Yes (asgn r) (seeds 9820) :=
  moveClause r 9820 (sparseMask 0x211823) (by decide +kernel) fun h =>
  let h0 := neg h (eq3226 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.1 h1

theorem seed9821 (r : Model) : Yes (asgn r) (seeds 9821) :=
  moveClause r 9821 (sparseMask 0x201823) (by decide +kernel) fun h =>
  let h0 := neg h (eq3226 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed9822 (r : Model) : Yes (asgn r) (seeds 9822) :=
  moveClause r 9822 (sparseMask 0x1541823) (by decide +kernel) fun h =>
  let h0 := neg h (eq3226 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed9823 (r : Model) : Yes (asgn r) (seeds 9823) :=
  moveClause r 9823 (sparseMask 0x271825) (by decide +kernel) fun h =>
  let h0 := neg h (eq3227 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed9824 (r : Model) : Yes (asgn r) (seeds 9824) :=
  moveClause r 9824 (sparseMask 0x261825) (by decide +kernel) fun h =>
  let h0 := neg h (eq3227 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.2.1

theorem seed9825 (r : Model) : Yes (asgn r) (seeds 9825) :=
  moveClause r 9825 (sparseMask 0x1581825) (by decide +kernel) fun h =>
  let h0 := neg h (eq3227 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed9827 (r : Model) : Yes (asgn r) (seeds 9827) :=
  moveClause r 9827 (sparseMask 0x3700750206) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq60 r) rfl
  let h2 := pos h (eq260 r) rfl
  h2 ((r.q.mono 6 1 2 h0 (swap r 2 6 h1)))

theorem seed9828 (r : Model) : Yes (asgn r) (seeds 9828) :=
  moveClause r 9828 (sparseMask 0x3702070391) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq458 r) rfl
  let h2 := neg h (eq261 r) rfl
  r.q.route 6 1 2 h0 h1 h2

theorem seed9830 (r : Model) : Yes (asgn r) (seeds 9830) :=
  moveClause r 9830 (sparseMask 0x8c1827) (by decide +kernel) fun h =>
  let h0 := neg h (eq3228 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed9831 (r : Model) : Yes (asgn r) (seeds 9831) :=
  moveClause r 9831 (sparseMask 0x151829) (by decide +kernel) fun h =>
  let h0 := neg h (eq3229 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.1 h1

theorem seed9832 (r : Model) : Yes (asgn r) (seeds 9832) :=
  moveClause r 9832 (sparseMask 0x941829) (by decide +kernel) fun h =>
  let h0 := neg h (eq3229 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed9833 (r : Model) : Yes (asgn r) (seeds 9833) :=
  moveClause r 9833 (sparseMask 0x14c1829) (by decide +kernel) fun h =>
  let h0 := neg h (eq3229 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed9834 (r : Model) : Yes (asgn r) (seeds 9834) :=
  moveClause r 9834 (sparseMask 0x1b182b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3230 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed9835 (r : Model) : Yes (asgn r) (seeds 9835) :=
  moveClause r 9835 (sparseMask 0x98182b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3230 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.1

theorem seed9836 (r : Model) : Yes (asgn r) (seeds 9836) :=
  moveClause r 9836 (sparseMask 0x150182b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3230 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed9837 (r : Model) : Yes (asgn r) (seeds 9837) :=
  moveClause r 9837 (sparseMask 0x9c182d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3231 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed9838 (r : Model) : Yes (asgn r) (seeds 9838) :=
  moveClause r 9838 (sparseMask 0x154182d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3231 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed9839 (r : Model) : Yes (asgn r) (seeds 9839) :=
  moveClause r 9839 (sparseMask 0x27182f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3232 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed9840 (r : Model) : Yes (asgn r) (seeds 9840) :=
  moveClause r 9840 (sparseMask 0xa0182f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3232 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.1

theorem seed9841 (r : Model) : Yes (asgn r) (seeds 9841) :=
  moveClause r 9841 (sparseMask 0x158182f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3232 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed9843 (r : Model) : Yes (asgn r) (seeds 9843) :=
  moveClause r 9843 (sparseMask 0x3700af0228) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq89 r) rfl
  let h2 := pos h (eq277 r) rfl
  h2 ((r.q.mono 6 1 3 h0 (swap r 3 6 h1)))

theorem seed9844 (r : Model) : Yes (asgn r) (seeds 9844) :=
  moveClause r 9844 (sparseMask 0x3702290499) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq590 r) rfl
  let h2 := neg h (eq278 r) rfl
  r.q.route 6 1 3 h0 h1 h2

theorem seed9846 (r : Model) : Yes (asgn r) (seeds 9846) :=
  moveClause r 9846 (sparseMask 0xc61831) (by decide +kernel) fun h =>
  let h0 := neg h (eq3233 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.1

theorem seed9847 (r : Model) : Yes (asgn r) (seeds 9847) :=
  moveClause r 9847 (sparseMask 0x11c1831) (by decide +kernel) fun h =>
  let h0 := neg h (eq3233 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2.2

theorem seed9848 (r : Model) : Yes (asgn r) (seeds 9848) :=
  moveClause r 9848 (sparseMask 0x151833) (by decide +kernel) fun h =>
  let h0 := neg h (eq3234 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.1 h1

theorem seed9849 (r : Model) : Yes (asgn r) (seeds 9849) :=
  moveClause r 9849 (sparseMask 0xce1833) (by decide +kernel) fun h =>
  let h0 := neg h (eq3234 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.1

theorem seed9850 (r : Model) : Yes (asgn r) (seeds 9850) :=
  moveClause r 9850 (sparseMask 0x14c1833) (by decide +kernel) fun h =>
  let h0 := neg h (eq3234 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed9851 (r : Model) : Yes (asgn r) (seeds 9851) :=
  moveClause r 9851 (sparseMask 0x1b1835) (by decide +kernel) fun h =>
  let h0 := neg h (eq3235 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed9852 (r : Model) : Yes (asgn r) (seeds 9852) :=
  moveClause r 9852 (sparseMask 0xd21835) (by decide +kernel) fun h =>
  let h0 := neg h (eq3235 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.1

theorem seed9853 (r : Model) : Yes (asgn r) (seeds 9853) :=
  moveClause r 9853 (sparseMask 0x1501835) (by decide +kernel) fun h =>
  let h0 := neg h (eq3235 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed9854 (r : Model) : Yes (asgn r) (seeds 9854) :=
  moveClause r 9854 (sparseMask 0x211837) (by decide +kernel) fun h =>
  let h0 := neg h (eq3236 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.1 h1

theorem seed9855 (r : Model) : Yes (asgn r) (seeds 9855) :=
  moveClause r 9855 (sparseMask 0xd61837) (by decide +kernel) fun h =>
  let h0 := neg h (eq3236 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.1

theorem seed9856 (r : Model) : Yes (asgn r) (seeds 9856) :=
  moveClause r 9856 (sparseMask 0x1541837) (by decide +kernel) fun h =>
  let h0 := neg h (eq3236 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed9857 (r : Model) : Yes (asgn r) (seeds 9857) :=
  moveClause r 9857 (sparseMask 0x271839) (by decide +kernel) fun h =>
  let h0 := neg h (eq3237 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed9858 (r : Model) : Yes (asgn r) (seeds 9858) :=
  moveClause r 9858 (sparseMask 0xda1839) (by decide +kernel) fun h =>
  let h0 := neg h (eq3237 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.1

theorem seed9859 (r : Model) : Yes (asgn r) (seeds 9859) :=
  moveClause r 9859 (sparseMask 0x1581839) (by decide +kernel) fun h =>
  let h0 := neg h (eq3237 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed9861 (r : Model) : Yes (asgn r) (seeds 9861) :=
  moveClause r 9861 (sparseMask 0x3700e9024a) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq118 r) rfl
  let h2 := pos h (eq294 r) rfl
  h2 ((r.q.mono 6 1 4 h0 (swap r 4 6 h1)))

theorem seed9862 (r : Model) : Yes (asgn r) (seeds 9862) :=
  moveClause r 9862 (sparseMask 0x37024b059b) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq719 r) rfl
  let h2 := neg h (eq295 r) rfl
  r.q.route 6 1 4 h0 h1 h2

theorem seed9863 (r : Model) : Yes (asgn r) (seeds 9863) :=
  moveClause r 9863 (sparseMask 0x2470283050d) (by decide +kernel) fun h =>
  let h0 := neg h (eq323 r) rfl
  let h1 := neg h (eq293 r) rfl
  let h2 := neg h (eq648 r) rfl
  r.q.triangle 6 1 4 h0 h1 h2

theorem seed9865 (r : Model) : Yes (asgn r) (seeds 9865) :=
  moveClause r 9865 (sparseMask 0x9183b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3238 r) rfl
  let h1 := neg h (eq6 r) rfl
  h0.1 h1

theorem seed9866 (r : Model) : Yes (asgn r) (seeds 9866) :=
  moveClause r 9866 (sparseMask 0x11c183b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3238 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2.2

theorem seed9867 (r : Model) : Yes (asgn r) (seeds 9867) :=
  moveClause r 9867 (sparseMask 0x15183d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3239 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.1 h1

theorem seed9868 (r : Model) : Yes (asgn r) (seeds 9868) :=
  moveClause r 9868 (sparseMask 0x108183d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3239 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.1

theorem seed9869 (r : Model) : Yes (asgn r) (seeds 9869) :=
  moveClause r 9869 (sparseMask 0x14c183d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3239 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed9870 (r : Model) : Yes (asgn r) (seeds 9870) :=
  moveClause r 9870 (sparseMask 0x1b183f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3240 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed9871 (r : Model) : Yes (asgn r) (seeds 9871) :=
  moveClause r 9871 (sparseMask 0x10c183f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3240 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.1

theorem seed9872 (r : Model) : Yes (asgn r) (seeds 9872) :=
  moveClause r 9872 (sparseMask 0x150183f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3240 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed9873 (r : Model) : Yes (asgn r) (seeds 9873) :=
  moveClause r 9873 (sparseMask 0x1101841) (by decide +kernel) fun h =>
  let h0 := neg h (eq3241 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.1

theorem seed9874 (r : Model) : Yes (asgn r) (seeds 9874) :=
  moveClause r 9874 (sparseMask 0x1541841) (by decide +kernel) fun h =>
  let h0 := neg h (eq3241 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed9875 (r : Model) : Yes (asgn r) (seeds 9875) :=
  moveClause r 9875 (sparseMask 0x271843) (by decide +kernel) fun h =>
  let h0 := neg h (eq3242 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed9876 (r : Model) : Yes (asgn r) (seeds 9876) :=
  moveClause r 9876 (sparseMask 0x1141843) (by decide +kernel) fun h =>
  let h0 := neg h (eq3242 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.1

theorem seed9877 (r : Model) : Yes (asgn r) (seeds 9877) :=
  moveClause r 9877 (sparseMask 0x1581843) (by decide +kernel) fun h =>
  let h0 := neg h (eq3242 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed9879 (r : Model) : Yes (asgn r) (seeds 9879) :=
  moveClause r 9879 (sparseMask 0xa0037011b) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq143 r) rfl
  let h2 := pos h (eq6 r) rfl
  h2 ((r.q.mono 6 1 5 h0 (swap r 5 6 h1)))

theorem seed9880 (r : Model) : Yes (asgn r) (seeds 9880) :=
  moveClause r 9880 (sparseMask 0x3702690687) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq837 r) rfl
  let h2 := neg h (eq310 r) rfl
  r.q.route 6 1 5 h0 h1 h2

theorem seed9882 (r : Model) : Yes (asgn r) (seeds 9882) :=
  moveClause r 9882 (sparseMask 0x151845) (by decide +kernel) fun h =>
  let h0 := neg h (eq3243 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.1 h1

theorem seed9883 (r : Model) : Yes (asgn r) (seeds 9883) :=
  moveClause r 9883 (sparseMask 0x1361845) (by decide +kernel) fun h =>
  let h0 := neg h (eq3243 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.1

theorem seed9884 (r : Model) : Yes (asgn r) (seeds 9884) :=
  moveClause r 9884 (sparseMask 0x14c1845) (by decide +kernel) fun h =>
  let h0 := neg h (eq3243 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed9885 (r : Model) : Yes (asgn r) (seeds 9885) :=
  moveClause r 9885 (sparseMask 0x1b1847) (by decide +kernel) fun h =>
  let h0 := neg h (eq3244 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed9886 (r : Model) : Yes (asgn r) (seeds 9886) :=
  moveClause r 9886 (sparseMask 0x13a1847) (by decide +kernel) fun h =>
  let h0 := neg h (eq3244 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.1

theorem seed9887 (r : Model) : Yes (asgn r) (seeds 9887) :=
  moveClause r 9887 (sparseMask 0x1501847) (by decide +kernel) fun h =>
  let h0 := neg h (eq3244 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed9888 (r : Model) : Yes (asgn r) (seeds 9888) :=
  moveClause r 9888 (sparseMask 0x211849) (by decide +kernel) fun h =>
  let h0 := neg h (eq3245 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.1 h1

theorem seed9889 (r : Model) : Yes (asgn r) (seeds 9889) :=
  moveClause r 9889 (sparseMask 0x13e1849) (by decide +kernel) fun h =>
  let h0 := neg h (eq3245 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.1

theorem seed9890 (r : Model) : Yes (asgn r) (seeds 9890) :=
  moveClause r 9890 (sparseMask 0x1541849) (by decide +kernel) fun h =>
  let h0 := neg h (eq3245 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2.2

theorem seed9891 (r : Model) : Yes (asgn r) (seeds 9891) :=
  moveClause r 9891 (sparseMask 0x27184b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3246 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed9892 (r : Model) : Yes (asgn r) (seeds 9892) :=
  moveClause r 9892 (sparseMask 0x142184b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3246 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.1

theorem seed9893 (r : Model) : Yes (asgn r) (seeds 9893) :=
  moveClause r 9893 (sparseMask 0x158184b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3246 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2.2

theorem seed9895 (r : Model) : Yes (asgn r) (seeds 9895) :=
  moveClause r 9895 (sparseMask 0x160037014b) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq167 r) rfl
  let h2 := pos h (eq12 r) rfl
  h2 ((r.q.mono 6 1 7 h0 h1))

theorem seed9896 (r : Model) : Yes (asgn r) (seeds 9896) :=
  moveClause r 9896 (sparseMask 0x1e902830771) (by decide +kernel) fun h =>
  let h0 := neg h (eq323 r) rfl
  let h1 := neg h (eq246 r) rfl
  let h2 := neg h (eq954 r) rfl
  r.q.triangle 6 1 7 h0 h1 h2

theorem seed9898 (r : Model) : Yes (asgn r) (seeds 9898) :=
  moveClause r 9898 (sparseMask 0x1b184d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3247 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed9899 (r : Model) : Yes (asgn r) (seeds 9899) :=
  moveClause r 9899 (sparseMask 0x150184d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3247 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.1

end ElevenFiveSAT
