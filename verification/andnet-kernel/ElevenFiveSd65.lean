import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed11700 (r : Model) : Yes (asgn r) (seeds 11700) :=
  moveClause r 11700 (sparseMask 0x860097019d) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq208 r) rfl
  let h2 := pos h (eq68 r) rfl
  h2 ((r.q.mono 8 2 10 h0 h1))

theorem seed11701 (r : Model) : Yes (asgn r) (seeds 11701) :=
  moveClause r 11701 (sparseMask 0x9703e30877) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1085 r) rfl
  let h2 := neg h (eq499 r) rfl
  r.q.route 8 2 10 h0 h1 h2

theorem seed11704 (r : Model) : Yes (asgn r) (seeds 11704) :=
  moveClause r 11704 (sparseMask 0x4d00a800d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq40 r) rfl
  let h2 := pos h (eq85 r) rfl
  h2 (swap r 3 0 (r.q.mono 8 3 0 h0 (swap r 0 8 h1)))

theorem seed11705 (r : Model) : Yes (asgn r) (seeds 11705) :=
  moveClause r 11705 (sparseMask 0xa500d10191) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq202 r) rfl
  let h2 := neg h (eq84 r) rfl
  r.q.route 8 3 0 h0 h1 h2

theorem seed11707 (r : Model) : Yes (asgn r) (seeds 11707) :=
  moveClause r 11707 (sparseMask 0x81caf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3843 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed11708 (r : Model) : Yes (asgn r) (seeds 11708) :=
  moveClause r 11708 (sparseMask 0xe1cb1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3844 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed11709 (r : Model) : Yes (asgn r) (seeds 11709) :=
  moveClause r 11709 (sparseMask 0x141cb3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3845 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed11710 (r : Model) : Yes (asgn r) (seeds 11710) :=
  moveClause r 11710 (sparseMask 0xbb1cb5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3846 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed11711 (r : Model) : Yes (asgn r) (seeds 11711) :=
  moveClause r 11711 (sparseMask 0x201cb5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3846 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed11712 (r : Model) : Yes (asgn r) (seeds 11712) :=
  moveClause r 11712 (sparseMask 0x19a1cb5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3846 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11713 (r : Model) : Yes (asgn r) (seeds 11713) :=
  moveClause r 11713 (sparseMask 0xbf1cb7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3847 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed11714 (r : Model) : Yes (asgn r) (seeds 11714) :=
  moveClause r 11714 (sparseMask 0x261cb7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3847 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.2.1

theorem seed11715 (r : Model) : Yes (asgn r) (seeds 11715) :=
  moveClause r 11715 (sparseMask 0x19e1cb7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3847 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11717 (r : Model) : Yes (asgn r) (seeds 11717) :=
  moveClause r 11717 (sparseMask 0x1b00d10228) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq15 r) rfl
  let h2 := pos h (eq277 r) rfl
  h2 (swap r 3 1 (r.q.mono 8 3 1 h0 (swap r 1 8 h1)))

theorem seed11718 (r : Model) : Yes (asgn r) (seeds 11718) :=
  moveClause r 11718 (sparseMask 0xd1022502b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq346 r) rfl
  let h2 := neg h (eq276 r) rfl
  r.q.route 8 3 1 h0 h1 h2

theorem seed11720 (r : Model) : Yes (asgn r) (seeds 11720) :=
  moveClause r 11720 (sparseMask 0x2e1cb9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3848 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed11721 (r : Model) : Yes (asgn r) (seeds 11721) :=
  moveClause r 11721 (sparseMask 0x1241cb9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3848 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed11722 (r : Model) : Yes (asgn r) (seeds 11722) :=
  moveClause r 11722 (sparseMask 0xaf1cbb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3849 r) rfl
  let h1 := neg h (eq89 r) rfl
  h0.1 h1

theorem seed11723 (r : Model) : Yes (asgn r) (seeds 11723) :=
  moveClause r 11723 (sparseMask 0x381cbb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3849 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed11724 (r : Model) : Yes (asgn r) (seeds 11724) :=
  moveClause r 11724 (sparseMask 0x1501cbb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3849 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed11725 (r : Model) : Yes (asgn r) (seeds 11725) :=
  moveClause r 11725 (sparseMask 0x421cbd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3850 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed11726 (r : Model) : Yes (asgn r) (seeds 11726) :=
  moveClause r 11726 (sparseMask 0x1761cbd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3850 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11727 (r : Model) : Yes (asgn r) (seeds 11727) :=
  moveClause r 11727 (sparseMask 0xbb1cbf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3851 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed11728 (r : Model) : Yes (asgn r) (seeds 11728) :=
  moveClause r 11728 (sparseMask 0x561cbf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3851 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed11729 (r : Model) : Yes (asgn r) (seeds 11729) :=
  moveClause r 11729 (sparseMask 0x19a1cbf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3851 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11730 (r : Model) : Yes (asgn r) (seeds 11730) :=
  moveClause r 11730 (sparseMask 0xbf1cc1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3852 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed11731 (r : Model) : Yes (asgn r) (seeds 11731) :=
  moveClause r 11731 (sparseMask 0x601cc1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3852 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed11732 (r : Model) : Yes (asgn r) (seeds 11732) :=
  moveClause r 11732 (sparseMask 0x19e1cc1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3852 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11734 (r : Model) : Yes (asgn r) (seeds 11734) :=
  moveClause r 11734 (sparseMask 0x7d00d10336) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq64 r) rfl
  let h2 := pos h (eq412 r) rfl
  h2 (swap r 3 2 (r.q.mono 8 3 2 h0 (swap r 2 8 h1)))

theorem seed11735 (r : Model) : Yes (asgn r) (seeds 11735) :=
  moveClause r 11735 (sparseMask 0xd1033303bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq481 r) rfl
  let h2 := neg h (eq411 r) rfl
  r.q.route 8 3 2 h0 h1 h2

theorem seed11737 (r : Model) : Yes (asgn r) (seeds 11737) :=
  moveClause r 11737 (sparseMask 0x8c1cc3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3853 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed11738 (r : Model) : Yes (asgn r) (seeds 11738) :=
  moveClause r 11738 (sparseMask 0xaf1cc5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3854 r) rfl
  let h1 := neg h (eq89 r) rfl
  h0.1 h1

theorem seed11739 (r : Model) : Yes (asgn r) (seeds 11739) :=
  moveClause r 11739 (sparseMask 0x901cc5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3854 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed11740 (r : Model) : Yes (asgn r) (seeds 11740) :=
  moveClause r 11740 (sparseMask 0x1501cc5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3854 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed11741 (r : Model) : Yes (asgn r) (seeds 11741) :=
  moveClause r 11741 (sparseMask 0xb31cc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3855 r) rfl
  let h1 := neg h (eq91 r) rfl
  h0.1 h1

theorem seed11742 (r : Model) : Yes (asgn r) (seeds 11742) :=
  moveClause r 11742 (sparseMask 0x941cc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3855 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed11743 (r : Model) : Yes (asgn r) (seeds 11743) :=
  moveClause r 11743 (sparseMask 0x1761cc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3855 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11744 (r : Model) : Yes (asgn r) (seeds 11744) :=
  moveClause r 11744 (sparseMask 0xbb1cc9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3856 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed11745 (r : Model) : Yes (asgn r) (seeds 11745) :=
  moveClause r 11745 (sparseMask 0x9c1cc9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3856 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed11746 (r : Model) : Yes (asgn r) (seeds 11746) :=
  moveClause r 11746 (sparseMask 0x19a1cc9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3856 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11747 (r : Model) : Yes (asgn r) (seeds 11747) :=
  moveClause r 11747 (sparseMask 0xbf1ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3857 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed11748 (r : Model) : Yes (asgn r) (seeds 11748) :=
  moveClause r 11748 (sparseMask 0xa01ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3857 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.1

theorem seed11749 (r : Model) : Yes (asgn r) (seeds 11749) :=
  moveClause r 11749 (sparseMask 0x19e1ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3857 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11751 (r : Model) : Yes (asgn r) (seeds 11751) :=
  moveClause r 11751 (sparseMask 0xd100f10460) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq122 r) rfl
  let h2 := pos h (eq561 r) rfl
  h2 ((r.q.mono 8 3 4 h0 (swap r 4 8 h1)))

theorem seed11752 (r : Model) : Yes (asgn r) (seeds 11752) :=
  moveClause r 11752 (sparseMask 0xd1046105c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq742 r) rfl
  let h2 := neg h (eq562 r) rfl
  r.q.route 8 3 4 h0 h1 h2

theorem seed11754 (r : Model) : Yes (asgn r) (seeds 11754) :=
  moveClause r 11754 (sparseMask 0xab1ccd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3858 r) rfl
  let h1 := neg h (eq87 r) rfl
  h0.1 h1

theorem seed11755 (r : Model) : Yes (asgn r) (seeds 11755) :=
  moveClause r 11755 (sparseMask 0x1001ccd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3858 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2.1

theorem seed11756 (r : Model) : Yes (asgn r) (seeds 11756) :=
  moveClause r 11756 (sparseMask 0x1241ccd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3858 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed11757 (r : Model) : Yes (asgn r) (seeds 11757) :=
  moveClause r 11757 (sparseMask 0xaf1ccf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3859 r) rfl
  let h1 := neg h (eq89 r) rfl
  h0.1 h1

theorem seed11758 (r : Model) : Yes (asgn r) (seeds 11758) :=
  moveClause r 11758 (sparseMask 0x1041ccf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3859 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.1

theorem seed11759 (r : Model) : Yes (asgn r) (seeds 11759) :=
  moveClause r 11759 (sparseMask 0x1501ccf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3859 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed11760 (r : Model) : Yes (asgn r) (seeds 11760) :=
  moveClause r 11760 (sparseMask 0x1081cd1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3860 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.1

theorem seed11761 (r : Model) : Yes (asgn r) (seeds 11761) :=
  moveClause r 11761 (sparseMask 0x1761cd1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3860 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11762 (r : Model) : Yes (asgn r) (seeds 11762) :=
  moveClause r 11762 (sparseMask 0xbb1cd3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3861 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed11763 (r : Model) : Yes (asgn r) (seeds 11763) :=
  moveClause r 11763 (sparseMask 0x1101cd3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3861 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.1

theorem seed11764 (r : Model) : Yes (asgn r) (seeds 11764) :=
  moveClause r 11764 (sparseMask 0x19a1cd3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3861 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11765 (r : Model) : Yes (asgn r) (seeds 11765) :=
  moveClause r 11765 (sparseMask 0xbf1cd5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3862 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed11766 (r : Model) : Yes (asgn r) (seeds 11766) :=
  moveClause r 11766 (sparseMask 0x1141cd5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3862 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.1

theorem seed11767 (r : Model) : Yes (asgn r) (seeds 11767) :=
  moveClause r 11767 (sparseMask 0x19e1cd5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3862 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11769 (r : Model) : Yes (asgn r) (seeds 11769) :=
  moveClause r 11769 (sparseMask 0xac00d10123) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq147 r) rfl
  let h2 := pos h (eq87 r) rfl
  h2 ((r.q.mono 8 3 5 h0 (swap r 5 8 h1)))

theorem seed11770 (r : Model) : Yes (asgn r) (seeds 11770) :=
  moveClause r 11770 (sparseMask 0xd1047f06b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq858 r) rfl
  let h2 := neg h (eq577 r) rfl
  r.q.route 8 3 5 h0 h1 h2

theorem seed11772 (r : Model) : Yes (asgn r) (seeds 11772) :=
  moveClause r 11772 (sparseMask 0xaf1cd7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3863 r) rfl
  let h1 := neg h (eq89 r) rfl
  h0.1 h1

theorem seed11773 (r : Model) : Yes (asgn r) (seeds 11773) :=
  moveClause r 11773 (sparseMask 0x1321cd7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3863 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.1

theorem seed11774 (r : Model) : Yes (asgn r) (seeds 11774) :=
  moveClause r 11774 (sparseMask 0x1501cd7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3863 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed11775 (r : Model) : Yes (asgn r) (seeds 11775) :=
  moveClause r 11775 (sparseMask 0x1361cd9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3864 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.1

theorem seed11776 (r : Model) : Yes (asgn r) (seeds 11776) :=
  moveClause r 11776 (sparseMask 0x1761cd9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3864 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11777 (r : Model) : Yes (asgn r) (seeds 11777) :=
  moveClause r 11777 (sparseMask 0xbb1cdb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3865 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed11778 (r : Model) : Yes (asgn r) (seeds 11778) :=
  moveClause r 11778 (sparseMask 0x13e1cdb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3865 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.1

theorem seed11779 (r : Model) : Yes (asgn r) (seeds 11779) :=
  moveClause r 11779 (sparseMask 0x19a1cdb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3865 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11780 (r : Model) : Yes (asgn r) (seeds 11780) :=
  moveClause r 11780 (sparseMask 0xbf1cdd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3866 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed11781 (r : Model) : Yes (asgn r) (seeds 11781) :=
  moveClause r 11781 (sparseMask 0x1421cdd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3866 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.1

theorem seed11782 (r : Model) : Yes (asgn r) (seeds 11782) :=
  moveClause r 11782 (sparseMask 0x19e1cdd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3866 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11784 (r : Model) : Yes (asgn r) (seeds 11784) :=
  moveClause r 11784 (sparseMask 0xb000d1014f) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq169 r) rfl
  let h2 := pos h (eq89 r) rfl
  h2 ((r.q.mono 8 3 6 h0 (swap r 6 8 h1)))

theorem seed11785 (r : Model) : Yes (asgn r) (seeds 11785) :=
  moveClause r 11785 (sparseMask 0xd104990783) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq963 r) rfl
  let h2 := neg h (eq590 r) rfl
  r.q.route 8 3 6 h0 h1 h2

theorem seed11787 (r : Model) : Yes (asgn r) (seeds 11787) :=
  moveClause r 11787 (sparseMask 0x15e1cdf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3867 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.1

theorem seed11788 (r : Model) : Yes (asgn r) (seeds 11788) :=
  moveClause r 11788 (sparseMask 0x1761cdf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3867 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11789 (r : Model) : Yes (asgn r) (seeds 11789) :=
  moveClause r 11789 (sparseMask 0x1661ce1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3868 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.1

theorem seed11790 (r : Model) : Yes (asgn r) (seeds 11790) :=
  moveClause r 11790 (sparseMask 0x19a1ce1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3868 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11791 (r : Model) : Yes (asgn r) (seeds 11791) :=
  moveClause r 11791 (sparseMask 0xbf1ce3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3869 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed11792 (r : Model) : Yes (asgn r) (seeds 11792) :=
  moveClause r 11792 (sparseMask 0x16a1ce3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3869 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.1

theorem seed11793 (r : Model) : Yes (asgn r) (seeds 11793) :=
  moveClause r 11793 (sparseMask 0x19e1ce3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3869 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11795 (r : Model) : Yes (asgn r) (seeds 11795) :=
  moveClause r 11795 (sparseMask 0xb400d10175) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq188 r) rfl
  let h2 := pos h (eq91 r) rfl
  h2 ((r.q.mono 8 3 7 h0 (swap r 7 8 h1)))

theorem seed11796 (r : Model) : Yes (asgn r) (seeds 11796) :=
  moveClause r 11796 (sparseMask 0xd104b1083f) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1057 r) rfl
  let h2 := neg h (eq602 r) rfl
  r.q.route 8 3 7 h0 h1 h2

theorem seed11798 (r : Model) : Yes (asgn r) (seeds 11798) :=
  moveClause r 11798 (sparseMask 0xbb1ce5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3870 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed11799 (r : Model) : Yes (asgn r) (seeds 11799) :=
  moveClause r 11799 (sparseMask 0x1881ce5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3870 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.1

theorem seed11800 (r : Model) : Yes (asgn r) (seeds 11800) :=
  moveClause r 11800 (sparseMask 0x19a1ce5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3870 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11801 (r : Model) : Yes (asgn r) (seeds 11801) :=
  moveClause r 11801 (sparseMask 0xbf1ce7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3871 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed11802 (r : Model) : Yes (asgn r) (seeds 11802) :=
  moveClause r 11802 (sparseMask 0x18c1ce7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3871 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.1

theorem seed11803 (r : Model) : Yes (asgn r) (seeds 11803) :=
  moveClause r 11803 (sparseMask 0x19e1ce7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3871 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11805 (r : Model) : Yes (asgn r) (seeds 11805) :=
  moveClause r 11805 (sparseMask 0xbc00d10199) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq206 r) rfl
  let h2 := pos h (eq95 r) rfl
  h2 ((r.q.mono 8 3 9 h0 h1))

theorem seed11806 (r : Model) : Yes (asgn r) (seeds 11806) :=
  moveClause r 11806 (sparseMask 0xd104db0871) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1082 r) rfl
  let h2 := neg h (eq623 r) rfl
  r.q.route 8 3 9 h0 h1 h2

theorem seed11807 (r : Model) : Yes (asgn r) (seeds 11807) :=
  moveClause r 11807 (sparseMask 0x41704c708f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq613 r) rfl
  let h1 := neg h (eq525 r) rfl
  let h2 := neg h (eq1146 r) rfl
  r.q.triangle 8 3 9 h0 h1 h2

theorem seed11809 (r : Model) : Yes (asgn r) (seeds 11809) :=
  moveClause r 11809 (sparseMask 0xbf1ce9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3872 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed11810 (r : Model) : Yes (asgn r) (seeds 11810) :=
  moveClause r 11810 (sparseMask 0x19e1ce9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3872 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.1

theorem seed11811 (r : Model) : Yes (asgn r) (seeds 11811) :=
  moveClause r 11811 (sparseMask 0x1be1ce9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3872 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed11813 (r : Model) : Yes (asgn r) (seeds 11813) :=
  moveClause r 11813 (sparseMask 0xc000d1019d) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq208 r) rfl
  let h2 := pos h (eq97 r) rfl
  h2 ((r.q.mono 8 3 10 h0 h1))

theorem seed11814 (r : Model) : Yes (asgn r) (seeds 11814) :=
  moveClause r 11814 (sparseMask 0xd104eb0877) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1085 r) rfl
  let h2 := neg h (eq631 r) rfl
  r.q.route 8 3 10 h0 h1 h2

theorem seed11815 (r : Model) : Yes (asgn r) (seeds 11815) :=
  moveClause r 11815 (sparseMask 0x41d04c708f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq613 r) rfl
  let h1 := neg h (eq528 r) rfl
  let h2 := neg h (eq1149 r) rfl
  r.q.triangle 8 3 10 h0 h1 h2

theorem seed11818 (r : Model) : Yes (asgn r) (seeds 11818) :=
  moveClause r 11818 (sparseMask 0x4d00e2010b) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq40 r) rfl
  let h2 := pos h (eq114 r) rfl
  h2 (swap r 4 0 (r.q.mono 8 4 0 h0 (swap r 0 8 h1)))

theorem seed11819 (r : Model) : Yes (asgn r) (seeds 11819) :=
  moveClause r 11819 (sparseMask 0xdf010b0191) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq202 r) rfl
  let h2 := neg h (eq113 r) rfl
  r.q.route 8 4 0 h0 h1 h2

theorem seed11821 (r : Model) : Yes (asgn r) (seeds 11821) :=
  moveClause r 11821 (sparseMask 0x81ceb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3873 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed11822 (r : Model) : Yes (asgn r) (seeds 11822) :=
  moveClause r 11822 (sparseMask 0xe1ced) (by decide +kernel) fun h =>
  let h0 := neg h (eq3874 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed11823 (r : Model) : Yes (asgn r) (seeds 11823) :=
  moveClause r 11823 (sparseMask 0x141cef) (by decide +kernel) fun h =>
  let h0 := neg h (eq3875 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed11824 (r : Model) : Yes (asgn r) (seeds 11824) :=
  moveClause r 11824 (sparseMask 0xf51cf1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3876 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed11825 (r : Model) : Yes (asgn r) (seeds 11825) :=
  moveClause r 11825 (sparseMask 0x201cf1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3876 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed11826 (r : Model) : Yes (asgn r) (seeds 11826) :=
  moveClause r 11826 (sparseMask 0x19a1cf1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3876 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11827 (r : Model) : Yes (asgn r) (seeds 11827) :=
  moveClause r 11827 (sparseMask 0xf91cf3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3877 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed11828 (r : Model) : Yes (asgn r) (seeds 11828) :=
  moveClause r 11828 (sparseMask 0x261cf3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3877 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.2.1

theorem seed11829 (r : Model) : Yes (asgn r) (seeds 11829) :=
  moveClause r 11829 (sparseMask 0x19e1cf3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3877 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11831 (r : Model) : Yes (asgn r) (seeds 11831) :=
  moveClause r 11831 (sparseMask 0x1b010b024a) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq15 r) rfl
  let h2 := pos h (eq294 r) rfl
  h2 (swap r 4 1 (r.q.mono 8 4 1 h0 (swap r 1 8 h1)))

theorem seed11832 (r : Model) : Yes (asgn r) (seeds 11832) :=
  moveClause r 11832 (sparseMask 0x10b024702b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq346 r) rfl
  let h2 := neg h (eq293 r) rfl
  r.q.route 8 4 1 h0 h1 h2

theorem seed11834 (r : Model) : Yes (asgn r) (seeds 11834) :=
  moveClause r 11834 (sparseMask 0x2e1cf5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3878 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed11835 (r : Model) : Yes (asgn r) (seeds 11835) :=
  moveClause r 11835 (sparseMask 0x1241cf5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3878 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed11836 (r : Model) : Yes (asgn r) (seeds 11836) :=
  moveClause r 11836 (sparseMask 0x381cf7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3879 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed11837 (r : Model) : Yes (asgn r) (seeds 11837) :=
  moveClause r 11837 (sparseMask 0x1501cf7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3879 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed11838 (r : Model) : Yes (asgn r) (seeds 11838) :=
  moveClause r 11838 (sparseMask 0x421cf9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3880 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed11839 (r : Model) : Yes (asgn r) (seeds 11839) :=
  moveClause r 11839 (sparseMask 0x1761cf9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3880 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11840 (r : Model) : Yes (asgn r) (seeds 11840) :=
  moveClause r 11840 (sparseMask 0xf51cfb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3881 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed11841 (r : Model) : Yes (asgn r) (seeds 11841) :=
  moveClause r 11841 (sparseMask 0x561cfb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3881 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed11842 (r : Model) : Yes (asgn r) (seeds 11842) :=
  moveClause r 11842 (sparseMask 0x19a1cfb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3881 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11843 (r : Model) : Yes (asgn r) (seeds 11843) :=
  moveClause r 11843 (sparseMask 0xf91cfd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3882 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed11844 (r : Model) : Yes (asgn r) (seeds 11844) :=
  moveClause r 11844 (sparseMask 0x601cfd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3882 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed11845 (r : Model) : Yes (asgn r) (seeds 11845) :=
  moveClause r 11845 (sparseMask 0x19e1cfd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3882 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11847 (r : Model) : Yes (asgn r) (seeds 11847) :=
  moveClause r 11847 (sparseMask 0x7d010b0358) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq64 r) rfl
  let h2 := pos h (eq429 r) rfl
  h2 (swap r 4 2 (r.q.mono 8 4 2 h0 (swap r 2 8 h1)))

theorem seed11848 (r : Model) : Yes (asgn r) (seeds 11848) :=
  moveClause r 11848 (sparseMask 0x10b035503bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq481 r) rfl
  let h2 := neg h (eq428 r) rfl
  r.q.route 8 4 2 h0 h1 h2

theorem seed11850 (r : Model) : Yes (asgn r) (seeds 11850) :=
  moveClause r 11850 (sparseMask 0x8c1cff) (by decide +kernel) fun h =>
  let h0 := neg h (eq3883 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed11851 (r : Model) : Yes (asgn r) (seeds 11851) :=
  moveClause r 11851 (sparseMask 0x1241cff) (by decide +kernel) fun h =>
  let h0 := neg h (eq3883 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed11852 (r : Model) : Yes (asgn r) (seeds 11852) :=
  moveClause r 11852 (sparseMask 0xe91d01) (by decide +kernel) fun h =>
  let h0 := neg h (eq3884 r) rfl
  let h1 := neg h (eq118 r) rfl
  h0.1 h1

theorem seed11853 (r : Model) : Yes (asgn r) (seeds 11853) :=
  moveClause r 11853 (sparseMask 0x901d01) (by decide +kernel) fun h =>
  let h0 := neg h (eq3884 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed11854 (r : Model) : Yes (asgn r) (seeds 11854) :=
  moveClause r 11854 (sparseMask 0x1501d01) (by decide +kernel) fun h =>
  let h0 := neg h (eq3884 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed11855 (r : Model) : Yes (asgn r) (seeds 11855) :=
  moveClause r 11855 (sparseMask 0xed1d03) (by decide +kernel) fun h =>
  let h0 := neg h (eq3885 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.1 h1

theorem seed11856 (r : Model) : Yes (asgn r) (seeds 11856) :=
  moveClause r 11856 (sparseMask 0x941d03) (by decide +kernel) fun h =>
  let h0 := neg h (eq3885 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed11857 (r : Model) : Yes (asgn r) (seeds 11857) :=
  moveClause r 11857 (sparseMask 0x1761d03) (by decide +kernel) fun h =>
  let h0 := neg h (eq3885 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11858 (r : Model) : Yes (asgn r) (seeds 11858) :=
  moveClause r 11858 (sparseMask 0xf51d05) (by decide +kernel) fun h =>
  let h0 := neg h (eq3886 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed11859 (r : Model) : Yes (asgn r) (seeds 11859) :=
  moveClause r 11859 (sparseMask 0x9c1d05) (by decide +kernel) fun h =>
  let h0 := neg h (eq3886 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed11860 (r : Model) : Yes (asgn r) (seeds 11860) :=
  moveClause r 11860 (sparseMask 0x19a1d05) (by decide +kernel) fun h =>
  let h0 := neg h (eq3886 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11861 (r : Model) : Yes (asgn r) (seeds 11861) :=
  moveClause r 11861 (sparseMask 0xf91d07) (by decide +kernel) fun h =>
  let h0 := neg h (eq3887 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed11862 (r : Model) : Yes (asgn r) (seeds 11862) :=
  moveClause r 11862 (sparseMask 0xa01d07) (by decide +kernel) fun h =>
  let h0 := neg h (eq3887 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.1

theorem seed11863 (r : Model) : Yes (asgn r) (seeds 11863) :=
  moveClause r 11863 (sparseMask 0x19e1d07) (by decide +kernel) fun h =>
  let h0 := neg h (eq3887 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2.2

theorem seed11865 (r : Model) : Yes (asgn r) (seeds 11865) :=
  moveClause r 11865 (sparseMask 0xb7010b0460) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq93 r) rfl
  let h2 := pos h (eq561 r) rfl
  h2 (swap r 4 3 (r.q.mono 8 4 3 h0 (swap r 3 8 h1)))

theorem seed11866 (r : Model) : Yes (asgn r) (seeds 11866) :=
  moveClause r 11866 (sparseMask 0x10b045d04c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq613 r) rfl
  let h2 := neg h (eq560 r) rfl
  r.q.route 8 4 3 h0 h1 h2

theorem seed11868 (r : Model) : Yes (asgn r) (seeds 11868) :=
  moveClause r 11868 (sparseMask 0xc61d09) (by decide +kernel) fun h =>
  let h0 := neg h (eq3888 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.1

theorem seed11869 (r : Model) : Yes (asgn r) (seeds 11869) :=
  moveClause r 11869 (sparseMask 0x1241d09) (by decide +kernel) fun h =>
  let h0 := neg h (eq3888 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed11870 (r : Model) : Yes (asgn r) (seeds 11870) :=
  moveClause r 11870 (sparseMask 0xe91d0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3889 r) rfl
  let h1 := neg h (eq118 r) rfl
  h0.1 h1

theorem seed11871 (r : Model) : Yes (asgn r) (seeds 11871) :=
  moveClause r 11871 (sparseMask 0xca1d0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3889 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.1

theorem seed11872 (r : Model) : Yes (asgn r) (seeds 11872) :=
  moveClause r 11872 (sparseMask 0x1501d0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3889 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2.2

theorem seed11873 (r : Model) : Yes (asgn r) (seeds 11873) :=
  moveClause r 11873 (sparseMask 0xed1d0d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3890 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.1 h1

theorem seed11874 (r : Model) : Yes (asgn r) (seeds 11874) :=
  moveClause r 11874 (sparseMask 0xce1d0d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3890 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.1

theorem seed11875 (r : Model) : Yes (asgn r) (seeds 11875) :=
  moveClause r 11875 (sparseMask 0x1761d0d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3890 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11876 (r : Model) : Yes (asgn r) (seeds 11876) :=
  moveClause r 11876 (sparseMask 0xf51d0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3891 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed11877 (r : Model) : Yes (asgn r) (seeds 11877) :=
  moveClause r 11877 (sparseMask 0xd61d0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3891 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.1

theorem seed11878 (r : Model) : Yes (asgn r) (seeds 11878) :=
  moveClause r 11878 (sparseMask 0x19a1d0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3891 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2.2

theorem seed11879 (r : Model) : Yes (asgn r) (seeds 11879) :=
  moveClause r 11879 (sparseMask 0xf91d11) (by decide +kernel) fun h =>
  let h0 := neg h (eq3892 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

end ElevenFiveSAT
