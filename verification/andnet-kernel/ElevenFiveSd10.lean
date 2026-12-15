import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed1800 (r : Model) : Yes (asgn r) (seeds 1800) :=
  moveClause r 1800 (sparseMask 0x50b052b) (by decide +kernel) fun h =>
  let h0 := neg h (eq663 r) rfl
  let h1 := neg h (eq647 r) rfl
  h0.2.2.2.2.2 h1

theorem seed1801 (r : Model) : Yes (asgn r) (seeds 1801) :=
  moveClause r 1801 (sparseMask 0x50c05120518051e0524052a052c) (by decide +kernel) fun h =>
  let h0 := pos h (eq663 r) rfl
  let h1 := pos h (eq662 r) rfl
  let h2 := pos h (eq659 r) rfl
  let h3 := pos h (eq656 r) rfl
  let h4 := pos h (eq653 r) rfl
  let h5 := pos h (eq650 r) rfl
  let h6 := pos h (eq647 r) rfl
  h0 ⟨h1,h2,h3,h4,h5,h6⟩

theorem seed1802 (r : Model) : Yes (asgn r) (seeds 1802) :=
  moveClause r 1802 (sparseMask 0xe3052c) (by decide +kernel) fun h =>
  let h0 := neg h (eq115 r) rfl
  let h1 := pos h (eq663 r) rfl
  h1 ⟨(fun x : q662 r => r.q.back 4 0 10 h0 x.1 ⟨(swap r 4 10 x.2.2),x.2.1⟩),(fun x : q659 r => r.q.back 4 0 9 h0 x.1 ⟨(swap r 4 9 x.2.2),x.2.1⟩),(fun x : q656 r => r.q.back 4 0 8 h0 x.1 ⟨(swap r 4 8 x.2.2),x.2.1⟩),(fun x : q653 r => r.q.back 4 0 7 h0 x.1 ⟨(swap r 4 7 x.2.2),x.2.1⟩),(fun x : q650 r => r.q.back 4 0 6 h0 x.1 ⟨(swap r 4 6 x.2.2),x.2.1⟩),(fun x : q647 r => r.q.back 4 0 5 h0 x.1 ⟨(swap r 4 5 x.2.2),x.2.1⟩)⟩

theorem seed1803 (r : Model) : Yes (asgn r) (seeds 1803) :=
  moveClause r 1803 (sparseMask 0x24a024b) (by decide +kernel) fun h =>
  let h0 := neg h (eq295 r) rfl
  let h1 := pos h (eq294 r) rfl
  h1 (swap r 4 1 (r.q.sub 4 1 h0))

theorem seed1804 (r : Model) : Yes (asgn r) (seeds 1804) :=
  moveClause r 1804 (sparseMask 0x247024b) (by decide +kernel) fun h =>
  let h0 := neg h (eq295 r) rfl
  let h1 := neg h (eq293 r) rfl
  r.q.asymm 4 1 h0 h1

theorem seed1805 (r : Model) : Yes (asgn r) (seeds 1805) :=
  moveClause r 1805 (sparseMask 0xa052d) (by decide +kernel) fun h =>
  let h0 := neg h (eq664 r) rfl
  let h1 := pos h (eq6 r) rfl
  h1 h0.1

theorem seed1806 (r : Model) : Yes (asgn r) (seeds 1806) :=
  moveClause r 1806 (sparseMask 0x100052d) (by decide +kernel) fun h =>
  let h0 := neg h (eq664 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2

theorem seed1807 (r : Model) : Yes (asgn r) (seeds 1807) :=
  moveClause r 1807 (sparseMask 0x900ff052e) (by decide +kernel) fun h =>
  let h0 := pos h (eq664 r) rfl
  let h1 := neg h (eq6 r) rfl
  let h2 := neg h (eq129 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1808 (r : Model) : Yes (asgn r) (seeds 1808) :=
  moveClause r 1808 (sparseMask 0x10052f) (by decide +kernel) fun h =>
  let h0 := neg h (eq665 r) rfl
  let h1 := pos h (eq9 r) rfl
  h1 h0.1

theorem seed1809 (r : Model) : Yes (asgn r) (seeds 1809) :=
  moveClause r 1809 (sparseMask 0x104052f) (by decide +kernel) fun h =>
  let h0 := neg h (eq665 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2

theorem seed1810 (r : Model) : Yes (asgn r) (seeds 1810) :=
  moveClause r 1810 (sparseMask 0xf01030530) (by decide +kernel) fun h =>
  let h0 := pos h (eq665 r) rfl
  let h1 := neg h (eq9 r) rfl
  let h2 := neg h (eq131 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1811 (r : Model) : Yes (asgn r) (seeds 1811) :=
  moveClause r 1811 (sparseMask 0x160531) (by decide +kernel) fun h =>
  let h0 := neg h (eq666 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.1

theorem seed1812 (r : Model) : Yes (asgn r) (seeds 1812) :=
  moveClause r 1812 (sparseMask 0x1080531) (by decide +kernel) fun h =>
  let h0 := neg h (eq666 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2

theorem seed1813 (r : Model) : Yes (asgn r) (seeds 1813) :=
  moveClause r 1813 (sparseMask 0x1501070532) (by decide +kernel) fun h =>
  let h0 := pos h (eq666 r) rfl
  let h1 := neg h (eq12 r) rfl
  let h2 := neg h (eq133 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1814 (r : Model) : Yes (asgn r) (seeds 1814) :=
  moveClause r 1814 (sparseMask 0x1c0533) (by decide +kernel) fun h =>
  let h0 := neg h (eq667 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.1

theorem seed1815 (r : Model) : Yes (asgn r) (seeds 1815) :=
  moveClause r 1815 (sparseMask 0x10c0533) (by decide +kernel) fun h =>
  let h0 := neg h (eq667 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2

theorem seed1816 (r : Model) : Yes (asgn r) (seeds 1816) :=
  moveClause r 1816 (sparseMask 0x1b010b0534) (by decide +kernel) fun h =>
  let h0 := pos h (eq667 r) rfl
  let h1 := neg h (eq15 r) rfl
  let h2 := neg h (eq135 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1817 (r : Model) : Yes (asgn r) (seeds 1817) :=
  moveClause r 1817 (sparseMask 0x220535) (by decide +kernel) fun h =>
  let h0 := neg h (eq668 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.1

theorem seed1818 (r : Model) : Yes (asgn r) (seeds 1818) :=
  moveClause r 1818 (sparseMask 0x1100535) (by decide +kernel) fun h =>
  let h0 := neg h (eq668 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2

theorem seed1819 (r : Model) : Yes (asgn r) (seeds 1819) :=
  moveClause r 1819 (sparseMask 0x21010f0536) (by decide +kernel) fun h =>
  let h0 := pos h (eq668 r) rfl
  let h1 := neg h (eq18 r) rfl
  let h2 := neg h (eq137 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1820 (r : Model) : Yes (asgn r) (seeds 1820) :=
  moveClause r 1820 (sparseMask 0x280537) (by decide +kernel) fun h =>
  let h0 := neg h (eq669 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.1

theorem seed1821 (r : Model) : Yes (asgn r) (seeds 1821) :=
  moveClause r 1821 (sparseMask 0x1140537) (by decide +kernel) fun h =>
  let h0 := neg h (eq669 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2

theorem seed1822 (r : Model) : Yes (asgn r) (seeds 1822) :=
  moveClause r 1822 (sparseMask 0x2701130538) (by decide +kernel) fun h =>
  let h0 := pos h (eq669 r) rfl
  let h1 := neg h (eq21 r) rfl
  let h2 := neg h (eq139 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1823 (r : Model) : Yes (asgn r) (seeds 1823) :=
  moveClause r 1823 (sparseMask 0x5370539) (by decide +kernel) fun h =>
  let h0 := neg h (eq670 r) rfl
  let h1 := neg h (eq669 r) rfl
  h0.1 h1

theorem seed1824 (r : Model) : Yes (asgn r) (seeds 1824) :=
  moveClause r 1824 (sparseMask 0x5350539) (by decide +kernel) fun h =>
  let h0 := neg h (eq670 r) rfl
  let h1 := neg h (eq668 r) rfl
  h0.2.1 h1

theorem seed1825 (r : Model) : Yes (asgn r) (seeds 1825) :=
  moveClause r 1825 (sparseMask 0x5330539) (by decide +kernel) fun h =>
  let h0 := neg h (eq670 r) rfl
  let h1 := neg h (eq667 r) rfl
  h0.2.2.1 h1

theorem seed1826 (r : Model) : Yes (asgn r) (seeds 1826) :=
  moveClause r 1826 (sparseMask 0x5310539) (by decide +kernel) fun h =>
  let h0 := neg h (eq670 r) rfl
  let h1 := neg h (eq666 r) rfl
  h0.2.2.2.1 h1

theorem seed1827 (r : Model) : Yes (asgn r) (seeds 1827) :=
  moveClause r 1827 (sparseMask 0x52f0539) (by decide +kernel) fun h =>
  let h0 := neg h (eq670 r) rfl
  let h1 := neg h (eq665 r) rfl
  h0.2.2.2.2.1 h1

theorem seed1828 (r : Model) : Yes (asgn r) (seeds 1828) :=
  moveClause r 1828 (sparseMask 0x52d0539) (by decide +kernel) fun h =>
  let h0 := neg h (eq670 r) rfl
  let h1 := neg h (eq664 r) rfl
  h0.2.2.2.2.2 h1

theorem seed1829 (r : Model) : Yes (asgn r) (seeds 1829) :=
  moveClause r 1829 (sparseMask 0x52e05300532053405360538053a) (by decide +kernel) fun h =>
  let h0 := pos h (eq670 r) rfl
  let h1 := pos h (eq669 r) rfl
  let h2 := pos h (eq668 r) rfl
  let h3 := pos h (eq667 r) rfl
  let h4 := pos h (eq666 r) rfl
  let h5 := pos h (eq665 r) rfl
  let h6 := pos h (eq664 r) rfl
  h0 ⟨h1,h2,h3,h4,h5,h6⟩

theorem seed1830 (r : Model) : Yes (asgn r) (seeds 1830) :=
  moveClause r 1830 (sparseMask 0x24b053a) (by decide +kernel) fun h =>
  let h0 := neg h (eq295 r) rfl
  let h1 := pos h (eq670 r) rfl
  h1 ⟨(fun x : q669 r => r.q.forward 4 1 10 h0 x.2 (swap r 1 10 x.1)),(fun x : q668 r => r.q.forward 4 1 9 h0 x.2 (swap r 1 9 x.1)),(fun x : q667 r => r.q.forward 4 1 8 h0 x.2 (swap r 1 8 x.1)),(fun x : q666 r => r.q.forward 4 1 7 h0 x.2 (swap r 1 7 x.1)),(fun x : q665 r => r.q.forward 4 1 6 h0 x.2 (swap r 1 6 x.1)),(fun x : q664 r => r.q.forward 4 1 5 h0 x.2 (swap r 1 5 x.1))⟩

theorem seed1831 (r : Model) : Yes (asgn r) (seeds 1831) :=
  moveClause r 1831 (sparseMask 0x2e053b) (by decide +kernel) fun h =>
  let h0 := neg h (eq671 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.1

theorem seed1832 (r : Model) : Yes (asgn r) (seeds 1832) :=
  moveClause r 1832 (sparseMask 0x50a053b) (by decide +kernel) fun h =>
  let h0 := neg h (eq671 r) rfl
  let h1 := pos h (eq646 r) rfl
  h1 h0.2

theorem seed1833 (r : Model) : Yes (asgn r) (seeds 1833) :=
  moveClause r 1833 (sparseMask 0x2d0509053c) (by decide +kernel) fun h =>
  let h0 := pos h (eq671 r) rfl
  let h1 := neg h (eq24 r) rfl
  let h2 := neg h (eq646 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1834 (r : Model) : Yes (asgn r) (seeds 1834) :=
  moveClause r 1834 (sparseMask 0x38053d) (by decide +kernel) fun h =>
  let h0 := neg h (eq672 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.1

theorem seed1835 (r : Model) : Yes (asgn r) (seeds 1835) :=
  moveClause r 1835 (sparseMask 0x510053d) (by decide +kernel) fun h =>
  let h0 := neg h (eq672 r) rfl
  let h1 := pos h (eq649 r) rfl
  h1 h0.2

theorem seed1836 (r : Model) : Yes (asgn r) (seeds 1836) :=
  moveClause r 1836 (sparseMask 0x37050f053e) (by decide +kernel) fun h =>
  let h0 := pos h (eq672 r) rfl
  let h1 := neg h (eq29 r) rfl
  let h2 := neg h (eq649 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1837 (r : Model) : Yes (asgn r) (seeds 1837) :=
  moveClause r 1837 (sparseMask 0x42053f) (by decide +kernel) fun h =>
  let h0 := neg h (eq673 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.1

theorem seed1838 (r : Model) : Yes (asgn r) (seeds 1838) :=
  moveClause r 1838 (sparseMask 0x516053f) (by decide +kernel) fun h =>
  let h0 := neg h (eq673 r) rfl
  let h1 := pos h (eq652 r) rfl
  h1 h0.2

theorem seed1839 (r : Model) : Yes (asgn r) (seeds 1839) :=
  moveClause r 1839 (sparseMask 0x4105150540) (by decide +kernel) fun h =>
  let h0 := pos h (eq673 r) rfl
  let h1 := neg h (eq34 r) rfl
  let h2 := neg h (eq652 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1840 (r : Model) : Yes (asgn r) (seeds 1840) :=
  moveClause r 1840 (sparseMask 0x4c0541) (by decide +kernel) fun h =>
  let h0 := neg h (eq674 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.1

theorem seed1841 (r : Model) : Yes (asgn r) (seeds 1841) :=
  moveClause r 1841 (sparseMask 0x51c0541) (by decide +kernel) fun h =>
  let h0 := neg h (eq674 r) rfl
  let h1 := pos h (eq655 r) rfl
  h1 h0.2

theorem seed1842 (r : Model) : Yes (asgn r) (seeds 1842) :=
  moveClause r 1842 (sparseMask 0x4b051b0542) (by decide +kernel) fun h =>
  let h0 := pos h (eq674 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq655 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1843 (r : Model) : Yes (asgn r) (seeds 1843) :=
  moveClause r 1843 (sparseMask 0x560543) (by decide +kernel) fun h =>
  let h0 := neg h (eq675 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.1

theorem seed1844 (r : Model) : Yes (asgn r) (seeds 1844) :=
  moveClause r 1844 (sparseMask 0x5220543) (by decide +kernel) fun h =>
  let h0 := neg h (eq675 r) rfl
  let h1 := pos h (eq658 r) rfl
  h1 h0.2

theorem seed1845 (r : Model) : Yes (asgn r) (seeds 1845) :=
  moveClause r 1845 (sparseMask 0x5505210544) (by decide +kernel) fun h =>
  let h0 := pos h (eq675 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq658 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1846 (r : Model) : Yes (asgn r) (seeds 1846) :=
  moveClause r 1846 (sparseMask 0x600545) (by decide +kernel) fun h =>
  let h0 := neg h (eq676 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.1

theorem seed1847 (r : Model) : Yes (asgn r) (seeds 1847) :=
  moveClause r 1847 (sparseMask 0x5280545) (by decide +kernel) fun h =>
  let h0 := neg h (eq676 r) rfl
  let h1 := pos h (eq661 r) rfl
  h1 h0.2

theorem seed1848 (r : Model) : Yes (asgn r) (seeds 1848) :=
  moveClause r 1848 (sparseMask 0x5f05270546) (by decide +kernel) fun h =>
  let h0 := pos h (eq676 r) rfl
  let h1 := neg h (eq49 r) rfl
  let h2 := neg h (eq661 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1849 (r : Model) : Yes (asgn r) (seeds 1849) :=
  moveClause r 1849 (sparseMask 0x5450547) (by decide +kernel) fun h =>
  let h0 := neg h (eq677 r) rfl
  let h1 := neg h (eq676 r) rfl
  h0.1 h1

theorem seed1850 (r : Model) : Yes (asgn r) (seeds 1850) :=
  moveClause r 1850 (sparseMask 0x5430547) (by decide +kernel) fun h =>
  let h0 := neg h (eq677 r) rfl
  let h1 := neg h (eq675 r) rfl
  h0.2.1 h1

theorem seed1851 (r : Model) : Yes (asgn r) (seeds 1851) :=
  moveClause r 1851 (sparseMask 0x5410547) (by decide +kernel) fun h =>
  let h0 := neg h (eq677 r) rfl
  let h1 := neg h (eq674 r) rfl
  h0.2.2.1 h1

theorem seed1852 (r : Model) : Yes (asgn r) (seeds 1852) :=
  moveClause r 1852 (sparseMask 0x53f0547) (by decide +kernel) fun h =>
  let h0 := neg h (eq677 r) rfl
  let h1 := neg h (eq673 r) rfl
  h0.2.2.2.1 h1

theorem seed1853 (r : Model) : Yes (asgn r) (seeds 1853) :=
  moveClause r 1853 (sparseMask 0x53d0547) (by decide +kernel) fun h =>
  let h0 := neg h (eq677 r) rfl
  let h1 := neg h (eq672 r) rfl
  h0.2.2.2.2.1 h1

theorem seed1854 (r : Model) : Yes (asgn r) (seeds 1854) :=
  moveClause r 1854 (sparseMask 0x53b0547) (by decide +kernel) fun h =>
  let h0 := neg h (eq677 r) rfl
  let h1 := neg h (eq671 r) rfl
  h0.2.2.2.2.2 h1

theorem seed1855 (r : Model) : Yes (asgn r) (seeds 1855) :=
  moveClause r 1855 (sparseMask 0x53c053e05400542054405460548) (by decide +kernel) fun h =>
  let h0 := pos h (eq677 r) rfl
  let h1 := pos h (eq676 r) rfl
  let h2 := pos h (eq675 r) rfl
  let h3 := pos h (eq674 r) rfl
  let h4 := pos h (eq673 r) rfl
  let h5 := pos h (eq672 r) rfl
  let h6 := pos h (eq671 r) rfl
  h0 ⟨h1,h2,h3,h4,h5,h6⟩

theorem seed1856 (r : Model) : Yes (asgn r) (seeds 1856) :=
  moveClause r 1856 (sparseMask 0x24b0548) (by decide +kernel) fun h =>
  let h0 := neg h (eq295 r) rfl
  let h1 := pos h (eq677 r) rfl
  h1 ⟨(fun x : q676 r => r.q.back 4 1 10 h0 x.1 ⟨(swap r 4 10 x.2.2),x.2.1⟩),(fun x : q675 r => r.q.back 4 1 9 h0 x.1 ⟨(swap r 4 9 x.2.2),x.2.1⟩),(fun x : q674 r => r.q.back 4 1 8 h0 x.1 ⟨(swap r 4 8 x.2.2),x.2.1⟩),(fun x : q673 r => r.q.back 4 1 7 h0 x.1 ⟨(swap r 4 7 x.2.2),x.2.1⟩),(fun x : q672 r => r.q.back 4 1 6 h0 x.1 ⟨(swap r 4 6 x.2.2),x.2.1⟩),(fun x : q671 r => r.q.back 4 1 5 h0 x.1 ⟨(swap r 4 5 x.2.2),x.2.1⟩)⟩

theorem seed1857 (r : Model) : Yes (asgn r) (seeds 1857) :=
  moveClause r 1857 (sparseMask 0x3580359) (by decide +kernel) fun h =>
  let h0 := neg h (eq430 r) rfl
  let h1 := pos h (eq429 r) rfl
  h1 (swap r 4 2 (r.q.sub 4 2 h0))

theorem seed1858 (r : Model) : Yes (asgn r) (seeds 1858) :=
  moveClause r 1858 (sparseMask 0x3550359) (by decide +kernel) fun h =>
  let h0 := neg h (eq430 r) rfl
  let h1 := neg h (eq428 r) rfl
  r.q.asymm 4 2 h0 h1

theorem seed1859 (r : Model) : Yes (asgn r) (seeds 1859) :=
  moveClause r 1859 (sparseMask 0x720549) (by decide +kernel) fun h =>
  let h0 := neg h (eq678 r) rfl
  let h1 := pos h (eq58 r) rfl
  h1 h0.1

theorem seed1860 (r : Model) : Yes (asgn r) (seeds 1860) :=
  moveClause r 1860 (sparseMask 0x1000549) (by decide +kernel) fun h =>
  let h0 := neg h (eq678 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2

theorem seed1861 (r : Model) : Yes (asgn r) (seeds 1861) :=
  moveClause r 1861 (sparseMask 0x7100ff054a) (by decide +kernel) fun h =>
  let h0 := pos h (eq678 r) rfl
  let h1 := neg h (eq58 r) rfl
  let h2 := neg h (eq129 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1862 (r : Model) : Yes (asgn r) (seeds 1862) :=
  moveClause r 1862 (sparseMask 0x76054b) (by decide +kernel) fun h =>
  let h0 := neg h (eq679 r) rfl
  let h1 := pos h (eq60 r) rfl
  h1 h0.1

theorem seed1863 (r : Model) : Yes (asgn r) (seeds 1863) :=
  moveClause r 1863 (sparseMask 0x104054b) (by decide +kernel) fun h =>
  let h0 := neg h (eq679 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2

theorem seed1864 (r : Model) : Yes (asgn r) (seeds 1864) :=
  moveClause r 1864 (sparseMask 0x750103054c) (by decide +kernel) fun h =>
  let h0 := pos h (eq679 r) rfl
  let h1 := neg h (eq60 r) rfl
  let h2 := neg h (eq131 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1865 (r : Model) : Yes (asgn r) (seeds 1865) :=
  moveClause r 1865 (sparseMask 0x7a054d) (by decide +kernel) fun h =>
  let h0 := neg h (eq680 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.1

theorem seed1866 (r : Model) : Yes (asgn r) (seeds 1866) :=
  moveClause r 1866 (sparseMask 0x108054d) (by decide +kernel) fun h =>
  let h0 := neg h (eq680 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2

theorem seed1867 (r : Model) : Yes (asgn r) (seeds 1867) :=
  moveClause r 1867 (sparseMask 0x790107054e) (by decide +kernel) fun h =>
  let h0 := pos h (eq680 r) rfl
  let h1 := neg h (eq62 r) rfl
  let h2 := neg h (eq133 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1868 (r : Model) : Yes (asgn r) (seeds 1868) :=
  moveClause r 1868 (sparseMask 0x7e054f) (by decide +kernel) fun h =>
  let h0 := neg h (eq681 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.1

theorem seed1869 (r : Model) : Yes (asgn r) (seeds 1869) :=
  moveClause r 1869 (sparseMask 0x10c054f) (by decide +kernel) fun h =>
  let h0 := neg h (eq681 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2

theorem seed1870 (r : Model) : Yes (asgn r) (seeds 1870) :=
  moveClause r 1870 (sparseMask 0x7d010b0550) (by decide +kernel) fun h =>
  let h0 := pos h (eq681 r) rfl
  let h1 := neg h (eq64 r) rfl
  let h2 := neg h (eq135 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1871 (r : Model) : Yes (asgn r) (seeds 1871) :=
  moveClause r 1871 (sparseMask 0x820551) (by decide +kernel) fun h =>
  let h0 := neg h (eq682 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.1

theorem seed1872 (r : Model) : Yes (asgn r) (seeds 1872) :=
  moveClause r 1872 (sparseMask 0x1100551) (by decide +kernel) fun h =>
  let h0 := neg h (eq682 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2

theorem seed1873 (r : Model) : Yes (asgn r) (seeds 1873) :=
  moveClause r 1873 (sparseMask 0x81010f0552) (by decide +kernel) fun h =>
  let h0 := pos h (eq682 r) rfl
  let h1 := neg h (eq66 r) rfl
  let h2 := neg h (eq137 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1874 (r : Model) : Yes (asgn r) (seeds 1874) :=
  moveClause r 1874 (sparseMask 0x860553) (by decide +kernel) fun h =>
  let h0 := neg h (eq683 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.1

theorem seed1875 (r : Model) : Yes (asgn r) (seeds 1875) :=
  moveClause r 1875 (sparseMask 0x1140553) (by decide +kernel) fun h =>
  let h0 := neg h (eq683 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2

theorem seed1876 (r : Model) : Yes (asgn r) (seeds 1876) :=
  moveClause r 1876 (sparseMask 0x8501130554) (by decide +kernel) fun h =>
  let h0 := pos h (eq683 r) rfl
  let h1 := neg h (eq68 r) rfl
  let h2 := neg h (eq139 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1877 (r : Model) : Yes (asgn r) (seeds 1877) :=
  moveClause r 1877 (sparseMask 0x5530555) (by decide +kernel) fun h =>
  let h0 := neg h (eq684 r) rfl
  let h1 := neg h (eq683 r) rfl
  h0.1 h1

theorem seed1878 (r : Model) : Yes (asgn r) (seeds 1878) :=
  moveClause r 1878 (sparseMask 0x5510555) (by decide +kernel) fun h =>
  let h0 := neg h (eq684 r) rfl
  let h1 := neg h (eq682 r) rfl
  h0.2.1 h1

theorem seed1879 (r : Model) : Yes (asgn r) (seeds 1879) :=
  moveClause r 1879 (sparseMask 0x54f0555) (by decide +kernel) fun h =>
  let h0 := neg h (eq684 r) rfl
  let h1 := neg h (eq681 r) rfl
  h0.2.2.1 h1

theorem seed1880 (r : Model) : Yes (asgn r) (seeds 1880) :=
  moveClause r 1880 (sparseMask 0x54d0555) (by decide +kernel) fun h =>
  let h0 := neg h (eq684 r) rfl
  let h1 := neg h (eq680 r) rfl
  h0.2.2.2.1 h1

theorem seed1881 (r : Model) : Yes (asgn r) (seeds 1881) :=
  moveClause r 1881 (sparseMask 0x54b0555) (by decide +kernel) fun h =>
  let h0 := neg h (eq684 r) rfl
  let h1 := neg h (eq679 r) rfl
  h0.2.2.2.2.1 h1

theorem seed1882 (r : Model) : Yes (asgn r) (seeds 1882) :=
  moveClause r 1882 (sparseMask 0x5490555) (by decide +kernel) fun h =>
  let h0 := neg h (eq684 r) rfl
  let h1 := neg h (eq678 r) rfl
  h0.2.2.2.2.2 h1

theorem seed1883 (r : Model) : Yes (asgn r) (seeds 1883) :=
  moveClause r 1883 (sparseMask 0x54a054c054e0550055205540556) (by decide +kernel) fun h =>
  let h0 := pos h (eq684 r) rfl
  let h1 := pos h (eq683 r) rfl
  let h2 := pos h (eq682 r) rfl
  let h3 := pos h (eq681 r) rfl
  let h4 := pos h (eq680 r) rfl
  let h5 := pos h (eq679 r) rfl
  let h6 := pos h (eq678 r) rfl
  h0 ⟨h1,h2,h3,h4,h5,h6⟩

theorem seed1884 (r : Model) : Yes (asgn r) (seeds 1884) :=
  moveClause r 1884 (sparseMask 0x3590556) (by decide +kernel) fun h =>
  let h0 := neg h (eq430 r) rfl
  let h1 := pos h (eq684 r) rfl
  h1 ⟨(fun x : q683 r => r.q.forward 4 2 10 h0 x.2 (swap r 2 10 x.1)),(fun x : q682 r => r.q.forward 4 2 9 h0 x.2 (swap r 2 9 x.1)),(fun x : q681 r => r.q.forward 4 2 8 h0 x.2 (swap r 2 8 x.1)),(fun x : q680 r => r.q.forward 4 2 7 h0 x.2 (swap r 2 7 x.1)),(fun x : q679 r => r.q.forward 4 2 6 h0 x.2 (swap r 2 6 x.1)),(fun x : q678 r => r.q.forward 4 2 5 h0 x.2 (swap r 2 5 x.1))⟩

theorem seed1885 (r : Model) : Yes (asgn r) (seeds 1885) :=
  moveClause r 1885 (sparseMask 0x8c0557) (by decide +kernel) fun h =>
  let h0 := neg h (eq685 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.1

theorem seed1886 (r : Model) : Yes (asgn r) (seeds 1886) :=
  moveClause r 1886 (sparseMask 0x50a0557) (by decide +kernel) fun h =>
  let h0 := neg h (eq685 r) rfl
  let h1 := pos h (eq646 r) rfl
  h1 h0.2

theorem seed1887 (r : Model) : Yes (asgn r) (seeds 1887) :=
  moveClause r 1887 (sparseMask 0x8b05090558) (by decide +kernel) fun h =>
  let h0 := pos h (eq685 r) rfl
  let h1 := neg h (eq71 r) rfl
  let h2 := neg h (eq646 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1888 (r : Model) : Yes (asgn r) (seeds 1888) :=
  moveClause r 1888 (sparseMask 0x900559) (by decide +kernel) fun h =>
  let h0 := neg h (eq686 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.1

theorem seed1889 (r : Model) : Yes (asgn r) (seeds 1889) :=
  moveClause r 1889 (sparseMask 0x5100559) (by decide +kernel) fun h =>
  let h0 := neg h (eq686 r) rfl
  let h1 := pos h (eq649 r) rfl
  h1 h0.2

theorem seed1890 (r : Model) : Yes (asgn r) (seeds 1890) :=
  moveClause r 1890 (sparseMask 0x8f050f055a) (by decide +kernel) fun h =>
  let h0 := pos h (eq686 r) rfl
  let h1 := neg h (eq73 r) rfl
  let h2 := neg h (eq649 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1891 (r : Model) : Yes (asgn r) (seeds 1891) :=
  moveClause r 1891 (sparseMask 0x94055b) (by decide +kernel) fun h =>
  let h0 := neg h (eq687 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.1

theorem seed1892 (r : Model) : Yes (asgn r) (seeds 1892) :=
  moveClause r 1892 (sparseMask 0x516055b) (by decide +kernel) fun h =>
  let h0 := neg h (eq687 r) rfl
  let h1 := pos h (eq652 r) rfl
  h1 h0.2

theorem seed1893 (r : Model) : Yes (asgn r) (seeds 1893) :=
  moveClause r 1893 (sparseMask 0x930515055c) (by decide +kernel) fun h =>
  let h0 := pos h (eq687 r) rfl
  let h1 := neg h (eq75 r) rfl
  let h2 := neg h (eq652 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1894 (r : Model) : Yes (asgn r) (seeds 1894) :=
  moveClause r 1894 (sparseMask 0x98055d) (by decide +kernel) fun h =>
  let h0 := neg h (eq688 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.1

theorem seed1895 (r : Model) : Yes (asgn r) (seeds 1895) :=
  moveClause r 1895 (sparseMask 0x51c055d) (by decide +kernel) fun h =>
  let h0 := neg h (eq688 r) rfl
  let h1 := pos h (eq655 r) rfl
  h1 h0.2

theorem seed1896 (r : Model) : Yes (asgn r) (seeds 1896) :=
  moveClause r 1896 (sparseMask 0x97051b055e) (by decide +kernel) fun h =>
  let h0 := pos h (eq688 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq655 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1897 (r : Model) : Yes (asgn r) (seeds 1897) :=
  moveClause r 1897 (sparseMask 0x9c055f) (by decide +kernel) fun h =>
  let h0 := neg h (eq689 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.1

theorem seed1898 (r : Model) : Yes (asgn r) (seeds 1898) :=
  moveClause r 1898 (sparseMask 0x522055f) (by decide +kernel) fun h =>
  let h0 := neg h (eq689 r) rfl
  let h1 := pos h (eq658 r) rfl
  h1 h0.2

theorem seed1899 (r : Model) : Yes (asgn r) (seeds 1899) :=
  moveClause r 1899 (sparseMask 0x9b05210560) (by decide +kernel) fun h =>
  let h0 := pos h (eq689 r) rfl
  let h1 := neg h (eq79 r) rfl
  let h2 := neg h (eq658 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1900 (r : Model) : Yes (asgn r) (seeds 1900) :=
  moveClause r 1900 (sparseMask 0xa00561) (by decide +kernel) fun h =>
  let h0 := neg h (eq690 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.1

theorem seed1901 (r : Model) : Yes (asgn r) (seeds 1901) :=
  moveClause r 1901 (sparseMask 0x5280561) (by decide +kernel) fun h =>
  let h0 := neg h (eq690 r) rfl
  let h1 := pos h (eq661 r) rfl
  h1 h0.2

theorem seed1902 (r : Model) : Yes (asgn r) (seeds 1902) :=
  moveClause r 1902 (sparseMask 0x9f05270562) (by decide +kernel) fun h =>
  let h0 := pos h (eq690 r) rfl
  let h1 := neg h (eq81 r) rfl
  let h2 := neg h (eq661 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1903 (r : Model) : Yes (asgn r) (seeds 1903) :=
  moveClause r 1903 (sparseMask 0x5610563) (by decide +kernel) fun h =>
  let h0 := neg h (eq691 r) rfl
  let h1 := neg h (eq690 r) rfl
  h0.1 h1

theorem seed1904 (r : Model) : Yes (asgn r) (seeds 1904) :=
  moveClause r 1904 (sparseMask 0x55f0563) (by decide +kernel) fun h =>
  let h0 := neg h (eq691 r) rfl
  let h1 := neg h (eq689 r) rfl
  h0.2.1 h1

theorem seed1905 (r : Model) : Yes (asgn r) (seeds 1905) :=
  moveClause r 1905 (sparseMask 0x55d0563) (by decide +kernel) fun h =>
  let h0 := neg h (eq691 r) rfl
  let h1 := neg h (eq688 r) rfl
  h0.2.2.1 h1

theorem seed1906 (r : Model) : Yes (asgn r) (seeds 1906) :=
  moveClause r 1906 (sparseMask 0x55b0563) (by decide +kernel) fun h =>
  let h0 := neg h (eq691 r) rfl
  let h1 := neg h (eq687 r) rfl
  h0.2.2.2.1 h1

theorem seed1907 (r : Model) : Yes (asgn r) (seeds 1907) :=
  moveClause r 1907 (sparseMask 0x5590563) (by decide +kernel) fun h =>
  let h0 := neg h (eq691 r) rfl
  let h1 := neg h (eq686 r) rfl
  h0.2.2.2.2.1 h1

theorem seed1908 (r : Model) : Yes (asgn r) (seeds 1908) :=
  moveClause r 1908 (sparseMask 0x5570563) (by decide +kernel) fun h =>
  let h0 := neg h (eq691 r) rfl
  let h1 := neg h (eq685 r) rfl
  h0.2.2.2.2.2 h1

theorem seed1909 (r : Model) : Yes (asgn r) (seeds 1909) :=
  moveClause r 1909 (sparseMask 0x558055a055c055e056005620564) (by decide +kernel) fun h =>
  let h0 := pos h (eq691 r) rfl
  let h1 := pos h (eq690 r) rfl
  let h2 := pos h (eq689 r) rfl
  let h3 := pos h (eq688 r) rfl
  let h4 := pos h (eq687 r) rfl
  let h5 := pos h (eq686 r) rfl
  let h6 := pos h (eq685 r) rfl
  h0 ⟨h1,h2,h3,h4,h5,h6⟩

theorem seed1910 (r : Model) : Yes (asgn r) (seeds 1910) :=
  moveClause r 1910 (sparseMask 0x3590564) (by decide +kernel) fun h =>
  let h0 := neg h (eq430 r) rfl
  let h1 := pos h (eq691 r) rfl
  h1 ⟨(fun x : q690 r => r.q.back 4 2 10 h0 x.1 ⟨(swap r 4 10 x.2.2),x.2.1⟩),(fun x : q689 r => r.q.back 4 2 9 h0 x.1 ⟨(swap r 4 9 x.2.2),x.2.1⟩),(fun x : q688 r => r.q.back 4 2 8 h0 x.1 ⟨(swap r 4 8 x.2.2),x.2.1⟩),(fun x : q687 r => r.q.back 4 2 7 h0 x.1 ⟨(swap r 4 7 x.2.2),x.2.1⟩),(fun x : q686 r => r.q.back 4 2 6 h0 x.1 ⟨(swap r 4 6 x.2.2),x.2.1⟩),(fun x : q685 r => r.q.back 4 2 5 h0 x.1 ⟨(swap r 4 5 x.2.2),x.2.1⟩)⟩

theorem seed1911 (r : Model) : Yes (asgn r) (seeds 1911) :=
  moveClause r 1911 (sparseMask 0x4600461) (by decide +kernel) fun h =>
  let h0 := neg h (eq562 r) rfl
  let h1 := pos h (eq561 r) rfl
  h1 (swap r 4 3 (r.q.sub 4 3 h0))

theorem seed1912 (r : Model) : Yes (asgn r) (seeds 1912) :=
  moveClause r 1912 (sparseMask 0x45d0461) (by decide +kernel) fun h =>
  let h0 := neg h (eq562 r) rfl
  let h1 := neg h (eq560 r) rfl
  r.q.asymm 4 3 h0 h1

theorem seed1913 (r : Model) : Yes (asgn r) (seeds 1913) :=
  moveClause r 1913 (sparseMask 0xac0565) (by decide +kernel) fun h =>
  let h0 := neg h (eq692 r) rfl
  let h1 := pos h (eq87 r) rfl
  h1 h0.1

theorem seed1914 (r : Model) : Yes (asgn r) (seeds 1914) :=
  moveClause r 1914 (sparseMask 0x1000565) (by decide +kernel) fun h =>
  let h0 := neg h (eq692 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2

theorem seed1915 (r : Model) : Yes (asgn r) (seeds 1915) :=
  moveClause r 1915 (sparseMask 0xab00ff0566) (by decide +kernel) fun h =>
  let h0 := pos h (eq692 r) rfl
  let h1 := neg h (eq87 r) rfl
  let h2 := neg h (eq129 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1916 (r : Model) : Yes (asgn r) (seeds 1916) :=
  moveClause r 1916 (sparseMask 0xb00567) (by decide +kernel) fun h =>
  let h0 := neg h (eq693 r) rfl
  let h1 := pos h (eq89 r) rfl
  h1 h0.1

theorem seed1917 (r : Model) : Yes (asgn r) (seeds 1917) :=
  moveClause r 1917 (sparseMask 0x1040567) (by decide +kernel) fun h =>
  let h0 := neg h (eq693 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2

theorem seed1918 (r : Model) : Yes (asgn r) (seeds 1918) :=
  moveClause r 1918 (sparseMask 0xaf01030568) (by decide +kernel) fun h =>
  let h0 := pos h (eq693 r) rfl
  let h1 := neg h (eq89 r) rfl
  let h2 := neg h (eq131 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1919 (r : Model) : Yes (asgn r) (seeds 1919) :=
  moveClause r 1919 (sparseMask 0xb40569) (by decide +kernel) fun h =>
  let h0 := neg h (eq694 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.1

theorem seed1920 (r : Model) : Yes (asgn r) (seeds 1920) :=
  moveClause r 1920 (sparseMask 0x1080569) (by decide +kernel) fun h =>
  let h0 := neg h (eq694 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2

theorem seed1921 (r : Model) : Yes (asgn r) (seeds 1921) :=
  moveClause r 1921 (sparseMask 0xb30107056a) (by decide +kernel) fun h =>
  let h0 := pos h (eq694 r) rfl
  let h1 := neg h (eq91 r) rfl
  let h2 := neg h (eq133 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1922 (r : Model) : Yes (asgn r) (seeds 1922) :=
  moveClause r 1922 (sparseMask 0xb8056b) (by decide +kernel) fun h =>
  let h0 := neg h (eq695 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.1

theorem seed1923 (r : Model) : Yes (asgn r) (seeds 1923) :=
  moveClause r 1923 (sparseMask 0x10c056b) (by decide +kernel) fun h =>
  let h0 := neg h (eq695 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2

theorem seed1924 (r : Model) : Yes (asgn r) (seeds 1924) :=
  moveClause r 1924 (sparseMask 0xb7010b056c) (by decide +kernel) fun h =>
  let h0 := pos h (eq695 r) rfl
  let h1 := neg h (eq93 r) rfl
  let h2 := neg h (eq135 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1925 (r : Model) : Yes (asgn r) (seeds 1925) :=
  moveClause r 1925 (sparseMask 0xbc056d) (by decide +kernel) fun h =>
  let h0 := neg h (eq696 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.1

theorem seed1926 (r : Model) : Yes (asgn r) (seeds 1926) :=
  moveClause r 1926 (sparseMask 0x110056d) (by decide +kernel) fun h =>
  let h0 := neg h (eq696 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2

theorem seed1927 (r : Model) : Yes (asgn r) (seeds 1927) :=
  moveClause r 1927 (sparseMask 0xbb010f056e) (by decide +kernel) fun h =>
  let h0 := pos h (eq696 r) rfl
  let h1 := neg h (eq95 r) rfl
  let h2 := neg h (eq137 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1928 (r : Model) : Yes (asgn r) (seeds 1928) :=
  moveClause r 1928 (sparseMask 0xc0056f) (by decide +kernel) fun h =>
  let h0 := neg h (eq697 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.1

theorem seed1929 (r : Model) : Yes (asgn r) (seeds 1929) :=
  moveClause r 1929 (sparseMask 0x114056f) (by decide +kernel) fun h =>
  let h0 := neg h (eq697 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2

theorem seed1930 (r : Model) : Yes (asgn r) (seeds 1930) :=
  moveClause r 1930 (sparseMask 0xbf01130570) (by decide +kernel) fun h =>
  let h0 := pos h (eq697 r) rfl
  let h1 := neg h (eq97 r) rfl
  let h2 := neg h (eq139 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1931 (r : Model) : Yes (asgn r) (seeds 1931) :=
  moveClause r 1931 (sparseMask 0x56f0571) (by decide +kernel) fun h =>
  let h0 := neg h (eq698 r) rfl
  let h1 := neg h (eq697 r) rfl
  h0.1 h1

theorem seed1932 (r : Model) : Yes (asgn r) (seeds 1932) :=
  moveClause r 1932 (sparseMask 0x56d0571) (by decide +kernel) fun h =>
  let h0 := neg h (eq698 r) rfl
  let h1 := neg h (eq696 r) rfl
  h0.2.1 h1

theorem seed1933 (r : Model) : Yes (asgn r) (seeds 1933) :=
  moveClause r 1933 (sparseMask 0x56b0571) (by decide +kernel) fun h =>
  let h0 := neg h (eq698 r) rfl
  let h1 := neg h (eq695 r) rfl
  h0.2.2.1 h1

theorem seed1934 (r : Model) : Yes (asgn r) (seeds 1934) :=
  moveClause r 1934 (sparseMask 0x5690571) (by decide +kernel) fun h =>
  let h0 := neg h (eq698 r) rfl
  let h1 := neg h (eq694 r) rfl
  h0.2.2.2.1 h1

theorem seed1935 (r : Model) : Yes (asgn r) (seeds 1935) :=
  moveClause r 1935 (sparseMask 0x5670571) (by decide +kernel) fun h =>
  let h0 := neg h (eq698 r) rfl
  let h1 := neg h (eq693 r) rfl
  h0.2.2.2.2.1 h1

theorem seed1936 (r : Model) : Yes (asgn r) (seeds 1936) :=
  moveClause r 1936 (sparseMask 0x5650571) (by decide +kernel) fun h =>
  let h0 := neg h (eq698 r) rfl
  let h1 := neg h (eq692 r) rfl
  h0.2.2.2.2.2 h1

theorem seed1937 (r : Model) : Yes (asgn r) (seeds 1937) :=
  moveClause r 1937 (sparseMask 0x5660568056a056c056e05700572) (by decide +kernel) fun h =>
  let h0 := pos h (eq698 r) rfl
  let h1 := pos h (eq697 r) rfl
  let h2 := pos h (eq696 r) rfl
  let h3 := pos h (eq695 r) rfl
  let h4 := pos h (eq694 r) rfl
  let h5 := pos h (eq693 r) rfl
  let h6 := pos h (eq692 r) rfl
  h0 ⟨h1,h2,h3,h4,h5,h6⟩

theorem seed1938 (r : Model) : Yes (asgn r) (seeds 1938) :=
  moveClause r 1938 (sparseMask 0x4610572) (by decide +kernel) fun h =>
  let h0 := neg h (eq562 r) rfl
  let h1 := pos h (eq698 r) rfl
  h1 ⟨(fun x : q697 r => r.q.forward 4 3 10 h0 x.2 (swap r 3 10 x.1)),(fun x : q696 r => r.q.forward 4 3 9 h0 x.2 (swap r 3 9 x.1)),(fun x : q695 r => r.q.forward 4 3 8 h0 x.2 (swap r 3 8 x.1)),(fun x : q694 r => r.q.forward 4 3 7 h0 x.2 (swap r 3 7 x.1)),(fun x : q693 r => r.q.forward 4 3 6 h0 x.2 (swap r 3 6 x.1)),(fun x : q692 r => r.q.forward 4 3 5 h0 x.2 (swap r 3 5 x.1))⟩

theorem seed1939 (r : Model) : Yes (asgn r) (seeds 1939) :=
  moveClause r 1939 (sparseMask 0xc60573) (by decide +kernel) fun h =>
  let h0 := neg h (eq699 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.1

theorem seed1940 (r : Model) : Yes (asgn r) (seeds 1940) :=
  moveClause r 1940 (sparseMask 0x50a0573) (by decide +kernel) fun h =>
  let h0 := neg h (eq699 r) rfl
  let h1 := pos h (eq646 r) rfl
  h1 h0.2

theorem seed1941 (r : Model) : Yes (asgn r) (seeds 1941) :=
  moveClause r 1941 (sparseMask 0xc505090574) (by decide +kernel) fun h =>
  let h0 := pos h (eq699 r) rfl
  let h1 := neg h (eq100 r) rfl
  let h2 := neg h (eq646 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1942 (r : Model) : Yes (asgn r) (seeds 1942) :=
  moveClause r 1942 (sparseMask 0xca0575) (by decide +kernel) fun h =>
  let h0 := neg h (eq700 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.1

theorem seed1943 (r : Model) : Yes (asgn r) (seeds 1943) :=
  moveClause r 1943 (sparseMask 0x5100575) (by decide +kernel) fun h =>
  let h0 := neg h (eq700 r) rfl
  let h1 := pos h (eq649 r) rfl
  h1 h0.2

theorem seed1944 (r : Model) : Yes (asgn r) (seeds 1944) :=
  moveClause r 1944 (sparseMask 0xc9050f0576) (by decide +kernel) fun h =>
  let h0 := pos h (eq700 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq649 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1945 (r : Model) : Yes (asgn r) (seeds 1945) :=
  moveClause r 1945 (sparseMask 0xce0577) (by decide +kernel) fun h =>
  let h0 := neg h (eq701 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.1

theorem seed1946 (r : Model) : Yes (asgn r) (seeds 1946) :=
  moveClause r 1946 (sparseMask 0x5160577) (by decide +kernel) fun h =>
  let h0 := neg h (eq701 r) rfl
  let h1 := pos h (eq652 r) rfl
  h1 h0.2

theorem seed1947 (r : Model) : Yes (asgn r) (seeds 1947) :=
  moveClause r 1947 (sparseMask 0xcd05150578) (by decide +kernel) fun h =>
  let h0 := pos h (eq701 r) rfl
  let h1 := neg h (eq104 r) rfl
  let h2 := neg h (eq652 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1948 (r : Model) : Yes (asgn r) (seeds 1948) :=
  moveClause r 1948 (sparseMask 0xd20579) (by decide +kernel) fun h =>
  let h0 := neg h (eq702 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.1

theorem seed1949 (r : Model) : Yes (asgn r) (seeds 1949) :=
  moveClause r 1949 (sparseMask 0x51c0579) (by decide +kernel) fun h =>
  let h0 := neg h (eq702 r) rfl
  let h1 := pos h (eq655 r) rfl
  h1 h0.2

theorem seed1950 (r : Model) : Yes (asgn r) (seeds 1950) :=
  moveClause r 1950 (sparseMask 0xd1051b057a) (by decide +kernel) fun h =>
  let h0 := pos h (eq702 r) rfl
  let h1 := neg h (eq106 r) rfl
  let h2 := neg h (eq655 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1951 (r : Model) : Yes (asgn r) (seeds 1951) :=
  moveClause r 1951 (sparseMask 0xd6057b) (by decide +kernel) fun h =>
  let h0 := neg h (eq703 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.1

theorem seed1952 (r : Model) : Yes (asgn r) (seeds 1952) :=
  moveClause r 1952 (sparseMask 0x522057b) (by decide +kernel) fun h =>
  let h0 := neg h (eq703 r) rfl
  let h1 := pos h (eq658 r) rfl
  h1 h0.2

theorem seed1953 (r : Model) : Yes (asgn r) (seeds 1953) :=
  moveClause r 1953 (sparseMask 0xd50521057c) (by decide +kernel) fun h =>
  let h0 := pos h (eq703 r) rfl
  let h1 := neg h (eq108 r) rfl
  let h2 := neg h (eq658 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1954 (r : Model) : Yes (asgn r) (seeds 1954) :=
  moveClause r 1954 (sparseMask 0xda057d) (by decide +kernel) fun h =>
  let h0 := neg h (eq704 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.1

theorem seed1955 (r : Model) : Yes (asgn r) (seeds 1955) :=
  moveClause r 1955 (sparseMask 0x528057d) (by decide +kernel) fun h =>
  let h0 := neg h (eq704 r) rfl
  let h1 := pos h (eq661 r) rfl
  h1 h0.2

theorem seed1956 (r : Model) : Yes (asgn r) (seeds 1956) :=
  moveClause r 1956 (sparseMask 0xd90527057e) (by decide +kernel) fun h =>
  let h0 := pos h (eq704 r) rfl
  let h1 := neg h (eq110 r) rfl
  let h2 := neg h (eq661 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1957 (r : Model) : Yes (asgn r) (seeds 1957) :=
  moveClause r 1957 (sparseMask 0x57d057f) (by decide +kernel) fun h =>
  let h0 := neg h (eq705 r) rfl
  let h1 := neg h (eq704 r) rfl
  h0.1 h1

theorem seed1958 (r : Model) : Yes (asgn r) (seeds 1958) :=
  moveClause r 1958 (sparseMask 0x57b057f) (by decide +kernel) fun h =>
  let h0 := neg h (eq705 r) rfl
  let h1 := neg h (eq703 r) rfl
  h0.2.1 h1

theorem seed1959 (r : Model) : Yes (asgn r) (seeds 1959) :=
  moveClause r 1959 (sparseMask 0x579057f) (by decide +kernel) fun h =>
  let h0 := neg h (eq705 r) rfl
  let h1 := neg h (eq702 r) rfl
  h0.2.2.1 h1

theorem seed1960 (r : Model) : Yes (asgn r) (seeds 1960) :=
  moveClause r 1960 (sparseMask 0x577057f) (by decide +kernel) fun h =>
  let h0 := neg h (eq705 r) rfl
  let h1 := neg h (eq701 r) rfl
  h0.2.2.2.1 h1

theorem seed1961 (r : Model) : Yes (asgn r) (seeds 1961) :=
  moveClause r 1961 (sparseMask 0x575057f) (by decide +kernel) fun h =>
  let h0 := neg h (eq705 r) rfl
  let h1 := neg h (eq700 r) rfl
  h0.2.2.2.2.1 h1

theorem seed1962 (r : Model) : Yes (asgn r) (seeds 1962) :=
  moveClause r 1962 (sparseMask 0x573057f) (by decide +kernel) fun h =>
  let h0 := neg h (eq705 r) rfl
  let h1 := neg h (eq699 r) rfl
  h0.2.2.2.2.2 h1

theorem seed1963 (r : Model) : Yes (asgn r) (seeds 1963) :=
  moveClause r 1963 (sparseMask 0x57405760578057a057c057e0580) (by decide +kernel) fun h =>
  let h0 := pos h (eq705 r) rfl
  let h1 := pos h (eq704 r) rfl
  let h2 := pos h (eq703 r) rfl
  let h3 := pos h (eq702 r) rfl
  let h4 := pos h (eq701 r) rfl
  let h5 := pos h (eq700 r) rfl
  let h6 := pos h (eq699 r) rfl
  h0 ⟨h1,h2,h3,h4,h5,h6⟩

theorem seed1964 (r : Model) : Yes (asgn r) (seeds 1964) :=
  moveClause r 1964 (sparseMask 0x4610580) (by decide +kernel) fun h =>
  let h0 := neg h (eq562 r) rfl
  let h1 := pos h (eq705 r) rfl
  h1 ⟨(fun x : q704 r => r.q.back 4 3 10 h0 x.1 ⟨(swap r 4 10 x.2.2),x.2.1⟩),(fun x : q703 r => r.q.back 4 3 9 h0 x.1 ⟨(swap r 4 9 x.2.2),x.2.1⟩),(fun x : q702 r => r.q.back 4 3 8 h0 x.1 ⟨(swap r 4 8 x.2.2),x.2.1⟩),(fun x : q701 r => r.q.back 4 3 7 h0 x.1 ⟨(swap r 4 7 x.2.2),x.2.1⟩),(fun x : q700 r => r.q.back 4 3 6 h0 x.1 ⟨(swap r 4 6 x.2.2),x.2.1⟩),(fun x : q699 r => r.q.back 4 3 5 h0 x.1 ⟨(swap r 4 5 x.2.2),x.2.1⟩)⟩

theorem seed1965 (r : Model) : Yes (asgn r) (seeds 1965) :=
  moveClause r 1965 (sparseMask 0xe60507) (by decide +kernel) fun h =>
  let h0 := neg h (eq645 r) rfl
  let h1 := pos h (eq116 r) rfl
  h1 ((r.q.sub 4 5 h0))

theorem seed1966 (r : Model) : Yes (asgn r) (seeds 1966) :=
  moveClause r 1966 (sparseMask 0x5070581) (by decide +kernel) fun h =>
  let h0 := neg h (eq645 r) rfl
  let h1 := neg h (eq706 r) rfl
  r.q.asymm 4 5 h0 h1

theorem seed1967 (r : Model) : Yes (asgn r) (seeds 1967) :=
  moveClause r 1967 (sparseMask 0x1040583) (by decide +kernel) fun h =>
  let h0 := neg h (eq707 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.1

theorem seed1968 (r : Model) : Yes (asgn r) (seeds 1968) :=
  moveClause r 1968 (sparseMask 0x11c0583) (by decide +kernel) fun h =>
  let h0 := neg h (eq707 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2

theorem seed1969 (r : Model) : Yes (asgn r) (seeds 1969) :=
  moveClause r 1969 (sparseMask 0x103011b0584) (by decide +kernel) fun h =>
  let h0 := pos h (eq707 r) rfl
  let h1 := neg h (eq131 r) rfl
  let h2 := neg h (eq143 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1970 (r : Model) : Yes (asgn r) (seeds 1970) :=
  moveClause r 1970 (sparseMask 0x1080585) (by decide +kernel) fun h =>
  let h0 := neg h (eq708 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.1

theorem seed1971 (r : Model) : Yes (asgn r) (seeds 1971) :=
  moveClause r 1971 (sparseMask 0x1200585) (by decide +kernel) fun h =>
  let h0 := neg h (eq708 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2

theorem seed1972 (r : Model) : Yes (asgn r) (seeds 1972) :=
  moveClause r 1972 (sparseMask 0x107011f0586) (by decide +kernel) fun h =>
  let h0 := pos h (eq708 r) rfl
  let h1 := neg h (eq133 r) rfl
  let h2 := neg h (eq145 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1973 (r : Model) : Yes (asgn r) (seeds 1973) :=
  moveClause r 1973 (sparseMask 0x10c0587) (by decide +kernel) fun h =>
  let h0 := neg h (eq709 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.1

theorem seed1974 (r : Model) : Yes (asgn r) (seeds 1974) :=
  moveClause r 1974 (sparseMask 0x1240587) (by decide +kernel) fun h =>
  let h0 := neg h (eq709 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2

theorem seed1975 (r : Model) : Yes (asgn r) (seeds 1975) :=
  moveClause r 1975 (sparseMask 0x10b01230588) (by decide +kernel) fun h =>
  let h0 := pos h (eq709 r) rfl
  let h1 := neg h (eq135 r) rfl
  let h2 := neg h (eq147 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1976 (r : Model) : Yes (asgn r) (seeds 1976) :=
  moveClause r 1976 (sparseMask 0x1100589) (by decide +kernel) fun h =>
  let h0 := neg h (eq710 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.1

theorem seed1977 (r : Model) : Yes (asgn r) (seeds 1977) :=
  moveClause r 1977 (sparseMask 0x1280589) (by decide +kernel) fun h =>
  let h0 := neg h (eq710 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2

theorem seed1978 (r : Model) : Yes (asgn r) (seeds 1978) :=
  moveClause r 1978 (sparseMask 0x10f0127058a) (by decide +kernel) fun h =>
  let h0 := pos h (eq710 r) rfl
  let h1 := neg h (eq137 r) rfl
  let h2 := neg h (eq149 r) rfl
  h0 ⟨h1,h2⟩

theorem seed1979 (r : Model) : Yes (asgn r) (seeds 1979) :=
  moveClause r 1979 (sparseMask 0x114058b) (by decide +kernel) fun h =>
  let h0 := neg h (eq711 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.1

end ElevenFiveSAT
