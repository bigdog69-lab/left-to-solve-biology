import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed7740 (r : Model) : Yes (asgn r) (seeds 7740) :=
  moveClause r 7740 (sparseMask 0x3ff04b1060d) (by decide +kernel) fun h =>
  let h0 := neg h (eq513 r) rfl
  let h1 := neg h (eq776 r) rfl
  let h2 := neg h (eq602 r) rfl
  r.q.triangle 3 5 7 h0 h1 h2

theorem seed7742 (r : Model) : Yes (asgn r) (seeds 7742) :=
  moveClause r 7742 (sparseMask 0xb812e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2445 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.1

theorem seed7743 (r : Model) : Yes (asgn r) (seeds 7743) :=
  moveClause r 7743 (sparseMask 0x18412e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2445 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed7744 (r : Model) : Yes (asgn r) (seeds 7744) :=
  moveClause r 7744 (sparseMask 0xbc12eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2446 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.1

theorem seed7745 (r : Model) : Yes (asgn r) (seeds 7745) :=
  moveClause r 7745 (sparseMask 0x18812eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2446 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed7746 (r : Model) : Yes (asgn r) (seeds 7746) :=
  moveClause r 7746 (sparseMask 0x12b12ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq2447 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed7747 (r : Model) : Yes (asgn r) (seeds 7747) :=
  moveClause r 7747 (sparseMask 0xc012ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq2447 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.1

theorem seed7748 (r : Model) : Yes (asgn r) (seeds 7748) :=
  moveClause r 7748 (sparseMask 0x18c12ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq2447 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed7751 (r : Model) : Yes (asgn r) (seeds 7751) :=
  moveClause r 7751 (sparseMask 0x3ff04c70613) (by decide +kernel) fun h =>
  let h0 := neg h (eq513 r) rfl
  let h1 := neg h (eq779 r) rfl
  let h2 := neg h (eq613 r) rfl
  r.q.triangle 3 5 8 h0 h1 h2

theorem seed7753 (r : Model) : Yes (asgn r) (seeds 7753) :=
  moveClause r 7753 (sparseMask 0xbc12ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq2448 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.1

theorem seed7754 (r : Model) : Yes (asgn r) (seeds 7754) :=
  moveClause r 7754 (sparseMask 0x1a412ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq2448 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed7755 (r : Model) : Yes (asgn r) (seeds 7755) :=
  moveClause r 7755 (sparseMask 0x12b12f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2449 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed7756 (r : Model) : Yes (asgn r) (seeds 7756) :=
  moveClause r 7756 (sparseMask 0xc012f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2449 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.1

theorem seed7757 (r : Model) : Yes (asgn r) (seeds 7757) :=
  moveClause r 7757 (sparseMask 0x1a812f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2449 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed7761 (r : Model) : Yes (asgn r) (seeds 7761) :=
  moveClause r 7761 (sparseMask 0xc012f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2450 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.1

theorem seed7762 (r : Model) : Yes (asgn r) (seeds 7762) :=
  moveClause r 7762 (sparseMask 0x1be12f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2450 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed7768 (r : Model) : Yes (asgn r) (seeds 7768) :=
  moveClause r 7768 (sparseMask 0xa501470405) (by decide +kernel) fun h =>
  let h0 := neg h (eq516 r) rfl
  let h1 := neg h (eq165 r) rfl
  let h2 := neg h (eq84 r) rfl
  r.q.triangle 3 6 0 h0 h1 h2

theorem seed7770 (r : Model) : Yes (asgn r) (seeds 7770) :=
  moveClause r 7770 (sparseMask 0x812f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2451 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed7771 (r : Model) : Yes (asgn r) (seeds 7771) :=
  moveClause r 7771 (sparseMask 0x1412f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2452 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed7772 (r : Model) : Yes (asgn r) (seeds 7772) :=
  moveClause r 7772 (sparseMask 0x1a12f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2453 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed7773 (r : Model) : Yes (asgn r) (seeds 7773) :=
  moveClause r 7773 (sparseMask 0x15312fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2454 r) rfl
  let h1 := neg h (eq171 r) rfl
  h0.1 h1

theorem seed7774 (r : Model) : Yes (asgn r) (seeds 7774) :=
  moveClause r 7774 (sparseMask 0xbc12fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2454 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.2

theorem seed7775 (r : Model) : Yes (asgn r) (seeds 7775) :=
  moveClause r 7775 (sparseMask 0x15712fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2455 r) rfl
  let h1 := neg h (eq173 r) rfl
  h0.1 h1

theorem seed7776 (r : Model) : Yes (asgn r) (seeds 7776) :=
  moveClause r 7776 (sparseMask 0xc012fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2455 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.2

theorem seed7778 (r : Model) : Yes (asgn r) (seeds 7778) :=
  moveClause r 7778 (sparseMask 0x22502830405) (by decide +kernel) fun h =>
  let h0 := neg h (eq516 r) rfl
  let h1 := neg h (eq323 r) rfl
  let h2 := neg h (eq276 r) rfl
  r.q.triangle 3 6 1 h0 h1 h2

theorem seed7780 (r : Model) : Yes (asgn r) (seeds 7780) :=
  moveClause r 7780 (sparseMask 0x2e12ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq2456 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed7781 (r : Model) : Yes (asgn r) (seeds 7781) :=
  moveClause r 7781 (sparseMask 0x421301) (by decide +kernel) fun h =>
  let h0 := neg h (eq2457 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed7782 (r : Model) : Yes (asgn r) (seeds 7782) :=
  moveClause r 7782 (sparseMask 0xb81303) (by decide +kernel) fun h =>
  let h0 := neg h (eq2458 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.2

theorem seed7783 (r : Model) : Yes (asgn r) (seeds 7783) :=
  moveClause r 7783 (sparseMask 0x561305) (by decide +kernel) fun h =>
  let h0 := neg h (eq2459 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed7784 (r : Model) : Yes (asgn r) (seeds 7784) :=
  moveClause r 7784 (sparseMask 0x601307) (by decide +kernel) fun h =>
  let h0 := neg h (eq2460 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed7786 (r : Model) : Yes (asgn r) (seeds 7786) :=
  moveClause r 7786 (sparseMask 0x33303910405) (by decide +kernel) fun h =>
  let h0 := neg h (eq516 r) rfl
  let h1 := neg h (eq458 r) rfl
  let h2 := neg h (eq411 r) rfl
  r.q.triangle 3 6 2 h0 h1 h2

theorem seed7788 (r : Model) : Yes (asgn r) (seeds 7788) :=
  moveClause r 7788 (sparseMask 0x4050461059b) (by decide +kernel) fun h =>
  let h0 := neg h (eq516 r) rfl
  let h1 := neg h (eq719 r) rfl
  let h2 := neg h (eq562 r) rfl
  r.q.triangle 3 6 4 h0 h1 h2

theorem seed7790 (r : Model) : Yes (asgn r) (seeds 7790) :=
  moveClause r 7790 (sparseMask 0xac1309) (by decide +kernel) fun h =>
  let h0 := neg h (eq2466 r) rfl
  let h1 := pos h (eq87 r) rfl
  h1 h0.2.1

theorem seed7791 (r : Model) : Yes (asgn r) (seeds 7791) :=
  moveClause r 7791 (sparseMask 0xb4130b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2467 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2.1

theorem seed7792 (r : Model) : Yes (asgn r) (seeds 7792) :=
  moveClause r 7792 (sparseMask 0x108130b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2467 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.2

theorem seed7793 (r : Model) : Yes (asgn r) (seeds 7793) :=
  moveClause r 7793 (sparseMask 0xb8130d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2468 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.1

theorem seed7794 (r : Model) : Yes (asgn r) (seeds 7794) :=
  moveClause r 7794 (sparseMask 0x10c130d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2468 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.2

theorem seed7795 (r : Model) : Yes (asgn r) (seeds 7795) :=
  moveClause r 7795 (sparseMask 0xbc130f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2469 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.1

theorem seed7796 (r : Model) : Yes (asgn r) (seeds 7796) :=
  moveClause r 7796 (sparseMask 0x110130f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2469 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.2

theorem seed7797 (r : Model) : Yes (asgn r) (seeds 7797) :=
  moveClause r 7797 (sparseMask 0x1571311) (by decide +kernel) fun h =>
  let h0 := neg h (eq2470 r) rfl
  let h1 := neg h (eq173 r) rfl
  h0.1 h1

theorem seed7798 (r : Model) : Yes (asgn r) (seeds 7798) :=
  moveClause r 7798 (sparseMask 0xc01311) (by decide +kernel) fun h =>
  let h0 := neg h (eq2470 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.1

theorem seed7802 (r : Model) : Yes (asgn r) (seeds 7802) :=
  moveClause r 7802 (sparseMask 0x1361313) (by decide +kernel) fun h =>
  let h0 := neg h (eq2471 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.2

theorem seed7803 (r : Model) : Yes (asgn r) (seeds 7803) :=
  moveClause r 7803 (sparseMask 0xb81315) (by decide +kernel) fun h =>
  let h0 := neg h (eq2472 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.1

theorem seed7804 (r : Model) : Yes (asgn r) (seeds 7804) :=
  moveClause r 7804 (sparseMask 0xbc1317) (by decide +kernel) fun h =>
  let h0 := neg h (eq2473 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.1

theorem seed7805 (r : Model) : Yes (asgn r) (seeds 7805) :=
  moveClause r 7805 (sparseMask 0xc01319) (by decide +kernel) fun h =>
  let h0 := neg h (eq2474 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.1

theorem seed7808 (r : Model) : Yes (asgn r) (seeds 7808) :=
  moveClause r 7808 (sparseMask 0x40504b106eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq516 r) rfl
  let h1 := neg h (eq887 r) rfl
  let h2 := neg h (eq602 r) rfl
  r.q.triangle 3 6 7 h0 h1 h2

theorem seed7810 (r : Model) : Yes (asgn r) (seeds 7810) :=
  moveClause r 7810 (sparseMask 0x184131b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2475 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed7811 (r : Model) : Yes (asgn r) (seeds 7811) :=
  moveClause r 7811 (sparseMask 0x188131d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2476 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed7812 (r : Model) : Yes (asgn r) (seeds 7812) :=
  moveClause r 7812 (sparseMask 0xc0131f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2477 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.1

theorem seed7815 (r : Model) : Yes (asgn r) (seeds 7815) :=
  moveClause r 7815 (sparseMask 0x40504c706f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq516 r) rfl
  let h1 := neg h (eq890 r) rfl
  let h2 := neg h (eq613 r) rfl
  r.q.triangle 3 6 8 h0 h1 h2

theorem seed7817 (r : Model) : Yes (asgn r) (seeds 7817) :=
  moveClause r 7817 (sparseMask 0x1a41321) (by decide +kernel) fun h =>
  let h0 := neg h (eq2478 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed7818 (r : Model) : Yes (asgn r) (seeds 7818) :=
  moveClause r 7818 (sparseMask 0xc01323) (by decide +kernel) fun h =>
  let h0 := neg h (eq2479 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.1

theorem seed7819 (r : Model) : Yes (asgn r) (seeds 7819) :=
  moveClause r 7819 (sparseMask 0x1a81323) (by decide +kernel) fun h =>
  let h0 := neg h (eq2479 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed7822 (r : Model) : Yes (asgn r) (seeds 7822) :=
  moveClause r 7822 (sparseMask 0x40504db06f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq516 r) rfl
  let h1 := neg h (eq893 r) rfl
  let h2 := neg h (eq623 r) rfl
  r.q.triangle 3 6 9 h0 h1 h2

theorem seed7824 (r : Model) : Yes (asgn r) (seeds 7824) :=
  moveClause r 7824 (sparseMask 0x1571325) (by decide +kernel) fun h =>
  let h0 := neg h (eq2480 r) rfl
  let h1 := neg h (eq173 r) rfl
  h0.1 h1

theorem seed7827 (r : Model) : Yes (asgn r) (seeds 7827) :=
  moveClause r 7827 (sparseMask 0x40504eb06fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq516 r) rfl
  let h1 := neg h (eq896 r) rfl
  let h2 := neg h (eq631 r) rfl
  r.q.triangle 3 6 10 h0 h1 h2

theorem seed7831 (r : Model) : Yes (asgn r) (seeds 7831) :=
  moveClause r 7831 (sparseMask 0xa5016f040b) (by decide +kernel) fun h =>
  let h0 := neg h (eq519 r) rfl
  let h1 := neg h (eq185 r) rfl
  let h2 := neg h (eq84 r) rfl
  r.q.triangle 3 7 0 h0 h1 h2

theorem seed7833 (r : Model) : Yes (asgn r) (seeds 7833) :=
  moveClause r 7833 (sparseMask 0x81327) (by decide +kernel) fun h =>
  let h0 := neg h (eq2481 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed7834 (r : Model) : Yes (asgn r) (seeds 7834) :=
  moveClause r 7834 (sparseMask 0xe1329) (by decide +kernel) fun h =>
  let h0 := neg h (eq2482 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed7835 (r : Model) : Yes (asgn r) (seeds 7835) :=
  moveClause r 7835 (sparseMask 0x1a132b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2483 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed7836 (r : Model) : Yes (asgn r) (seeds 7836) :=
  moveClause r 7836 (sparseMask 0xbc132d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2484 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.2

theorem seed7837 (r : Model) : Yes (asgn r) (seeds 7837) :=
  moveClause r 7837 (sparseMask 0x17d132f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2485 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed7839 (r : Model) : Yes (asgn r) (seeds 7839) :=
  moveClause r 7839 (sparseMask 0x225029b040b) (by decide +kernel) fun h =>
  let h0 := neg h (eq519 r) rfl
  let h1 := neg h (eq335 r) rfl
  let h2 := neg h (eq276 r) rfl
  r.q.triangle 3 7 1 h0 h1 h2

theorem seed7841 (r : Model) : Yes (asgn r) (seeds 7841) :=
  moveClause r 7841 (sparseMask 0x2e1331) (by decide +kernel) fun h =>
  let h0 := neg h (eq2486 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed7842 (r : Model) : Yes (asgn r) (seeds 7842) :=
  moveClause r 7842 (sparseMask 0x381333) (by decide +kernel) fun h =>
  let h0 := neg h (eq2487 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed7843 (r : Model) : Yes (asgn r) (seeds 7843) :=
  moveClause r 7843 (sparseMask 0x1751335) (by decide +kernel) fun h =>
  let h0 := neg h (eq2488 r) rfl
  let h1 := neg h (eq188 r) rfl
  h0.1 h1

theorem seed7844 (r : Model) : Yes (asgn r) (seeds 7844) :=
  moveClause r 7844 (sparseMask 0x4c1335) (by decide +kernel) fun h =>
  let h0 := neg h (eq2488 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed7845 (r : Model) : Yes (asgn r) (seeds 7845) :=
  moveClause r 7845 (sparseMask 0xb81335) (by decide +kernel) fun h =>
  let h0 := neg h (eq2488 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.2

theorem seed7846 (r : Model) : Yes (asgn r) (seeds 7846) :=
  moveClause r 7846 (sparseMask 0x561337) (by decide +kernel) fun h =>
  let h0 := neg h (eq2489 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed7847 (r : Model) : Yes (asgn r) (seeds 7847) :=
  moveClause r 7847 (sparseMask 0xbc1337) (by decide +kernel) fun h =>
  let h0 := neg h (eq2489 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.2

theorem seed7848 (r : Model) : Yes (asgn r) (seeds 7848) :=
  moveClause r 7848 (sparseMask 0x17d1339) (by decide +kernel) fun h =>
  let h0 := neg h (eq2490 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed7849 (r : Model) : Yes (asgn r) (seeds 7849) :=
  moveClause r 7849 (sparseMask 0x601339) (by decide +kernel) fun h =>
  let h0 := neg h (eq2490 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed7850 (r : Model) : Yes (asgn r) (seeds 7850) :=
  moveClause r 7850 (sparseMask 0xc01339) (by decide +kernel) fun h =>
  let h0 := neg h (eq2490 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.2

theorem seed7852 (r : Model) : Yes (asgn r) (seeds 7852) :=
  moveClause r 7852 (sparseMask 0x33303a9040b) (by decide +kernel) fun h =>
  let h0 := neg h (eq519 r) rfl
  let h1 := neg h (eq470 r) rfl
  let h2 := neg h (eq411 r) rfl
  r.q.triangle 3 7 2 h0 h1 h2

theorem seed7854 (r : Model) : Yes (asgn r) (seeds 7854) :=
  moveClause r 7854 (sparseMask 0x40b046105b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq519 r) rfl
  let h1 := neg h (eq731 r) rfl
  let h2 := neg h (eq562 r) rfl
  r.q.triangle 3 7 4 h0 h1 h2

theorem seed7856 (r : Model) : Yes (asgn r) (seeds 7856) :=
  moveClause r 7856 (sparseMask 0xac133b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2496 r) rfl
  let h1 := pos h (eq87 r) rfl
  h1 h0.2.1

theorem seed7857 (r : Model) : Yes (asgn r) (seeds 7857) :=
  moveClause r 7857 (sparseMask 0x100133b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2496 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2.2

theorem seed7858 (r : Model) : Yes (asgn r) (seeds 7858) :=
  moveClause r 7858 (sparseMask 0x14b133d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2497 r) rfl
  let h1 := neg h (eq167 r) rfl
  h0.1 h1

theorem seed7859 (r : Model) : Yes (asgn r) (seeds 7859) :=
  moveClause r 7859 (sparseMask 0xb0133d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2497 r) rfl
  let h1 := pos h (eq89 r) rfl
  h1 h0.2.1

theorem seed7860 (r : Model) : Yes (asgn r) (seeds 7860) :=
  moveClause r 7860 (sparseMask 0x104133d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2497 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.2

theorem seed7861 (r : Model) : Yes (asgn r) (seeds 7861) :=
  moveClause r 7861 (sparseMask 0xb8133f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2498 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.1

theorem seed7862 (r : Model) : Yes (asgn r) (seeds 7862) :=
  moveClause r 7862 (sparseMask 0x10c133f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2498 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.2

theorem seed7863 (r : Model) : Yes (asgn r) (seeds 7863) :=
  moveClause r 7863 (sparseMask 0xbc1341) (by decide +kernel) fun h =>
  let h0 := neg h (eq2499 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.1

theorem seed7864 (r : Model) : Yes (asgn r) (seeds 7864) :=
  moveClause r 7864 (sparseMask 0x1101341) (by decide +kernel) fun h =>
  let h0 := neg h (eq2499 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.2

theorem seed7865 (r : Model) : Yes (asgn r) (seeds 7865) :=
  moveClause r 7865 (sparseMask 0xc01343) (by decide +kernel) fun h =>
  let h0 := neg h (eq2500 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.1

theorem seed7866 (r : Model) : Yes (asgn r) (seeds 7866) :=
  moveClause r 7866 (sparseMask 0x1141343) (by decide +kernel) fun h =>
  let h0 := neg h (eq2500 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.2

theorem seed7870 (r : Model) : Yes (asgn r) (seeds 7870) :=
  moveClause r 7870 (sparseMask 0xb01345) (by decide +kernel) fun h =>
  let h0 := neg h (eq2501 r) rfl
  let h1 := pos h (eq89 r) rfl
  h1 h0.2.1

theorem seed7871 (r : Model) : Yes (asgn r) (seeds 7871) :=
  moveClause r 7871 (sparseMask 0x1321345) (by decide +kernel) fun h =>
  let h0 := neg h (eq2501 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.2

theorem seed7872 (r : Model) : Yes (asgn r) (seeds 7872) :=
  moveClause r 7872 (sparseMask 0xb81347) (by decide +kernel) fun h =>
  let h0 := neg h (eq2502 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.1

theorem seed7873 (r : Model) : Yes (asgn r) (seeds 7873) :=
  moveClause r 7873 (sparseMask 0x13a1347) (by decide +kernel) fun h =>
  let h0 := neg h (eq2502 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.2

theorem seed7874 (r : Model) : Yes (asgn r) (seeds 7874) :=
  moveClause r 7874 (sparseMask 0xbc1349) (by decide +kernel) fun h =>
  let h0 := neg h (eq2503 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.1

theorem seed7875 (r : Model) : Yes (asgn r) (seeds 7875) :=
  moveClause r 7875 (sparseMask 0x13e1349) (by decide +kernel) fun h =>
  let h0 := neg h (eq2503 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.2

theorem seed7876 (r : Model) : Yes (asgn r) (seeds 7876) :=
  moveClause r 7876 (sparseMask 0xc0134b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2504 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.1

theorem seed7877 (r : Model) : Yes (asgn r) (seeds 7877) :=
  moveClause r 7877 (sparseMask 0x142134b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2504 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.2

theorem seed7880 (r : Model) : Yes (asgn r) (seeds 7880) :=
  moveClause r 7880 (sparseMask 0x40b04990771) (by decide +kernel) fun h =>
  let h0 := neg h (eq519 r) rfl
  let h1 := neg h (eq954 r) rfl
  let h2 := neg h (eq590 r) rfl
  r.q.triangle 3 7 6 h0 h1 h2

theorem seed7882 (r : Model) : Yes (asgn r) (seeds 7882) :=
  moveClause r 7882 (sparseMask 0xb8134d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2505 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.1

theorem seed7883 (r : Model) : Yes (asgn r) (seeds 7883) :=
  moveClause r 7883 (sparseMask 0xbc134f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2506 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.1

theorem seed7884 (r : Model) : Yes (asgn r) (seeds 7884) :=
  moveClause r 7884 (sparseMask 0xc01351) (by decide +kernel) fun h =>
  let h0 := neg h (eq2507 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.1

theorem seed7888 (r : Model) : Yes (asgn r) (seeds 7888) :=
  moveClause r 7888 (sparseMask 0x1791353) (by decide +kernel) fun h =>
  let h0 := neg h (eq2508 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.1 h1

theorem seed7889 (r : Model) : Yes (asgn r) (seeds 7889) :=
  moveClause r 7889 (sparseMask 0xbc1353) (by decide +kernel) fun h =>
  let h0 := neg h (eq2508 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.1

theorem seed7890 (r : Model) : Yes (asgn r) (seeds 7890) :=
  moveClause r 7890 (sparseMask 0x1a41353) (by decide +kernel) fun h =>
  let h0 := neg h (eq2508 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed7891 (r : Model) : Yes (asgn r) (seeds 7891) :=
  moveClause r 7891 (sparseMask 0xc01355) (by decide +kernel) fun h =>
  let h0 := neg h (eq2509 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.1

theorem seed7892 (r : Model) : Yes (asgn r) (seeds 7892) :=
  moveClause r 7892 (sparseMask 0x1a81355) (by decide +kernel) fun h =>
  let h0 := neg h (eq2509 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed7896 (r : Model) : Yes (asgn r) (seeds 7896) :=
  moveClause r 7896 (sparseMask 0x17d1357) (by decide +kernel) fun h =>
  let h0 := neg h (eq2510 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed7897 (r : Model) : Yes (asgn r) (seeds 7897) :=
  moveClause r 7897 (sparseMask 0xc01357) (by decide +kernel) fun h =>
  let h0 := neg h (eq2510 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.1

theorem seed7898 (r : Model) : Yes (asgn r) (seeds 7898) :=
  moveClause r 7898 (sparseMask 0x1be1357) (by decide +kernel) fun h =>
  let h0 := neg h (eq2510 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed7905 (r : Model) : Yes (asgn r) (seeds 7905) :=
  moveClause r 7905 (sparseMask 0x81359) (by decide +kernel) fun h =>
  let h0 := neg h (eq2511 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed7906 (r : Model) : Yes (asgn r) (seeds 7906) :=
  moveClause r 7906 (sparseMask 0xe135b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2512 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed7907 (r : Model) : Yes (asgn r) (seeds 7907) :=
  moveClause r 7907 (sparseMask 0x14135d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2513 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed7908 (r : Model) : Yes (asgn r) (seeds 7908) :=
  moveClause r 7908 (sparseMask 0x20135f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2514 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed7909 (r : Model) : Yes (asgn r) (seeds 7909) :=
  moveClause r 7909 (sparseMask 0x19d1361) (by decide +kernel) fun h =>
  let h0 := neg h (eq2515 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed7912 (r : Model) : Yes (asgn r) (seeds 7912) :=
  moveClause r 7912 (sparseMask 0x2e1363) (by decide +kernel) fun h =>
  let h0 := neg h (eq2516 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed7913 (r : Model) : Yes (asgn r) (seeds 7913) :=
  moveClause r 7913 (sparseMask 0x381365) (by decide +kernel) fun h =>
  let h0 := neg h (eq2517 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed7914 (r : Model) : Yes (asgn r) (seeds 7914) :=
  moveClause r 7914 (sparseMask 0x421367) (by decide +kernel) fun h =>
  let h0 := neg h (eq2518 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed7915 (r : Model) : Yes (asgn r) (seeds 7915) :=
  moveClause r 7915 (sparseMask 0x1991369) (by decide +kernel) fun h =>
  let h0 := neg h (eq2519 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed7916 (r : Model) : Yes (asgn r) (seeds 7916) :=
  moveClause r 7916 (sparseMask 0xbc1369) (by decide +kernel) fun h =>
  let h0 := neg h (eq2519 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.2

theorem seed7917 (r : Model) : Yes (asgn r) (seeds 7917) :=
  moveClause r 7917 (sparseMask 0x19d136b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2520 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed7918 (r : Model) : Yes (asgn r) (seeds 7918) :=
  moveClause r 7918 (sparseMask 0x60136b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2520 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed7919 (r : Model) : Yes (asgn r) (seeds 7919) :=
  moveClause r 7919 (sparseMask 0xc0136b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2520 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.2

end ElevenFiveSAT
