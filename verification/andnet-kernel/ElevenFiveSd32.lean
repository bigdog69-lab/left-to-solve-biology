import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed5763 (r : Model) : Yes (asgn r) (seeds 5763) :=
  moveClause r 5763 (sparseMask 0xed0df3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1787 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.1 h1

theorem seed5764 (r : Model) : Yes (asgn r) (seeds 5764) :=
  moveClause r 5764 (sparseMask 0x160df3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1787 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2.1

theorem seed5765 (r : Model) : Yes (asgn r) (seeds 5765) :=
  moveClause r 5765 (sparseMask 0x15e0df3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1787 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.2

theorem seed5766 (r : Model) : Yes (asgn r) (seeds 5766) :=
  moveClause r 5766 (sparseMask 0xf10df5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1788 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed5767 (r : Model) : Yes (asgn r) (seeds 5767) :=
  moveClause r 5767 (sparseMask 0x1c0df5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1788 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

theorem seed5768 (r : Model) : Yes (asgn r) (seeds 5768) :=
  moveClause r 5768 (sparseMask 0x1620df5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1788 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.2

theorem seed5769 (r : Model) : Yes (asgn r) (seeds 5769) :=
  moveClause r 5769 (sparseMask 0xf50df7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1789 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed5770 (r : Model) : Yes (asgn r) (seeds 5770) :=
  moveClause r 5770 (sparseMask 0x220df7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1789 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed5771 (r : Model) : Yes (asgn r) (seeds 5771) :=
  moveClause r 5771 (sparseMask 0x1660df7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1789 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.2

theorem seed5772 (r : Model) : Yes (asgn r) (seeds 5772) :=
  moveClause r 5772 (sparseMask 0xf90df9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1790 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed5773 (r : Model) : Yes (asgn r) (seeds 5773) :=
  moveClause r 5773 (sparseMask 0x280df9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1790 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed5774 (r : Model) : Yes (asgn r) (seeds 5774) :=
  moveClause r 5774 (sparseMask 0x16a0df9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1790 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.2

theorem seed5777 (r : Model) : Yes (asgn r) (seeds 5777) :=
  moveClause r 5777 (sparseMask 0x247029b0513) (by decide +kernel) fun h =>
  let h0 := neg h (eq293 r) rfl
  let h1 := neg h (eq651 r) rfl
  let h2 := neg h (eq335 r) rfl
  r.q.triangle 1 4 7 h0 h1 h2

theorem seed5779 (r : Model) : Yes (asgn r) (seeds 5779) :=
  moveClause r 5779 (sparseMask 0xf10dfb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1791 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed5780 (r : Model) : Yes (asgn r) (seeds 5780) :=
  moveClause r 5780 (sparseMask 0x1c0dfb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1791 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

theorem seed5781 (r : Model) : Yes (asgn r) (seeds 5781) :=
  moveClause r 5781 (sparseMask 0x1840dfb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1791 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed5782 (r : Model) : Yes (asgn r) (seeds 5782) :=
  moveClause r 5782 (sparseMask 0xf50dfd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1792 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed5783 (r : Model) : Yes (asgn r) (seeds 5783) :=
  moveClause r 5783 (sparseMask 0x220dfd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1792 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed5784 (r : Model) : Yes (asgn r) (seeds 5784) :=
  moveClause r 5784 (sparseMask 0x1880dfd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1792 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed5785 (r : Model) : Yes (asgn r) (seeds 5785) :=
  moveClause r 5785 (sparseMask 0xf90dff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1793 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed5786 (r : Model) : Yes (asgn r) (seeds 5786) :=
  moveClause r 5786 (sparseMask 0x280dff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1793 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed5787 (r : Model) : Yes (asgn r) (seeds 5787) :=
  moveClause r 5787 (sparseMask 0x18c0dff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1793 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed5791 (r : Model) : Yes (asgn r) (seeds 5791) :=
  moveClause r 5791 (sparseMask 0xf50e01) (by decide +kernel) fun h =>
  let h0 := neg h (eq1794 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed5792 (r : Model) : Yes (asgn r) (seeds 5792) :=
  moveClause r 5792 (sparseMask 0x220e01) (by decide +kernel) fun h =>
  let h0 := neg h (eq1794 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed5793 (r : Model) : Yes (asgn r) (seeds 5793) :=
  moveClause r 5793 (sparseMask 0x1a40e01) (by decide +kernel) fun h =>
  let h0 := neg h (eq1794 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed5794 (r : Model) : Yes (asgn r) (seeds 5794) :=
  moveClause r 5794 (sparseMask 0xf90e03) (by decide +kernel) fun h =>
  let h0 := neg h (eq1795 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed5795 (r : Model) : Yes (asgn r) (seeds 5795) :=
  moveClause r 5795 (sparseMask 0x280e03) (by decide +kernel) fun h =>
  let h0 := neg h (eq1795 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed5796 (r : Model) : Yes (asgn r) (seeds 5796) :=
  moveClause r 5796 (sparseMask 0x1a80e03) (by decide +kernel) fun h =>
  let h0 := neg h (eq1795 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed5800 (r : Model) : Yes (asgn r) (seeds 5800) :=
  moveClause r 5800 (sparseMask 0xf90e05) (by decide +kernel) fun h =>
  let h0 := neg h (eq1796 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed5801 (r : Model) : Yes (asgn r) (seeds 5801) :=
  moveClause r 5801 (sparseMask 0x280e05) (by decide +kernel) fun h =>
  let h0 := neg h (eq1796 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed5802 (r : Model) : Yes (asgn r) (seeds 5802) :=
  moveClause r 5802 (sparseMask 0x1be0e05) (by decide +kernel) fun h =>
  let h0 := neg h (eq1796 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed5803 (r : Model) : Yes (asgn r) (seeds 5803) :=
  moveClause r 5803 (sparseMask 0x2700fa01bd0e06) (by decide +kernel) fun h =>
  let h0 := pos h (eq1796 r) rfl
  let h1 := pos h (eq126 r) rfl
  let h2 := neg h (eq21 r) rfl
  let h3 := neg h (eq224 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed5806 (r : Model) : Yes (asgn r) (seeds 5806) :=
  moveClause r 5806 (sparseMask 0x24702d50525) (by decide +kernel) fun h =>
  let h0 := neg h (eq293 r) rfl
  let h1 := neg h (eq660 r) rfl
  let h2 := neg h (eq364 r) rfl
  r.q.triangle 1 4 10 h0 h1 h2

theorem seed5810 (r : Model) : Yes (asgn r) (seeds 5810) :=
  moveClause r 5810 (sparseMask 0x1011901dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq240 r) rfl
  let h1 := neg h (eq142 r) rfl
  let h2 := neg h (eq2 r) rfl
  r.q.triangle 1 5 0 h0 h1 h2

theorem seed5812 (r : Model) : Yes (asgn r) (seeds 5812) :=
  moveClause r 5812 (sparseMask 0xe0e07) (by decide +kernel) fun h =>
  let h0 := neg h (eq1797 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed5813 (r : Model) : Yes (asgn r) (seeds 5813) :=
  moveClause r 5813 (sparseMask 0x140e09) (by decide +kernel) fun h =>
  let h0 := neg h (eq1798 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed5814 (r : Model) : Yes (asgn r) (seeds 5814) :=
  moveClause r 5814 (sparseMask 0x160e09) (by decide +kernel) fun h =>
  let h0 := neg h (eq1798 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2.2

theorem seed5815 (r : Model) : Yes (asgn r) (seeds 5815) :=
  moveClause r 5815 (sparseMask 0x1a0e0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1799 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed5816 (r : Model) : Yes (asgn r) (seeds 5816) :=
  moveClause r 5816 (sparseMask 0x1c0e0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1799 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.2

theorem seed5817 (r : Model) : Yes (asgn r) (seeds 5817) :=
  moveClause r 5817 (sparseMask 0x1270e0d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1800 r) rfl
  let h1 := neg h (eq149 r) rfl
  h0.1 h1

theorem seed5818 (r : Model) : Yes (asgn r) (seeds 5818) :=
  moveClause r 5818 (sparseMask 0x200e0d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1800 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed5819 (r : Model) : Yes (asgn r) (seeds 5819) :=
  moveClause r 5819 (sparseMask 0x220e0d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1800 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.2

theorem seed5820 (r : Model) : Yes (asgn r) (seeds 5820) :=
  moveClause r 5820 (sparseMask 0x12b0e0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1801 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed5821 (r : Model) : Yes (asgn r) (seeds 5821) :=
  moveClause r 5821 (sparseMask 0x260e0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1801 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.2.1

theorem seed5822 (r : Model) : Yes (asgn r) (seeds 5822) :=
  moveClause r 5822 (sparseMask 0x280e0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1801 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.2

theorem seed5824 (r : Model) : Yes (asgn r) (seeds 5824) :=
  moveClause r 5824 (sparseMask 0x1dd02070377) (by decide +kernel) fun h =>
  let h0 := neg h (eq240 r) rfl
  let h1 := neg h (eq445 r) rfl
  let h2 := neg h (eq261 r) rfl
  r.q.triangle 1 5 2 h0 h1 h2

theorem seed5826 (r : Model) : Yes (asgn r) (seeds 5826) :=
  moveClause r 5826 (sparseMask 0x100e11) (by decide +kernel) fun h =>
  let h0 := neg h (eq1802 r) rfl
  let h1 := pos h (eq9 r) rfl
  h1 h0.2.1

theorem seed5827 (r : Model) : Yes (asgn r) (seeds 5827) :=
  moveClause r 5827 (sparseMask 0x900e11) (by decide +kernel) fun h =>
  let h0 := neg h (eq1802 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.2

theorem seed5828 (r : Model) : Yes (asgn r) (seeds 5828) :=
  moveClause r 5828 (sparseMask 0x11f0e13) (by decide +kernel) fun h =>
  let h0 := neg h (eq1803 r) rfl
  let h1 := neg h (eq145 r) rfl
  h0.1 h1

theorem seed5829 (r : Model) : Yes (asgn r) (seeds 5829) :=
  moveClause r 5829 (sparseMask 0x160e13) (by decide +kernel) fun h =>
  let h0 := neg h (eq1803 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2.1

theorem seed5830 (r : Model) : Yes (asgn r) (seeds 5830) :=
  moveClause r 5830 (sparseMask 0x940e13) (by decide +kernel) fun h =>
  let h0 := neg h (eq1803 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.2

theorem seed5831 (r : Model) : Yes (asgn r) (seeds 5831) :=
  moveClause r 5831 (sparseMask 0x1230e15) (by decide +kernel) fun h =>
  let h0 := neg h (eq1804 r) rfl
  let h1 := neg h (eq147 r) rfl
  h0.1 h1

theorem seed5832 (r : Model) : Yes (asgn r) (seeds 5832) :=
  moveClause r 5832 (sparseMask 0x1c0e15) (by decide +kernel) fun h =>
  let h0 := neg h (eq1804 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

theorem seed5833 (r : Model) : Yes (asgn r) (seeds 5833) :=
  moveClause r 5833 (sparseMask 0x980e15) (by decide +kernel) fun h =>
  let h0 := neg h (eq1804 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.2

theorem seed5834 (r : Model) : Yes (asgn r) (seeds 5834) :=
  moveClause r 5834 (sparseMask 0x1270e17) (by decide +kernel) fun h =>
  let h0 := neg h (eq1805 r) rfl
  let h1 := neg h (eq149 r) rfl
  h0.1 h1

theorem seed5835 (r : Model) : Yes (asgn r) (seeds 5835) :=
  moveClause r 5835 (sparseMask 0x220e17) (by decide +kernel) fun h =>
  let h0 := neg h (eq1805 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed5836 (r : Model) : Yes (asgn r) (seeds 5836) :=
  moveClause r 5836 (sparseMask 0x9c0e17) (by decide +kernel) fun h =>
  let h0 := neg h (eq1805 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.2

theorem seed5837 (r : Model) : Yes (asgn r) (seeds 5837) :=
  moveClause r 5837 (sparseMask 0x12b0e19) (by decide +kernel) fun h =>
  let h0 := neg h (eq1806 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed5838 (r : Model) : Yes (asgn r) (seeds 5838) :=
  moveClause r 5838 (sparseMask 0x280e19) (by decide +kernel) fun h =>
  let h0 := neg h (eq1806 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed5839 (r : Model) : Yes (asgn r) (seeds 5839) :=
  moveClause r 5839 (sparseMask 0xa00e19) (by decide +kernel) fun h =>
  let h0 := neg h (eq1806 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.2

theorem seed5842 (r : Model) : Yes (asgn r) (seeds 5842) :=
  moveClause r 5842 (sparseMask 0x1dd0229047f) (by decide +kernel) fun h =>
  let h0 := neg h (eq240 r) rfl
  let h1 := neg h (eq577 r) rfl
  let h2 := neg h (eq278 r) rfl
  r.q.triangle 1 5 3 h0 h1 h2

theorem seed5844 (r : Model) : Yes (asgn r) (seeds 5844) :=
  moveClause r 5844 (sparseMask 0x11b0e1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1807 r) rfl
  let h1 := neg h (eq143 r) rfl
  h0.1 h1

theorem seed5845 (r : Model) : Yes (asgn r) (seeds 5845) :=
  moveClause r 5845 (sparseMask 0x100e1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1807 r) rfl
  let h1 := pos h (eq9 r) rfl
  h1 h0.2.1

theorem seed5846 (r : Model) : Yes (asgn r) (seeds 5846) :=
  moveClause r 5846 (sparseMask 0xca0e1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1807 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.2

theorem seed5847 (r : Model) : Yes (asgn r) (seeds 5847) :=
  moveClause r 5847 (sparseMask 0x11f0e1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1808 r) rfl
  let h1 := neg h (eq145 r) rfl
  h0.1 h1

theorem seed5848 (r : Model) : Yes (asgn r) (seeds 5848) :=
  moveClause r 5848 (sparseMask 0x160e1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1808 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2.1

theorem seed5849 (r : Model) : Yes (asgn r) (seeds 5849) :=
  moveClause r 5849 (sparseMask 0xce0e1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1808 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.2

theorem seed5850 (r : Model) : Yes (asgn r) (seeds 5850) :=
  moveClause r 5850 (sparseMask 0x1230e1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1809 r) rfl
  let h1 := neg h (eq147 r) rfl
  h0.1 h1

theorem seed5851 (r : Model) : Yes (asgn r) (seeds 5851) :=
  moveClause r 5851 (sparseMask 0x1c0e1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1809 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

theorem seed5852 (r : Model) : Yes (asgn r) (seeds 5852) :=
  moveClause r 5852 (sparseMask 0xd20e1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1809 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.2

theorem seed5853 (r : Model) : Yes (asgn r) (seeds 5853) :=
  moveClause r 5853 (sparseMask 0x220e21) (by decide +kernel) fun h =>
  let h0 := neg h (eq1810 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed5854 (r : Model) : Yes (asgn r) (seeds 5854) :=
  moveClause r 5854 (sparseMask 0xd60e21) (by decide +kernel) fun h =>
  let h0 := neg h (eq1810 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.2

theorem seed5855 (r : Model) : Yes (asgn r) (seeds 5855) :=
  moveClause r 5855 (sparseMask 0x12b0e23) (by decide +kernel) fun h =>
  let h0 := neg h (eq1811 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed5856 (r : Model) : Yes (asgn r) (seeds 5856) :=
  moveClause r 5856 (sparseMask 0xda0e23) (by decide +kernel) fun h =>
  let h0 := neg h (eq1811 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.2

theorem seed5859 (r : Model) : Yes (asgn r) (seeds 5859) :=
  moveClause r 5859 (sparseMask 0x1dd024b0581) (by decide +kernel) fun h =>
  let h0 := neg h (eq240 r) rfl
  let h1 := neg h (eq706 r) rfl
  let h2 := neg h (eq295 r) rfl
  r.q.triangle 1 5 4 h0 h1 h2

theorem seed5862 (r : Model) : Yes (asgn r) (seeds 5862) :=
  moveClause r 5862 (sparseMask 0x1dd02830607) (by decide +kernel) fun h =>
  let h0 := neg h (eq240 r) rfl
  let h1 := neg h (eq773 r) rfl
  let h2 := neg h (eq323 r) rfl
  r.q.triangle 1 5 6 h0 h1 h2

theorem seed5864 (r : Model) : Yes (asgn r) (seeds 5864) :=
  moveClause r 5864 (sparseMask 0x11f0e25) (by decide +kernel) fun h =>
  let h0 := neg h (eq1817 r) rfl
  let h1 := neg h (eq145 r) rfl
  h0.1 h1

theorem seed5865 (r : Model) : Yes (asgn r) (seeds 5865) :=
  moveClause r 5865 (sparseMask 0x160e25) (by decide +kernel) fun h =>
  let h0 := neg h (eq1817 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2.1

theorem seed5866 (r : Model) : Yes (asgn r) (seeds 5866) :=
  moveClause r 5866 (sparseMask 0x15e0e25) (by decide +kernel) fun h =>
  let h0 := neg h (eq1817 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.2

theorem seed5867 (r : Model) : Yes (asgn r) (seeds 5867) :=
  moveClause r 5867 (sparseMask 0x1230e27) (by decide +kernel) fun h =>
  let h0 := neg h (eq1818 r) rfl
  let h1 := neg h (eq147 r) rfl
  h0.1 h1

theorem seed5868 (r : Model) : Yes (asgn r) (seeds 5868) :=
  moveClause r 5868 (sparseMask 0x1c0e27) (by decide +kernel) fun h =>
  let h0 := neg h (eq1818 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

theorem seed5869 (r : Model) : Yes (asgn r) (seeds 5869) :=
  moveClause r 5869 (sparseMask 0x1620e27) (by decide +kernel) fun h =>
  let h0 := neg h (eq1818 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.2

theorem seed5870 (r : Model) : Yes (asgn r) (seeds 5870) :=
  moveClause r 5870 (sparseMask 0x220e29) (by decide +kernel) fun h =>
  let h0 := neg h (eq1819 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed5871 (r : Model) : Yes (asgn r) (seeds 5871) :=
  moveClause r 5871 (sparseMask 0x1660e29) (by decide +kernel) fun h =>
  let h0 := neg h (eq1819 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.2

theorem seed5872 (r : Model) : Yes (asgn r) (seeds 5872) :=
  moveClause r 5872 (sparseMask 0x12b0e2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1820 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed5873 (r : Model) : Yes (asgn r) (seeds 5873) :=
  moveClause r 5873 (sparseMask 0x280e2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1820 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed5874 (r : Model) : Yes (asgn r) (seeds 5874) :=
  moveClause r 5874 (sparseMask 0x16a0e2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1820 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.2

theorem seed5877 (r : Model) : Yes (asgn r) (seeds 5877) :=
  moveClause r 5877 (sparseMask 0x1dd029b060d) (by decide +kernel) fun h =>
  let h0 := neg h (eq240 r) rfl
  let h1 := neg h (eq776 r) rfl
  let h2 := neg h (eq335 r) rfl
  r.q.triangle 1 5 7 h0 h1 h2

theorem seed5879 (r : Model) : Yes (asgn r) (seeds 5879) :=
  moveClause r 5879 (sparseMask 0x1c0e2d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1821 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

theorem seed5880 (r : Model) : Yes (asgn r) (seeds 5880) :=
  moveClause r 5880 (sparseMask 0x1840e2d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1821 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed5881 (r : Model) : Yes (asgn r) (seeds 5881) :=
  moveClause r 5881 (sparseMask 0x220e2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1822 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed5882 (r : Model) : Yes (asgn r) (seeds 5882) :=
  moveClause r 5882 (sparseMask 0x1880e2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1822 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed5883 (r : Model) : Yes (asgn r) (seeds 5883) :=
  moveClause r 5883 (sparseMask 0x12b0e31) (by decide +kernel) fun h =>
  let h0 := neg h (eq1823 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed5884 (r : Model) : Yes (asgn r) (seeds 5884) :=
  moveClause r 5884 (sparseMask 0x280e31) (by decide +kernel) fun h =>
  let h0 := neg h (eq1823 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed5885 (r : Model) : Yes (asgn r) (seeds 5885) :=
  moveClause r 5885 (sparseMask 0x18c0e31) (by decide +kernel) fun h =>
  let h0 := neg h (eq1823 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed5888 (r : Model) : Yes (asgn r) (seeds 5888) :=
  moveClause r 5888 (sparseMask 0x1dd02b10613) (by decide +kernel) fun h =>
  let h0 := neg h (eq240 r) rfl
  let h1 := neg h (eq779 r) rfl
  let h2 := neg h (eq346 r) rfl
  r.q.triangle 1 5 8 h0 h1 h2

theorem seed5890 (r : Model) : Yes (asgn r) (seeds 5890) :=
  moveClause r 5890 (sparseMask 0x1270e33) (by decide +kernel) fun h =>
  let h0 := neg h (eq1824 r) rfl
  let h1 := neg h (eq149 r) rfl
  h0.1 h1

theorem seed5891 (r : Model) : Yes (asgn r) (seeds 5891) :=
  moveClause r 5891 (sparseMask 0x220e33) (by decide +kernel) fun h =>
  let h0 := neg h (eq1824 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed5892 (r : Model) : Yes (asgn r) (seeds 5892) :=
  moveClause r 5892 (sparseMask 0x1a40e33) (by decide +kernel) fun h =>
  let h0 := neg h (eq1824 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed5893 (r : Model) : Yes (asgn r) (seeds 5893) :=
  moveClause r 5893 (sparseMask 0x280e35) (by decide +kernel) fun h =>
  let h0 := neg h (eq1825 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed5897 (r : Model) : Yes (asgn r) (seeds 5897) :=
  moveClause r 5897 (sparseMask 0x12b0e37) (by decide +kernel) fun h =>
  let h0 := neg h (eq1826 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed5898 (r : Model) : Yes (asgn r) (seeds 5898) :=
  moveClause r 5898 (sparseMask 0x280e37) (by decide +kernel) fun h =>
  let h0 := neg h (eq1826 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed5899 (r : Model) : Yes (asgn r) (seeds 5899) :=
  moveClause r 5899 (sparseMask 0x1be0e37) (by decide +kernel) fun h =>
  let h0 := neg h (eq1826 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed5902 (r : Model) : Yes (asgn r) (seeds 5902) :=
  moveClause r 5902 (sparseMask 0x1dd02d5061f) (by decide +kernel) fun h =>
  let h0 := neg h (eq240 r) rfl
  let h1 := neg h (eq785 r) rfl
  let h2 := neg h (eq364 r) rfl
  r.q.triangle 1 5 10 h0 h1 h2

theorem seed5907 (r : Model) : Yes (asgn r) (seeds 5907) :=
  moveClause r 5907 (sparseMask 0x80e39) (by decide +kernel) fun h =>
  let h0 := neg h (eq1827 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed5908 (r : Model) : Yes (asgn r) (seeds 5908) :=
  moveClause r 5908 (sparseMask 0x140e3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1828 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed5909 (r : Model) : Yes (asgn r) (seeds 5909) :=
  moveClause r 5909 (sparseMask 0x160e3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1828 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2.2

theorem seed5910 (r : Model) : Yes (asgn r) (seeds 5910) :=
  moveClause r 5910 (sparseMask 0x1a0e3d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1829 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed5911 (r : Model) : Yes (asgn r) (seeds 5911) :=
  moveClause r 5911 (sparseMask 0x1c0e3d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1829 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.2

theorem seed5912 (r : Model) : Yes (asgn r) (seeds 5912) :=
  moveClause r 5912 (sparseMask 0x200e3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1830 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed5913 (r : Model) : Yes (asgn r) (seeds 5913) :=
  moveClause r 5913 (sparseMask 0x220e3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1830 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.2

theorem seed5914 (r : Model) : Yes (asgn r) (seeds 5914) :=
  moveClause r 5914 (sparseMask 0x1570e41) (by decide +kernel) fun h =>
  let h0 := neg h (eq1831 r) rfl
  let h1 := neg h (eq173 r) rfl
  h0.1 h1

theorem seed5915 (r : Model) : Yes (asgn r) (seeds 5915) :=
  moveClause r 5915 (sparseMask 0x280e41) (by decide +kernel) fun h =>
  let h0 := neg h (eq1831 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.2

theorem seed5918 (r : Model) : Yes (asgn r) (seeds 5918) :=
  moveClause r 5918 (sparseMask 0x8c0e43) (by decide +kernel) fun h =>
  let h0 := neg h (eq1832 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.2

theorem seed5919 (r : Model) : Yes (asgn r) (seeds 5919) :=
  moveClause r 5919 (sparseMask 0x160e45) (by decide +kernel) fun h =>
  let h0 := neg h (eq1833 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2.1

theorem seed5920 (r : Model) : Yes (asgn r) (seeds 5920) :=
  moveClause r 5920 (sparseMask 0x940e45) (by decide +kernel) fun h =>
  let h0 := neg h (eq1833 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.2

theorem seed5921 (r : Model) : Yes (asgn r) (seeds 5921) :=
  moveClause r 5921 (sparseMask 0x14f0e47) (by decide +kernel) fun h =>
  let h0 := neg h (eq1834 r) rfl
  let h1 := neg h (eq169 r) rfl
  h0.1 h1

theorem seed5922 (r : Model) : Yes (asgn r) (seeds 5922) :=
  moveClause r 5922 (sparseMask 0x1c0e47) (by decide +kernel) fun h =>
  let h0 := neg h (eq1834 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2.1

theorem seed5923 (r : Model) : Yes (asgn r) (seeds 5923) :=
  moveClause r 5923 (sparseMask 0x980e47) (by decide +kernel) fun h =>
  let h0 := neg h (eq1834 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.2

theorem seed5924 (r : Model) : Yes (asgn r) (seeds 5924) :=
  moveClause r 5924 (sparseMask 0x220e49) (by decide +kernel) fun h =>
  let h0 := neg h (eq1835 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed5925 (r : Model) : Yes (asgn r) (seeds 5925) :=
  moveClause r 5925 (sparseMask 0x9c0e49) (by decide +kernel) fun h =>
  let h0 := neg h (eq1835 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.2

theorem seed5926 (r : Model) : Yes (asgn r) (seeds 5926) :=
  moveClause r 5926 (sparseMask 0x1570e4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1836 r) rfl
  let h1 := neg h (eq173 r) rfl
  h0.1 h1

theorem seed5927 (r : Model) : Yes (asgn r) (seeds 5927) :=
  moveClause r 5927 (sparseMask 0x280e4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1836 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2.1

theorem seed5928 (r : Model) : Yes (asgn r) (seeds 5928) :=
  moveClause r 5928 (sparseMask 0xa00e4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1836 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.2

theorem seed5931 (r : Model) : Yes (asgn r) (seeds 5931) :=
  moveClause r 5931 (sparseMask 0x1e302290499) (by decide +kernel) fun h =>
  let h0 := neg h (eq243 r) rfl
  let h1 := neg h (eq590 r) rfl
  let h2 := neg h (eq278 r) rfl
  r.q.triangle 1 6 3 h0 h1 h2

theorem seed5933 (r : Model) : Yes (asgn r) (seeds 5933) :=
  moveClause r 5933 (sparseMask 0xc60e4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1837 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.2

theorem seed5934 (r : Model) : Yes (asgn r) (seeds 5934) :=
  moveClause r 5934 (sparseMask 0x160e4f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1838 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2.1

theorem seed5935 (r : Model) : Yes (asgn r) (seeds 5935) :=
  moveClause r 5935 (sparseMask 0xd20e51) (by decide +kernel) fun h =>
  let h0 := neg h (eq1839 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.2

theorem seed5936 (r : Model) : Yes (asgn r) (seeds 5936) :=
  moveClause r 5936 (sparseMask 0x220e53) (by decide +kernel) fun h =>
  let h0 := neg h (eq1840 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed5937 (r : Model) : Yes (asgn r) (seeds 5937) :=
  moveClause r 5937 (sparseMask 0xda0e55) (by decide +kernel) fun h =>
  let h0 := neg h (eq1841 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.2

end ElevenFiveSAT
