import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed8820 (r : Model) : Yes (asgn r) (seeds 8820) :=
  moveClause r 8820 (sparseMask 0xee15bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq2870 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2.2

theorem seed8821 (r : Model) : Yes (asgn r) (seeds 8821) :=
  moveClause r 8821 (sparseMask 0x19915c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2871 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed8822 (r : Model) : Yes (asgn r) (seeds 8822) :=
  moveClause r 8822 (sparseMask 0xf215c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2871 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.2

theorem seed8823 (r : Model) : Yes (asgn r) (seeds 8823) :=
  moveClause r 8823 (sparseMask 0xda15c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2872 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.1

theorem seed8825 (r : Model) : Yes (asgn r) (seeds 8825) :=
  moveClause r 8825 (sparseMask 0x51f058106c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq657 r) rfl
  let h1 := neg h (eq867 r) rfl
  let h2 := neg h (eq706 r) rfl
  r.q.triangle 4 9 5 h0 h1 h2

theorem seed8827 (r : Model) : Yes (asgn r) (seeds 8827) :=
  moveClause r 8827 (sparseMask 0x13215c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2873 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.2

theorem seed8828 (r : Model) : Yes (asgn r) (seeds 8828) :=
  moveClause r 8828 (sparseMask 0xee15c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2874 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2.1

theorem seed8829 (r : Model) : Yes (asgn r) (seeds 8829) :=
  moveClause r 8829 (sparseMask 0xf215c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2875 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.1

theorem seed8830 (r : Model) : Yes (asgn r) (seeds 8830) :=
  moveClause r 8830 (sparseMask 0x14215cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2876 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.2

theorem seed8833 (r : Model) : Yes (asgn r) (seeds 8833) :=
  moveClause r 8833 (sparseMask 0x51f059b0793) (by decide +kernel) fun h =>
  let h0 := neg h (eq657 r) rfl
  let h1 := neg h (eq971 r) rfl
  let h2 := neg h (eq719 r) rfl
  r.q.triangle 4 9 6 h0 h1 h2

theorem seed8835 (r : Model) : Yes (asgn r) (seeds 8835) :=
  moveClause r 8835 (sparseMask 0xee15cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2877 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2.1

theorem seed8836 (r : Model) : Yes (asgn r) (seeds 8836) :=
  moveClause r 8836 (sparseMask 0x15e15cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2877 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.2

theorem seed8837 (r : Model) : Yes (asgn r) (seeds 8837) :=
  moveClause r 8837 (sparseMask 0x19915cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq2878 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed8838 (r : Model) : Yes (asgn r) (seeds 8838) :=
  moveClause r 8838 (sparseMask 0xf215cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq2878 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.1

theorem seed8839 (r : Model) : Yes (asgn r) (seeds 8839) :=
  moveClause r 8839 (sparseMask 0xfa15d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2879 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.1

theorem seed8840 (r : Model) : Yes (asgn r) (seeds 8840) :=
  moveClause r 8840 (sparseMask 0x16a15d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2879 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.2

theorem seed8844 (r : Model) : Yes (asgn r) (seeds 8844) :=
  moveClause r 8844 (sparseMask 0x19915d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2880 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed8845 (r : Model) : Yes (asgn r) (seeds 8845) :=
  moveClause r 8845 (sparseMask 0x18415d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2880 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed8846 (r : Model) : Yes (asgn r) (seeds 8846) :=
  moveClause r 8846 (sparseMask 0x1b715d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2881 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed8847 (r : Model) : Yes (asgn r) (seeds 8847) :=
  moveClause r 8847 (sparseMask 0xfa15d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2881 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2.1

theorem seed8850 (r : Model) : Yes (asgn r) (seeds 8850) :=
  moveClause r 8850 (sparseMask 0x51f05c908f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq657 r) rfl
  let h1 := neg h (eq1146 r) rfl
  let h2 := neg h (eq742 r) rfl
  r.q.triangle 4 9 8 h0 h1 h2

theorem seed8852 (r : Model) : Yes (asgn r) (seeds 8852) :=
  moveClause r 8852 (sparseMask 0x1a815d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2882 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed8855 (r : Model) : Yes (asgn r) (seeds 8855) :=
  moveClause r 8855 (sparseMask 0x51f05ed090d) (by decide +kernel) fun h =>
  let h0 := neg h (eq657 r) rfl
  let h1 := neg h (eq1160 r) rfl
  let h2 := neg h (eq760 r) rfl
  r.q.triangle 4 9 10 h0 h1 h2

theorem seed8860 (r : Model) : Yes (asgn r) (seeds 8860) :=
  moveClause r 8860 (sparseMask 0x2e15d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2888 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed8861 (r : Model) : Yes (asgn r) (seeds 8861) :=
  moveClause r 8861 (sparseMask 0xea15db) (by decide +kernel) fun h =>
  let h0 := neg h (eq2889 r) rfl
  let h1 := pos h (eq118 r) rfl
  h1 h0.2.2

theorem seed8862 (r : Model) : Yes (asgn r) (seeds 8862) :=
  moveClause r 8862 (sparseMask 0xee15dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2890 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2.2

theorem seed8863 (r : Model) : Yes (asgn r) (seeds 8863) :=
  moveClause r 8863 (sparseMask 0xf215df) (by decide +kernel) fun h =>
  let h0 := neg h (eq2891 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.2

theorem seed8864 (r : Model) : Yes (asgn r) (seeds 8864) :=
  moveClause r 8864 (sparseMask 0x5615e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2892 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed8866 (r : Model) : Yes (asgn r) (seeds 8866) :=
  moveClause r 8866 (sparseMask 0x35503e30525) (by decide +kernel) fun h =>
  let h0 := neg h (eq660 r) rfl
  let h1 := neg h (eq499 r) rfl
  let h2 := neg h (eq428 r) rfl
  r.q.triangle 4 10 2 h0 h1 h2

theorem seed8868 (r : Model) : Yes (asgn r) (seeds 8868) :=
  moveClause r 8868 (sparseMask 0x8c15e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2893 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed8869 (r : Model) : Yes (asgn r) (seeds 8869) :=
  moveClause r 8869 (sparseMask 0x9015e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2894 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed8870 (r : Model) : Yes (asgn r) (seeds 8870) :=
  moveClause r 8870 (sparseMask 0xea15e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2894 r) rfl
  let h1 := pos h (eq118 r) rfl
  h1 h0.2.2

theorem seed8871 (r : Model) : Yes (asgn r) (seeds 8871) :=
  moveClause r 8871 (sparseMask 0x9415e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2895 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed8872 (r : Model) : Yes (asgn r) (seeds 8872) :=
  moveClause r 8872 (sparseMask 0xee15e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2895 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2.2

theorem seed8873 (r : Model) : Yes (asgn r) (seeds 8873) :=
  moveClause r 8873 (sparseMask 0xf215e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2896 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.2

theorem seed8874 (r : Model) : Yes (asgn r) (seeds 8874) :=
  moveClause r 8874 (sparseMask 0x1b715eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2897 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed8875 (r : Model) : Yes (asgn r) (seeds 8875) :=
  moveClause r 8875 (sparseMask 0x9c15eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2897 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed8876 (r : Model) : Yes (asgn r) (seeds 8876) :=
  moveClause r 8876 (sparseMask 0xf615eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2897 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.2

theorem seed8878 (r : Model) : Yes (asgn r) (seeds 8878) :=
  moveClause r 8878 (sparseMask 0x45d04eb0525) (by decide +kernel) fun h =>
  let h0 := neg h (eq660 r) rfl
  let h1 := neg h (eq631 r) rfl
  let h2 := neg h (eq560 r) rfl
  r.q.triangle 4 10 3 h0 h1 h2

theorem seed8880 (r : Model) : Yes (asgn r) (seeds 8880) :=
  moveClause r 8880 (sparseMask 0xe615ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq2898 r) rfl
  let h1 := pos h (eq116 r) rfl
  h1 h0.2.2

theorem seed8881 (r : Model) : Yes (asgn r) (seeds 8881) :=
  moveClause r 8881 (sparseMask 0xea15ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq2899 r) rfl
  let h1 := pos h (eq118 r) rfl
  h1 h0.2.2

theorem seed8882 (r : Model) : Yes (asgn r) (seeds 8882) :=
  moveClause r 8882 (sparseMask 0xee15f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2900 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2.2

theorem seed8883 (r : Model) : Yes (asgn r) (seeds 8883) :=
  moveClause r 8883 (sparseMask 0xf215f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2901 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.2

theorem seed8884 (r : Model) : Yes (asgn r) (seeds 8884) :=
  moveClause r 8884 (sparseMask 0xd615f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2902 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.1

theorem seed8886 (r : Model) : Yes (asgn r) (seeds 8886) :=
  moveClause r 8886 (sparseMask 0x525058106d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq660 r) rfl
  let h1 := neg h (eq874 r) rfl
  let h2 := neg h (eq706 r) rfl
  r.q.triangle 4 10 5 h0 h1 h2

theorem seed8888 (r : Model) : Yes (asgn r) (seeds 8888) :=
  moveClause r 8888 (sparseMask 0x15715f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2903 r) rfl
  let h1 := neg h (eq173 r) rfl
  h0.1 h1

theorem seed8889 (r : Model) : Yes (asgn r) (seeds 8889) :=
  moveClause r 8889 (sparseMask 0x13615f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2904 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.2

theorem seed8890 (r : Model) : Yes (asgn r) (seeds 8890) :=
  moveClause r 8890 (sparseMask 0xf215fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2905 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.1

theorem seed8891 (r : Model) : Yes (asgn r) (seeds 8891) :=
  moveClause r 8891 (sparseMask 0x13a15fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2905 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.2

theorem seed8892 (r : Model) : Yes (asgn r) (seeds 8892) :=
  moveClause r 8892 (sparseMask 0xf615fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2906 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.1

theorem seed8895 (r : Model) : Yes (asgn r) (seeds 8895) :=
  moveClause r 8895 (sparseMask 0x525059b079f) (by decide +kernel) fun h =>
  let h0 := neg h (eq660 r) rfl
  let h1 := neg h (eq977 r) rfl
  let h2 := neg h (eq719 r) rfl
  r.q.triangle 4 10 6 h0 h1 h2

theorem seed8897 (r : Model) : Yes (asgn r) (seeds 8897) :=
  moveClause r 8897 (sparseMask 0xee15ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq2907 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2.1

theorem seed8898 (r : Model) : Yes (asgn r) (seeds 8898) :=
  moveClause r 8898 (sparseMask 0x15e15ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq2907 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.2

theorem seed8899 (r : Model) : Yes (asgn r) (seeds 8899) :=
  moveClause r 8899 (sparseMask 0xf21601) (by decide +kernel) fun h =>
  let h0 := neg h (eq2908 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2.1

theorem seed8900 (r : Model) : Yes (asgn r) (seeds 8900) :=
  moveClause r 8900 (sparseMask 0x1621601) (by decide +kernel) fun h =>
  let h0 := neg h (eq2908 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.2

theorem seed8901 (r : Model) : Yes (asgn r) (seeds 8901) :=
  moveClause r 8901 (sparseMask 0xf61603) (by decide +kernel) fun h =>
  let h0 := neg h (eq2909 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.1

theorem seed8902 (r : Model) : Yes (asgn r) (seeds 8902) :=
  moveClause r 8902 (sparseMask 0x1661603) (by decide +kernel) fun h =>
  let h0 := neg h (eq2909 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.2

theorem seed8905 (r : Model) : Yes (asgn r) (seeds 8905) :=
  moveClause r 8905 (sparseMask 0x52505b30857) (by decide +kernel) fun h =>
  let h0 := neg h (eq660 r) rfl
  let h1 := neg h (eq1069 r) rfl
  let h2 := neg h (eq731 r) rfl
  r.q.triangle 4 10 7 h0 h1 h2

theorem seed8907 (r : Model) : Yes (asgn r) (seeds 8907) :=
  moveClause r 8907 (sparseMask 0x19d1605) (by decide +kernel) fun h =>
  let h0 := neg h (eq2910 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed8908 (r : Model) : Yes (asgn r) (seeds 8908) :=
  moveClause r 8908 (sparseMask 0x1841605) (by decide +kernel) fun h =>
  let h0 := neg h (eq2910 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed8909 (r : Model) : Yes (asgn r) (seeds 8909) :=
  moveClause r 8909 (sparseMask 0x1b71607) (by decide +kernel) fun h =>
  let h0 := neg h (eq2911 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed8910 (r : Model) : Yes (asgn r) (seeds 8910) :=
  moveClause r 8910 (sparseMask 0xf61607) (by decide +kernel) fun h =>
  let h0 := neg h (eq2911 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2.1

theorem seed8911 (r : Model) : Yes (asgn r) (seeds 8911) :=
  moveClause r 8911 (sparseMask 0x1881607) (by decide +kernel) fun h =>
  let h0 := neg h (eq2911 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed8914 (r : Model) : Yes (asgn r) (seeds 8914) :=
  moveClause r 8914 (sparseMask 0x52505c908f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq660 r) rfl
  let h1 := neg h (eq1149 r) rfl
  let h2 := neg h (eq742 r) rfl
  r.q.triangle 4 10 8 h0 h1 h2

theorem seed8916 (r : Model) : Yes (asgn r) (seeds 8916) :=
  moveClause r 8916 (sparseMask 0x1a41609) (by decide +kernel) fun h =>
  let h0 := neg h (eq2912 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed8919 (r : Model) : Yes (asgn r) (seeds 8919) :=
  moveClause r 8919 (sparseMask 0x52505dd096f) (by decide +kernel) fun h =>
  let h0 := neg h (eq660 r) rfl
  let h1 := neg h (eq1209 r) rfl
  let h2 := neg h (eq752 r) rfl
  r.q.triangle 4 10 9 h0 h1 h2

theorem seed8923 (r : Model) : Yes (asgn r) (seeds 8923) :=
  moveClause r 8923 (sparseMask 0x500070269) (by decide +kernel) fun h =>
  let h0 := neg h (eq5 r) rfl
  let h1 := neg h (eq310 r) rfl
  let h2 := neg h (eq4 r) rfl
  r.q.route 5 0 1 h0 h1 h2

theorem seed8925 (r : Model) : Yes (asgn r) (seeds 8925) :=
  moveClause r 8925 (sparseMask 0x38160b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2913 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed8926 (r : Model) : Yes (asgn r) (seeds 8926) :=
  moveClause r 8926 (sparseMask 0x11c160b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2913 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2.2

theorem seed8927 (r : Model) : Yes (asgn r) (seeds 8927) :=
  moveClause r 8927 (sparseMask 0x43160d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2914 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.1 h1

theorem seed8928 (r : Model) : Yes (asgn r) (seeds 8928) :=
  moveClause r 8928 (sparseMask 0x42160d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2914 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed8929 (r : Model) : Yes (asgn r) (seeds 8929) :=
  moveClause r 8929 (sparseMask 0x4d160f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2915 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed8930 (r : Model) : Yes (asgn r) (seeds 8930) :=
  moveClause r 8930 (sparseMask 0x4c160f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2915 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed8931 (r : Model) : Yes (asgn r) (seeds 8931) :=
  moveClause r 8931 (sparseMask 0x124160f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2915 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed8932 (r : Model) : Yes (asgn r) (seeds 8932) :=
  moveClause r 8932 (sparseMask 0x561611) (by decide +kernel) fun h =>
  let h0 := neg h (eq2916 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed8933 (r : Model) : Yes (asgn r) (seeds 8933) :=
  moveClause r 8933 (sparseMask 0x1281611) (by decide +kernel) fun h =>
  let h0 := neg h (eq2916 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed8934 (r : Model) : Yes (asgn r) (seeds 8934) :=
  moveClause r 8934 (sparseMask 0x601613) (by decide +kernel) fun h =>
  let h0 := neg h (eq2917 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed8935 (r : Model) : Yes (asgn r) (seeds 8935) :=
  moveClause r 8935 (sparseMask 0x12c1613) (by decide +kernel) fun h =>
  let h0 := neg h (eq2917 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed8937 (r : Model) : Yes (asgn r) (seeds 8937) :=
  moveClause r 8937 (sparseMask 0x7006f0377) (by decide +kernel) fun h =>
  let h0 := neg h (eq5 r) rfl
  let h1 := neg h (eq445 r) rfl
  let h2 := neg h (eq57 r) rfl
  r.q.route 5 0 2 h0 h1 h2

theorem seed8939 (r : Model) : Yes (asgn r) (seeds 8939) :=
  moveClause r 8939 (sparseMask 0x391615) (by decide +kernel) fun h =>
  let h0 := neg h (eq2918 r) rfl
  let h1 := neg h (eq30 r) rfl
  h0.1 h1

theorem seed8940 (r : Model) : Yes (asgn r) (seeds 8940) :=
  moveClause r 8940 (sparseMask 0x901615) (by decide +kernel) fun h =>
  let h0 := neg h (eq2918 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed8941 (r : Model) : Yes (asgn r) (seeds 8941) :=
  moveClause r 8941 (sparseMask 0x431617) (by decide +kernel) fun h =>
  let h0 := neg h (eq2919 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.1 h1

theorem seed8942 (r : Model) : Yes (asgn r) (seeds 8942) :=
  moveClause r 8942 (sparseMask 0x941617) (by decide +kernel) fun h =>
  let h0 := neg h (eq2919 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed8943 (r : Model) : Yes (asgn r) (seeds 8943) :=
  moveClause r 8943 (sparseMask 0x1201617) (by decide +kernel) fun h =>
  let h0 := neg h (eq2919 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed8944 (r : Model) : Yes (asgn r) (seeds 8944) :=
  moveClause r 8944 (sparseMask 0x4d1619) (by decide +kernel) fun h =>
  let h0 := neg h (eq2920 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed8945 (r : Model) : Yes (asgn r) (seeds 8945) :=
  moveClause r 8945 (sparseMask 0x981619) (by decide +kernel) fun h =>
  let h0 := neg h (eq2920 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.1

theorem seed8946 (r : Model) : Yes (asgn r) (seeds 8946) :=
  moveClause r 8946 (sparseMask 0x1241619) (by decide +kernel) fun h =>
  let h0 := neg h (eq2920 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed8947 (r : Model) : Yes (asgn r) (seeds 8947) :=
  moveClause r 8947 (sparseMask 0x57161b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2921 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

theorem seed8948 (r : Model) : Yes (asgn r) (seeds 8948) :=
  moveClause r 8948 (sparseMask 0x9c161b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2921 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed8949 (r : Model) : Yes (asgn r) (seeds 8949) :=
  moveClause r 8949 (sparseMask 0x128161b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2921 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed8950 (r : Model) : Yes (asgn r) (seeds 8950) :=
  moveClause r 8950 (sparseMask 0x61161d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2922 r) rfl
  let h1 := neg h (eq50 r) rfl
  h0.1 h1

theorem seed8951 (r : Model) : Yes (asgn r) (seeds 8951) :=
  moveClause r 8951 (sparseMask 0xa0161d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2922 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.1

theorem seed8952 (r : Model) : Yes (asgn r) (seeds 8952) :=
  moveClause r 8952 (sparseMask 0x12c161d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2922 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed8954 (r : Model) : Yes (asgn r) (seeds 8954) :=
  moveClause r 8954 (sparseMask 0x700a800ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq5 r) rfl
  let h1 := neg h (eq87 r) rfl
  let h2 := pos h (eq85 r) rfl
  h2 ((r.q.mono 5 0 3 h0 (swap r 3 5 h1)))

theorem seed8955 (r : Model) : Yes (asgn r) (seeds 8955) :=
  moveClause r 8955 (sparseMask 0x700a9047f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5 r) rfl
  let h1 := neg h (eq577 r) rfl
  let h2 := neg h (eq86 r) rfl
  r.q.route 5 0 3 h0 h1 h2

theorem seed8957 (r : Model) : Yes (asgn r) (seeds 8957) :=
  moveClause r 8957 (sparseMask 0x39161f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2923 r) rfl
  let h1 := neg h (eq30 r) rfl
  h0.1 h1

theorem seed8958 (r : Model) : Yes (asgn r) (seeds 8958) :=
  moveClause r 8958 (sparseMask 0x11c161f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2923 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2.2

theorem seed8959 (r : Model) : Yes (asgn r) (seeds 8959) :=
  moveClause r 8959 (sparseMask 0x431621) (by decide +kernel) fun h =>
  let h0 := neg h (eq2924 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.1 h1

theorem seed8960 (r : Model) : Yes (asgn r) (seeds 8960) :=
  moveClause r 8960 (sparseMask 0x1201621) (by decide +kernel) fun h =>
  let h0 := neg h (eq2924 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed8961 (r : Model) : Yes (asgn r) (seeds 8961) :=
  moveClause r 8961 (sparseMask 0xd21623) (by decide +kernel) fun h =>
  let h0 := neg h (eq2925 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.1

theorem seed8962 (r : Model) : Yes (asgn r) (seeds 8962) :=
  moveClause r 8962 (sparseMask 0x1241623) (by decide +kernel) fun h =>
  let h0 := neg h (eq2925 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed8963 (r : Model) : Yes (asgn r) (seeds 8963) :=
  moveClause r 8963 (sparseMask 0x571625) (by decide +kernel) fun h =>
  let h0 := neg h (eq2926 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

theorem seed8964 (r : Model) : Yes (asgn r) (seeds 8964) :=
  moveClause r 8964 (sparseMask 0xd61625) (by decide +kernel) fun h =>
  let h0 := neg h (eq2926 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.1

theorem seed8965 (r : Model) : Yes (asgn r) (seeds 8965) :=
  moveClause r 8965 (sparseMask 0x1281625) (by decide +kernel) fun h =>
  let h0 := neg h (eq2926 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed8966 (r : Model) : Yes (asgn r) (seeds 8966) :=
  moveClause r 8966 (sparseMask 0xda1627) (by decide +kernel) fun h =>
  let h0 := neg h (eq2927 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.1

theorem seed8967 (r : Model) : Yes (asgn r) (seeds 8967) :=
  moveClause r 8967 (sparseMask 0x12c1627) (by decide +kernel) fun h =>
  let h0 := neg h (eq2927 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed8969 (r : Model) : Yes (asgn r) (seeds 8969) :=
  moveClause r 8969 (sparseMask 0x700e200e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5 r) rfl
  let h1 := neg h (eq116 r) rfl
  let h2 := pos h (eq114 r) rfl
  h2 ((r.q.mono 5 0 4 h0 (swap r 4 5 h1)))

theorem seed8970 (r : Model) : Yes (asgn r) (seeds 8970) :=
  moveClause r 8970 (sparseMask 0x700e30581) (by decide +kernel) fun h =>
  let h0 := neg h (eq5 r) rfl
  let h1 := neg h (eq706 r) rfl
  let h2 := neg h (eq115 r) rfl
  r.q.route 5 0 4 h0 h1 h2

theorem seed8972 (r : Model) : Yes (asgn r) (seeds 8972) :=
  moveClause r 8972 (sparseMask 0x11c1629) (by decide +kernel) fun h =>
  let h0 := neg h (eq2928 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2.2

theorem seed8973 (r : Model) : Yes (asgn r) (seeds 8973) :=
  moveClause r 8973 (sparseMask 0x43162b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2929 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.1 h1

theorem seed8974 (r : Model) : Yes (asgn r) (seeds 8974) :=
  moveClause r 8974 (sparseMask 0x120162b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2929 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed8975 (r : Model) : Yes (asgn r) (seeds 8975) :=
  moveClause r 8975 (sparseMask 0x4d162d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2930 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed8976 (r : Model) : Yes (asgn r) (seeds 8976) :=
  moveClause r 8976 (sparseMask 0x10c162d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2930 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.1

theorem seed8977 (r : Model) : Yes (asgn r) (seeds 8977) :=
  moveClause r 8977 (sparseMask 0x124162d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2930 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed8978 (r : Model) : Yes (asgn r) (seeds 8978) :=
  moveClause r 8978 (sparseMask 0x110162f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2931 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.1

theorem seed8979 (r : Model) : Yes (asgn r) (seeds 8979) :=
  moveClause r 8979 (sparseMask 0x128162f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2931 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed8980 (r : Model) : Yes (asgn r) (seeds 8980) :=
  moveClause r 8980 (sparseMask 0x1141631) (by decide +kernel) fun h =>
  let h0 := neg h (eq2932 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.1

theorem seed8981 (r : Model) : Yes (asgn r) (seeds 8981) :=
  moveClause r 8981 (sparseMask 0x12c1631) (by decide +kernel) fun h =>
  let h0 := neg h (eq2932 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed8983 (r : Model) : Yes (asgn r) (seeds 8983) :=
  moveClause r 8983 (sparseMask 0x7003a011b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5 r) rfl
  let h1 := neg h (eq143 r) rfl
  let h2 := pos h (eq30 r) rfl
  h2 ((r.q.mono 5 0 6 h0 h1))

theorem seed8984 (r : Model) : Yes (asgn r) (seeds 8984) :=
  moveClause r 8984 (sparseMask 0x3b01190687) (by decide +kernel) fun h =>
  let h0 := neg h (eq142 r) rfl
  let h1 := neg h (eq31 r) rfl
  let h2 := neg h (eq837 r) rfl
  r.q.triangle 5 0 6 h0 h1 h2

theorem seed8986 (r : Model) : Yes (asgn r) (seeds 8986) :=
  moveClause r 8986 (sparseMask 0x431633) (by decide +kernel) fun h =>
  let h0 := neg h (eq2933 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.1 h1

theorem seed8987 (r : Model) : Yes (asgn r) (seeds 8987) :=
  moveClause r 8987 (sparseMask 0x1201633) (by decide +kernel) fun h =>
  let h0 := neg h (eq2933 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.1

theorem seed8988 (r : Model) : Yes (asgn r) (seeds 8988) :=
  moveClause r 8988 (sparseMask 0x15e1633) (by decide +kernel) fun h =>
  let h0 := neg h (eq2933 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.2

theorem seed8989 (r : Model) : Yes (asgn r) (seeds 8989) :=
  moveClause r 8989 (sparseMask 0x4d1635) (by decide +kernel) fun h =>
  let h0 := neg h (eq2934 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed8990 (r : Model) : Yes (asgn r) (seeds 8990) :=
  moveClause r 8990 (sparseMask 0x1241635) (by decide +kernel) fun h =>
  let h0 := neg h (eq2934 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.1

theorem seed8991 (r : Model) : Yes (asgn r) (seeds 8991) :=
  moveClause r 8991 (sparseMask 0x1621635) (by decide +kernel) fun h =>
  let h0 := neg h (eq2934 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.2

theorem seed8992 (r : Model) : Yes (asgn r) (seeds 8992) :=
  moveClause r 8992 (sparseMask 0x571637) (by decide +kernel) fun h =>
  let h0 := neg h (eq2935 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

theorem seed8993 (r : Model) : Yes (asgn r) (seeds 8993) :=
  moveClause r 8993 (sparseMask 0x1281637) (by decide +kernel) fun h =>
  let h0 := neg h (eq2935 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.1

theorem seed8994 (r : Model) : Yes (asgn r) (seeds 8994) :=
  moveClause r 8994 (sparseMask 0x1661637) (by decide +kernel) fun h =>
  let h0 := neg h (eq2935 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.2

theorem seed8995 (r : Model) : Yes (asgn r) (seeds 8995) :=
  moveClause r 8995 (sparseMask 0x12c1639) (by decide +kernel) fun h =>
  let h0 := neg h (eq2936 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.1

theorem seed8996 (r : Model) : Yes (asgn r) (seeds 8996) :=
  moveClause r 8996 (sparseMask 0x16a1639) (by decide +kernel) fun h =>
  let h0 := neg h (eq2936 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.2

theorem seed8998 (r : Model) : Yes (asgn r) (seeds 8998) :=
  moveClause r 8998 (sparseMask 0x70044011f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5 r) rfl
  let h1 := neg h (eq145 r) rfl
  let h2 := pos h (eq35 r) rfl
  h2 ((r.q.mono 5 0 7 h0 h1))

theorem seed8999 (r : Model) : Yes (asgn r) (seeds 8999) :=
  moveClause r 8999 (sparseMask 0x450119069d) (by decide +kernel) fun h =>
  let h0 := neg h (eq142 r) rfl
  let h1 := neg h (eq36 r) rfl
  let h2 := neg h (eq848 r) rfl
  r.q.triangle 5 0 7 h0 h1 h2

end ElevenFiveSAT
