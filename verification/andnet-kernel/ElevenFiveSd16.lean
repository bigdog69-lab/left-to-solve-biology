import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed2880 (r : Model) : Yes (asgn r) (seeds 2880) :=
  moveClause r 2880 (sparseMask 0x785078b) (by decide +kernel) fun h =>
  let h0 := neg h (eq967 r) rfl
  let h1 := neg h (eq964 r) rfl
  h0.2.2 h1

theorem seed2881 (r : Model) : Yes (asgn r) (seeds 2881) :=
  moveClause r 2881 (sparseMask 0x7860788078a078c) (by decide +kernel) fun h =>
  let h0 := pos h (eq967 r) rfl
  let h1 := pos h (eq966 r) rfl
  let h2 := pos h (eq965 r) rfl
  let h3 := pos h (eq964 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed2882 (r : Model) : Yes (asgn r) (seeds 2882) :=
  moveClause r 2882 (sparseMask 0x6f1078c) (by decide +kernel) fun h =>
  let h0 := neg h (eq890 r) rfl
  let h1 := pos h (eq967 r) rfl
  h1 ⟨(fun x : q966 r => r.q.forward 6 8 10 h0 x.1 (swap r 8 10 x.2)),(fun x : q965 r => r.q.forward 6 8 9 h0 x.1 (swap r 8 9 x.2)),(fun x : q964 r => r.q.forward 6 8 7 h0 x.1 x.2)⟩

theorem seed2883 (r : Model) : Yes (asgn r) (seeds 2883) :=
  moveClause r 2883 (sparseMask 0x1a4078d) (by decide +kernel) fun h =>
  let h0 := neg h (eq968 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.1

theorem seed2884 (r : Model) : Yes (asgn r) (seeds 2884) :=
  moveClause r 2884 (sparseMask 0x6fa078d) (by decide +kernel) fun h =>
  let h0 := neg h (eq968 r) rfl
  let h1 := pos h (eq894 r) rfl
  h1 h0.2

theorem seed2885 (r : Model) : Yes (asgn r) (seeds 2885) :=
  moveClause r 2885 (sparseMask 0x1a306f9078e) (by decide +kernel) fun h =>
  let h0 := pos h (eq968 r) rfl
  let h1 := neg h (eq211 r) rfl
  let h2 := neg h (eq894 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2886 (r : Model) : Yes (asgn r) (seeds 2886) :=
  moveClause r 2886 (sparseMask 0x1a8078f) (by decide +kernel) fun h =>
  let h0 := neg h (eq969 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.1

theorem seed2887 (r : Model) : Yes (asgn r) (seeds 2887) :=
  moveClause r 2887 (sparseMask 0x700078f) (by decide +kernel) fun h =>
  let h0 := neg h (eq969 r) rfl
  let h1 := pos h (eq897 r) rfl
  h1 h0.2

theorem seed2888 (r : Model) : Yes (asgn r) (seeds 2888) :=
  moveClause r 2888 (sparseMask 0x1a706ff0790) (by decide +kernel) fun h =>
  let h0 := pos h (eq969 r) rfl
  let h1 := neg h (eq213 r) rfl
  let h2 := neg h (eq897 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2889 (r : Model) : Yes (asgn r) (seeds 2889) :=
  moveClause r 2889 (sparseMask 0x78f0791) (by decide +kernel) fun h =>
  let h0 := neg h (eq970 r) rfl
  let h1 := neg h (eq969 r) rfl
  h0.1 h1

theorem seed2890 (r : Model) : Yes (asgn r) (seeds 2890) :=
  moveClause r 2890 (sparseMask 0x78d0791) (by decide +kernel) fun h =>
  let h0 := neg h (eq970 r) rfl
  let h1 := neg h (eq968 r) rfl
  h0.2 h1

theorem seed2891 (r : Model) : Yes (asgn r) (seeds 2891) :=
  moveClause r 2891 (sparseMask 0x78e07900792) (by decide +kernel) fun h =>
  let h0 := pos h (eq970 r) rfl
  let h1 := pos h (eq969 r) rfl
  let h2 := pos h (eq968 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2892 (r : Model) : Yes (asgn r) (seeds 2892) :=
  moveClause r 2892 (sparseMask 0x6f10792) (by decide +kernel) fun h =>
  let h0 := neg h (eq890 r) rfl
  let h1 := pos h (eq970 r) rfl
  h1 ⟨(fun x : q969 r => r.q.back 6 8 10 h0 x.1 ⟨(swap r 6 10 x.2.2),x.2.1⟩),(fun x : q968 r => r.q.back 6 8 9 h0 x.1 ⟨(swap r 6 9 x.2.2),x.2.1⟩)⟩

theorem seed2893 (r : Model) : Yes (asgn r) (seeds 2893) :=
  moveClause r 2893 (sparseMask 0x15406f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq893 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 ((r.q.sub 6 9 h0))

theorem seed2894 (r : Model) : Yes (asgn r) (seeds 2894) :=
  moveClause r 2894 (sparseMask 0x6f70793) (by decide +kernel) fun h =>
  let h0 := neg h (eq893 r) rfl
  let h1 := neg h (eq971 r) rfl
  r.q.asymm 6 9 h0 h1

theorem seed2895 (r : Model) : Yes (asgn r) (seeds 2895) :=
  moveClause r 2895 (sparseMask 0x15e0795) (by decide +kernel) fun h =>
  let h0 := neg h (eq972 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.1

theorem seed2896 (r : Model) : Yes (asgn r) (seeds 2896) :=
  moveClause r 2896 (sparseMask 0x17a0795) (by decide +kernel) fun h =>
  let h0 := neg h (eq972 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2

theorem seed2897 (r : Model) : Yes (asgn r) (seeds 2897) :=
  moveClause r 2897 (sparseMask 0x15d01790796) (by decide +kernel) fun h =>
  let h0 := pos h (eq972 r) rfl
  let h1 := neg h (eq176 r) rfl
  let h2 := neg h (eq190 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2898 (r : Model) : Yes (asgn r) (seeds 2898) :=
  moveClause r 2898 (sparseMask 0x1620797) (by decide +kernel) fun h =>
  let h0 := neg h (eq973 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.1

theorem seed2899 (r : Model) : Yes (asgn r) (seeds 2899) :=
  moveClause r 2899 (sparseMask 0x19a0797) (by decide +kernel) fun h =>
  let h0 := neg h (eq973 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2

theorem seed2900 (r : Model) : Yes (asgn r) (seeds 2900) :=
  moveClause r 2900 (sparseMask 0x16101990798) (by decide +kernel) fun h =>
  let h0 := pos h (eq973 r) rfl
  let h1 := neg h (eq178 r) rfl
  let h2 := neg h (eq206 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2901 (r : Model) : Yes (asgn r) (seeds 2901) :=
  moveClause r 2901 (sparseMask 0x16a0799) (by decide +kernel) fun h =>
  let h0 := neg h (eq974 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.1

theorem seed2902 (r : Model) : Yes (asgn r) (seeds 2902) :=
  moveClause r 2902 (sparseMask 0x1b80799) (by decide +kernel) fun h =>
  let h0 := neg h (eq974 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2

theorem seed2903 (r : Model) : Yes (asgn r) (seeds 2903) :=
  moveClause r 2903 (sparseMask 0x16901b7079a) (by decide +kernel) fun h =>
  let h0 := pos h (eq974 r) rfl
  let h1 := neg h (eq182 r) rfl
  let h2 := neg h (eq221 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2904 (r : Model) : Yes (asgn r) (seeds 2904) :=
  moveClause r 2904 (sparseMask 0x799079b) (by decide +kernel) fun h =>
  let h0 := neg h (eq975 r) rfl
  let h1 := neg h (eq974 r) rfl
  h0.1 h1

theorem seed2905 (r : Model) : Yes (asgn r) (seeds 2905) :=
  moveClause r 2905 (sparseMask 0x797079b) (by decide +kernel) fun h =>
  let h0 := neg h (eq975 r) rfl
  let h1 := neg h (eq973 r) rfl
  h0.2.1 h1

theorem seed2906 (r : Model) : Yes (asgn r) (seeds 2906) :=
  moveClause r 2906 (sparseMask 0x795079b) (by decide +kernel) fun h =>
  let h0 := neg h (eq975 r) rfl
  let h1 := neg h (eq972 r) rfl
  h0.2.2 h1

theorem seed2907 (r : Model) : Yes (asgn r) (seeds 2907) :=
  moveClause r 2907 (sparseMask 0x7960798079a079c) (by decide +kernel) fun h =>
  let h0 := pos h (eq975 r) rfl
  let h1 := pos h (eq974 r) rfl
  let h2 := pos h (eq973 r) rfl
  let h3 := pos h (eq972 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed2908 (r : Model) : Yes (asgn r) (seeds 2908) :=
  moveClause r 2908 (sparseMask 0x6f7079c) (by decide +kernel) fun h =>
  let h0 := neg h (eq893 r) rfl
  let h1 := pos h (eq975 r) rfl
  h1 ⟨(fun x : q974 r => r.q.forward 6 9 10 h0 x.1 (swap r 9 10 x.2)),(fun x : q973 r => r.q.forward 6 9 8 h0 x.1 x.2),(fun x : q972 r => r.q.forward 6 9 7 h0 x.1 x.2)⟩

theorem seed2909 (r : Model) : Yes (asgn r) (seeds 2909) :=
  moveClause r 2909 (sparseMask 0x1be079d) (by decide +kernel) fun h =>
  let h0 := neg h (eq976 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.1

theorem seed2910 (r : Model) : Yes (asgn r) (seeds 2910) :=
  moveClause r 2910 (sparseMask 0x700079d) (by decide +kernel) fun h =>
  let h0 := neg h (eq976 r) rfl
  let h1 := pos h (eq897 r) rfl
  h1 h0.2

theorem seed2911 (r : Model) : Yes (asgn r) (seeds 2911) :=
  moveClause r 2911 (sparseMask 0x1bd06ff079e) (by decide +kernel) fun h =>
  let h0 := pos h (eq976 r) rfl
  let h1 := neg h (eq224 r) rfl
  let h2 := neg h (eq897 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2912 (r : Model) : Yes (asgn r) (seeds 2912) :=
  moveClause r 2912 (sparseMask 0x6f7079d) (by decide +kernel) fun h =>
  let h0 := neg h (eq893 r) rfl
  let h1 := neg h (eq976 r) rfl
  (fun x : q976 r => r.q.back 6 9 10 h0 x.1 ⟨(swap r 6 10 x.2.2),x.2.1⟩) h1

theorem seed2913 (r : Model) : Yes (asgn r) (seeds 2913) :=
  moveClause r 2913 (sparseMask 0x15806fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq896 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 ((r.q.sub 6 10 h0))

theorem seed2914 (r : Model) : Yes (asgn r) (seeds 2914) :=
  moveClause r 2914 (sparseMask 0x6fd079f) (by decide +kernel) fun h =>
  let h0 := neg h (eq896 r) rfl
  let h1 := neg h (eq977 r) rfl
  r.q.asymm 6 10 h0 h1

theorem seed2915 (r : Model) : Yes (asgn r) (seeds 2915) :=
  moveClause r 2915 (sparseMask 0x15e07a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq978 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.1

theorem seed2916 (r : Model) : Yes (asgn r) (seeds 2916) :=
  moveClause r 2916 (sparseMask 0x17e07a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq978 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2

theorem seed2917 (r : Model) : Yes (asgn r) (seeds 2917) :=
  moveClause r 2917 (sparseMask 0x15d017d07a2) (by decide +kernel) fun h =>
  let h0 := pos h (eq978 r) rfl
  let h1 := neg h (eq176 r) rfl
  let h2 := neg h (eq192 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2918 (r : Model) : Yes (asgn r) (seeds 2918) :=
  moveClause r 2918 (sparseMask 0x16207a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq979 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.1

theorem seed2919 (r : Model) : Yes (asgn r) (seeds 2919) :=
  moveClause r 2919 (sparseMask 0x19e07a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq979 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2

theorem seed2920 (r : Model) : Yes (asgn r) (seeds 2920) :=
  moveClause r 2920 (sparseMask 0x161019d07a4) (by decide +kernel) fun h =>
  let h0 := pos h (eq979 r) rfl
  let h1 := neg h (eq178 r) rfl
  let h2 := neg h (eq208 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2921 (r : Model) : Yes (asgn r) (seeds 2921) :=
  moveClause r 2921 (sparseMask 0x16607a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq980 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.1

theorem seed2922 (r : Model) : Yes (asgn r) (seeds 2922) :=
  moveClause r 2922 (sparseMask 0x1b807a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq980 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2

theorem seed2923 (r : Model) : Yes (asgn r) (seeds 2923) :=
  moveClause r 2923 (sparseMask 0x16501b707a6) (by decide +kernel) fun h =>
  let h0 := pos h (eq980 r) rfl
  let h1 := neg h (eq180 r) rfl
  let h2 := neg h (eq221 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2924 (r : Model) : Yes (asgn r) (seeds 2924) :=
  moveClause r 2924 (sparseMask 0x7a507a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq981 r) rfl
  let h1 := neg h (eq980 r) rfl
  h0.1 h1

theorem seed2925 (r : Model) : Yes (asgn r) (seeds 2925) :=
  moveClause r 2925 (sparseMask 0x7a307a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq981 r) rfl
  let h1 := neg h (eq979 r) rfl
  h0.2.1 h1

theorem seed2926 (r : Model) : Yes (asgn r) (seeds 2926) :=
  moveClause r 2926 (sparseMask 0x7a107a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq981 r) rfl
  let h1 := neg h (eq978 r) rfl
  h0.2.2 h1

theorem seed2927 (r : Model) : Yes (asgn r) (seeds 2927) :=
  moveClause r 2927 (sparseMask 0x7a207a407a607a8) (by decide +kernel) fun h =>
  let h0 := pos h (eq981 r) rfl
  let h1 := pos h (eq980 r) rfl
  let h2 := pos h (eq979 r) rfl
  let h3 := pos h (eq978 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed2928 (r : Model) : Yes (asgn r) (seeds 2928) :=
  moveClause r 2928 (sparseMask 0x6fd07a8) (by decide +kernel) fun h =>
  let h0 := neg h (eq896 r) rfl
  let h1 := pos h (eq981 r) rfl
  h1 ⟨(fun x : q980 r => r.q.forward 6 10 9 h0 x.1 x.2),(fun x : q979 r => r.q.forward 6 10 8 h0 x.1 x.2),(fun x : q978 r => r.q.forward 6 10 7 h0 x.1 x.2)⟩

theorem seed2929 (r : Model) : Yes (asgn r) (seeds 2929) :=
  moveClause r 2929 (sparseMask 0x44016f) (by decide +kernel) fun h =>
  let h0 := neg h (eq185 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 (swap r 7 0 (r.q.sub 7 0 h0))

theorem seed2930 (r : Model) : Yes (asgn r) (seeds 2930) :=
  moveClause r 2930 (sparseMask 0x45016f) (by decide +kernel) fun h =>
  let h0 := neg h (eq185 r) rfl
  let h1 := neg h (eq36 r) rfl
  r.q.asymm 7 0 h0 h1

theorem seed2931 (r : Model) : Yes (asgn r) (seeds 2931) :=
  moveClause r 2931 0x40000000000040000 (by decide +kernel) fun h =>
  let h0 := neg h (eq11 r) rfl
  let h1 := neg h (eq35 r) rfl
  r.q.gap 7 0 h0 (swap r 0 7 h1)

theorem seed2932 (r : Model) : Yes (asgn r) (seeds 2932) :=
  moveClause r 2932 (sparseMask 0x4e07a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq982 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.1

theorem seed2933 (r : Model) : Yes (asgn r) (seeds 2933) :=
  moveClause r 2933 (sparseMask 0x18407a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq982 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2

theorem seed2934 (r : Model) : Yes (asgn r) (seeds 2934) :=
  moveClause r 2934 (sparseMask 0x4d018307aa) (by decide +kernel) fun h =>
  let h0 := pos h (eq982 r) rfl
  let h1 := neg h (eq40 r) rfl
  let h2 := neg h (eq195 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2935 (r : Model) : Yes (asgn r) (seeds 2935) :=
  moveClause r 2935 (sparseMask 0x5807ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq983 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.1

theorem seed2936 (r : Model) : Yes (asgn r) (seeds 2936) :=
  moveClause r 2936 (sparseMask 0x18807ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq983 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2

theorem seed2937 (r : Model) : Yes (asgn r) (seeds 2937) :=
  moveClause r 2937 (sparseMask 0x57018707ac) (by decide +kernel) fun h =>
  let h0 := pos h (eq983 r) rfl
  let h1 := neg h (eq45 r) rfl
  let h2 := neg h (eq197 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2938 (r : Model) : Yes (asgn r) (seeds 2938) :=
  moveClause r 2938 (sparseMask 0x6207ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq984 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.1

theorem seed2939 (r : Model) : Yes (asgn r) (seeds 2939) :=
  moveClause r 2939 (sparseMask 0x18c07ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq984 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2

theorem seed2940 (r : Model) : Yes (asgn r) (seeds 2940) :=
  moveClause r 2940 (sparseMask 0x7ab07af) (by decide +kernel) fun h =>
  let h0 := neg h (eq985 r) rfl
  let h1 := neg h (eq983 r) rfl
  h0.2.1 h1

theorem seed2941 (r : Model) : Yes (asgn r) (seeds 2941) :=
  moveClause r 2941 (sparseMask 0x7a907af) (by decide +kernel) fun h =>
  let h0 := neg h (eq985 r) rfl
  let h1 := neg h (eq982 r) rfl
  h0.2.2 h1

theorem seed2942 (r : Model) : Yes (asgn r) (seeds 2942) :=
  moveClause r 2942 (sparseMask 0x7aa07ac07ae07b0) (by decide +kernel) fun h =>
  let h0 := pos h (eq985 r) rfl
  let h1 := pos h (eq984 r) rfl
  let h2 := pos h (eq983 r) rfl
  let h3 := pos h (eq982 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed2943 (r : Model) : Yes (asgn r) (seeds 2943) :=
  moveClause r 2943 (sparseMask 0x16f07b0) (by decide +kernel) fun h =>
  let h0 := neg h (eq185 r) rfl
  let h1 := pos h (eq985 r) rfl
  h1 ⟨(fun x : q984 r => r.q.forward 7 0 10 h0 x.2 (swap r 0 10 x.1)),(fun x : q983 r => r.q.forward 7 0 9 h0 x.2 (swap r 0 9 x.1)),(fun x : q982 r => r.q.forward 7 0 8 h0 x.2 (swap r 0 8 x.1))⟩

theorem seed2944 (r : Model) : Yes (asgn r) (seeds 2944) :=
  moveClause r 2944 (sparseMask 0x69d07b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq986 r) rfl
  let h1 := neg h (eq848 r) rfl
  h0.1 h1

theorem seed2945 (r : Model) : Yes (asgn r) (seeds 2945) :=
  moveClause r 2945 (sparseMask 0x12007b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq986 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2

theorem seed2946 (r : Model) : Yes (asgn r) (seeds 2946) :=
  moveClause r 2946 (sparseMask 0x11f069e07b2) (by decide +kernel) fun h =>
  let h0 := pos h (eq986 r) rfl
  let h1 := pos h (eq848 r) rfl
  let h2 := neg h (eq145 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2947 (r : Model) : Yes (asgn r) (seeds 2947) :=
  moveClause r 2947 (sparseMask 0x807b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq987 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.1

theorem seed2948 (r : Model) : Yes (asgn r) (seeds 2948) :=
  moveClause r 2948 (sparseMask 0x77107b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq988 r) rfl
  let h1 := neg h (eq954 r) rfl
  h0.1 h1

theorem seed2949 (r : Model) : Yes (asgn r) (seeds 2949) :=
  moveClause r 2949 (sparseMask 0x14c07b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq988 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2

theorem seed2950 (r : Model) : Yes (asgn r) (seeds 2950) :=
  moveClause r 2950 (sparseMask 0x14b077207b6) (by decide +kernel) fun h =>
  let h0 := pos h (eq988 r) rfl
  let h1 := pos h (eq954 r) rfl
  let h2 := neg h (eq167 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2951 (r : Model) : Yes (asgn r) (seeds 2951) :=
  moveClause r 2951 (sparseMask 0xe07b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq989 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.1

theorem seed2952 (r : Model) : Yes (asgn r) (seeds 2952) :=
  moveClause r 2952 (sparseMask 0x7b607b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq989 r) rfl
  let h1 := pos h (eq988 r) rfl
  h1 h0.2

theorem seed2953 (r : Model) : Yes (asgn r) (seeds 2953) :=
  moveClause r 2953 (sparseMask 0x7b907bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq991 r) rfl
  let h1 := neg h (eq990 r) rfl
  h0.1 h1

theorem seed2954 (r : Model) : Yes (asgn r) (seeds 2954) :=
  moveClause r 2954 (sparseMask 0x17607bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq991 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2

theorem seed2955 (r : Model) : Yes (asgn r) (seeds 2955) :=
  moveClause r 2955 (sparseMask 0x17507ba07bc) (by decide +kernel) fun h =>
  let h0 := pos h (eq991 r) rfl
  let h1 := pos h (eq990 r) rfl
  let h2 := neg h (eq188 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2956 (r : Model) : Yes (asgn r) (seeds 2956) :=
  moveClause r 2956 (sparseMask 0x1a07bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq992 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.1

theorem seed2957 (r : Model) : Yes (asgn r) (seeds 2957) :=
  moveClause r 2957 (sparseMask 0x7bc07bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq992 r) rfl
  let h1 := pos h (eq991 r) rfl
  h1 h0.2

theorem seed2958 (r : Model) : Yes (asgn r) (seeds 2958) :=
  moveClause r 2958 (sparseMask 0x1907bb07be) (by decide +kernel) fun h =>
  let h0 := pos h (eq992 r) rfl
  let h1 := neg h (eq14 r) rfl
  let h2 := neg h (eq991 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2959 (r : Model) : Yes (asgn r) (seeds 2959) :=
  moveClause r 2959 (sparseMask 0x7bf07c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq994 r) rfl
  let h1 := neg h (eq993 r) rfl
  h0.1 h1

theorem seed2960 (r : Model) : Yes (asgn r) (seeds 2960) :=
  moveClause r 2960 (sparseMask 0x17a07c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq994 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2

theorem seed2961 (r : Model) : Yes (asgn r) (seeds 2961) :=
  moveClause r 2961 (sparseMask 0x17907c007c2) (by decide +kernel) fun h =>
  let h0 := pos h (eq994 r) rfl
  let h1 := pos h (eq993 r) rfl
  let h2 := neg h (eq190 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2962 (r : Model) : Yes (asgn r) (seeds 2962) :=
  moveClause r 2962 (sparseMask 0x2007c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq995 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.1

theorem seed2963 (r : Model) : Yes (asgn r) (seeds 2963) :=
  moveClause r 2963 (sparseMask 0x7c207c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq995 r) rfl
  let h1 := pos h (eq994 r) rfl
  h1 h0.2

theorem seed2964 (r : Model) : Yes (asgn r) (seeds 2964) :=
  moveClause r 2964 (sparseMask 0x1f07c107c4) (by decide +kernel) fun h =>
  let h0 := pos h (eq995 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq994 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2965 (r : Model) : Yes (asgn r) (seeds 2965) :=
  moveClause r 2965 (sparseMask 0x7c507c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq997 r) rfl
  let h1 := neg h (eq996 r) rfl
  h0.1 h1

theorem seed2966 (r : Model) : Yes (asgn r) (seeds 2966) :=
  moveClause r 2966 (sparseMask 0x17e07c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq997 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2

theorem seed2967 (r : Model) : Yes (asgn r) (seeds 2967) :=
  moveClause r 2967 (sparseMask 0x17d07c607c8) (by decide +kernel) fun h =>
  let h0 := pos h (eq997 r) rfl
  let h1 := pos h (eq996 r) rfl
  let h2 := neg h (eq192 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2968 (r : Model) : Yes (asgn r) (seeds 2968) :=
  moveClause r 2968 (sparseMask 0x2607c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq998 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.1

theorem seed2969 (r : Model) : Yes (asgn r) (seeds 2969) :=
  moveClause r 2969 (sparseMask 0x7c807c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq998 r) rfl
  let h1 := pos h (eq997 r) rfl
  h1 h0.2

theorem seed2970 (r : Model) : Yes (asgn r) (seeds 2970) :=
  moveClause r 2970 (sparseMask 0x2507c707ca) (by decide +kernel) fun h =>
  let h0 := pos h (eq998 r) rfl
  let h1 := neg h (eq20 r) rfl
  let h2 := neg h (eq997 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2971 (r : Model) : Yes (asgn r) (seeds 2971) :=
  moveClause r 2971 (sparseMask 0x7c907cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq999 r) rfl
  let h1 := neg h (eq998 r) rfl
  h0.1 h1

theorem seed2972 (r : Model) : Yes (asgn r) (seeds 2972) :=
  moveClause r 2972 (sparseMask 0x7c307cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq999 r) rfl
  let h1 := neg h (eq995 r) rfl
  h0.2.1 h1

theorem seed2973 (r : Model) : Yes (asgn r) (seeds 2973) :=
  moveClause r 2973 (sparseMask 0x7bd07cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq999 r) rfl
  let h1 := neg h (eq992 r) rfl
  h0.2.2.1 h1

theorem seed2974 (r : Model) : Yes (asgn r) (seeds 2974) :=
  moveClause r 2974 (sparseMask 0x7b407b807be07c407ca07cc) (by decide +kernel) fun h =>
  let h0 := pos h (eq999 r) rfl
  let h1 := pos h (eq998 r) rfl
  let h2 := pos h (eq995 r) rfl
  let h3 := pos h (eq992 r) rfl
  let h4 := pos h (eq989 r) rfl
  let h5 := pos h (eq987 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed2975 (r : Model) : Yes (asgn r) (seeds 2975) :=
  moveClause r 2975 (sparseMask 0x16f07cc) (by decide +kernel) fun h =>
  let h0 := neg h (eq185 r) rfl
  let h1 := pos h (eq999 r) rfl
  h1 ⟨(fun x : q998 r => r.q.back 7 0 10 h0 x.1 ⟨(swap r 7 10 x.2.2),x.2.1⟩),(fun x : q995 r => r.q.back 7 0 9 h0 x.1 ⟨(swap r 7 9 x.2.2),x.2.1⟩),(fun x : q992 r => r.q.back 7 0 8 h0 x.1 ⟨(swap r 7 8 x.2.2),x.2.1⟩),(fun x : q989 r => r.q.back 7 0 6 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q987 r => r.q.back 7 0 5 h0 x.1 ⟨x.2.2,x.2.1⟩)⟩

theorem seed2976 (r : Model) : Yes (asgn r) (seeds 2976) :=
  moveClause r 2976 (sparseMask 0x16029b) (by decide +kernel) fun h =>
  let h0 := neg h (eq335 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 (swap r 7 1 (r.q.sub 7 1 h0))

theorem seed2977 (r : Model) : Yes (asgn r) (seeds 2977) :=
  moveClause r 2977 (sparseMask 0x1e9029b) (by decide +kernel) fun h =>
  let h0 := neg h (eq335 r) rfl
  let h1 := neg h (eq246 r) rfl
  r.q.asymm 7 1 h0 h1

theorem seed2978 (r : Model) : Yes (asgn r) (seeds 2978) :=
  moveClause r 2978 0x10000000000100000 (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq12 r) rfl
  r.q.gap 7 1 h0 (swap r 1 7 h1)

theorem seed2979 (r : Model) : Yes (asgn r) (seeds 2979) :=
  moveClause r 2979 (sparseMask 0x1c07cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1000 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.1

theorem seed2980 (r : Model) : Yes (asgn r) (seeds 2980) :=
  moveClause r 2980 (sparseMask 0x18407cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1000 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2

theorem seed2981 (r : Model) : Yes (asgn r) (seeds 2981) :=
  moveClause r 2981 (sparseMask 0x1b018307ce) (by decide +kernel) fun h =>
  let h0 := pos h (eq1000 r) rfl
  let h1 := neg h (eq15 r) rfl
  let h2 := neg h (eq195 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2982 (r : Model) : Yes (asgn r) (seeds 2982) :=
  moveClause r 2982 (sparseMask 0x2207cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1001 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.1

theorem seed2983 (r : Model) : Yes (asgn r) (seeds 2983) :=
  moveClause r 2983 (sparseMask 0x18807cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1001 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2

theorem seed2984 (r : Model) : Yes (asgn r) (seeds 2984) :=
  moveClause r 2984 (sparseMask 0x21018707d0) (by decide +kernel) fun h =>
  let h0 := pos h (eq1001 r) rfl
  let h1 := neg h (eq18 r) rfl
  let h2 := neg h (eq197 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2985 (r : Model) : Yes (asgn r) (seeds 2985) :=
  moveClause r 2985 (sparseMask 0x2807d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1002 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.1

theorem seed2986 (r : Model) : Yes (asgn r) (seeds 2986) :=
  moveClause r 2986 (sparseMask 0x18c07d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1002 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2

theorem seed2987 (r : Model) : Yes (asgn r) (seeds 2987) :=
  moveClause r 2987 (sparseMask 0x27018b07d2) (by decide +kernel) fun h =>
  let h0 := pos h (eq1002 r) rfl
  let h1 := neg h (eq21 r) rfl
  let h2 := neg h (eq199 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2988 (r : Model) : Yes (asgn r) (seeds 2988) :=
  moveClause r 2988 (sparseMask 0x7d107d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1003 r) rfl
  let h1 := neg h (eq1002 r) rfl
  h0.1 h1

theorem seed2989 (r : Model) : Yes (asgn r) (seeds 2989) :=
  moveClause r 2989 (sparseMask 0x7cf07d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1003 r) rfl
  let h1 := neg h (eq1001 r) rfl
  h0.2.1 h1

theorem seed2990 (r : Model) : Yes (asgn r) (seeds 2990) :=
  moveClause r 2990 (sparseMask 0x7cd07d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1003 r) rfl
  let h1 := neg h (eq1000 r) rfl
  h0.2.2 h1

theorem seed2991 (r : Model) : Yes (asgn r) (seeds 2991) :=
  moveClause r 2991 (sparseMask 0x7ce07d007d207d4) (by decide +kernel) fun h =>
  let h0 := pos h (eq1003 r) rfl
  let h1 := pos h (eq1002 r) rfl
  let h2 := pos h (eq1001 r) rfl
  let h3 := pos h (eq1000 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed2992 (r : Model) : Yes (asgn r) (seeds 2992) :=
  moveClause r 2992 (sparseMask 0x29b07d4) (by decide +kernel) fun h =>
  let h0 := neg h (eq335 r) rfl
  let h1 := pos h (eq1003 r) rfl
  h1 ⟨(fun x : q1002 r => r.q.forward 7 1 10 h0 x.2 (swap r 1 10 x.1)),(fun x : q1001 r => r.q.forward 7 1 9 h0 x.2 (swap r 1 9 x.1)),(fun x : q1000 r => r.q.forward 7 1 8 h0 x.2 (swap r 1 8 x.1))⟩

theorem seed2993 (r : Model) : Yes (asgn r) (seeds 2993) :=
  moveClause r 2993 (sparseMask 0x2e07d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1004 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.1

theorem seed2994 (r : Model) : Yes (asgn r) (seeds 2994) :=
  moveClause r 2994 (sparseMask 0x7b207d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1004 r) rfl
  let h1 := pos h (eq986 r) rfl
  h1 h0.2

theorem seed2995 (r : Model) : Yes (asgn r) (seeds 2995) :=
  moveClause r 2995 (sparseMask 0x2d07b107d6) (by decide +kernel) fun h =>
  let h0 := pos h (eq1004 r) rfl
  let h1 := neg h (eq24 r) rfl
  let h2 := neg h (eq986 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2996 (r : Model) : Yes (asgn r) (seeds 2996) :=
  moveClause r 2996 (sparseMask 0x3807d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1005 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.1

theorem seed2997 (r : Model) : Yes (asgn r) (seeds 2997) :=
  moveClause r 2997 (sparseMask 0x7b607d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1005 r) rfl
  let h1 := pos h (eq988 r) rfl
  h1 h0.2

theorem seed2998 (r : Model) : Yes (asgn r) (seeds 2998) :=
  moveClause r 2998 (sparseMask 0x3707b507d8) (by decide +kernel) fun h =>
  let h0 := pos h (eq1005 r) rfl
  let h1 := neg h (eq29 r) rfl
  let h2 := neg h (eq988 r) rfl
  h0 ⟨h1,h2⟩

theorem seed2999 (r : Model) : Yes (asgn r) (seeds 2999) :=
  moveClause r 2999 (sparseMask 0x4c07d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1006 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.1

theorem seed3000 (r : Model) : Yes (asgn r) (seeds 3000) :=
  moveClause r 3000 (sparseMask 0x7bc07d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1006 r) rfl
  let h1 := pos h (eq991 r) rfl
  h1 h0.2

theorem seed3001 (r : Model) : Yes (asgn r) (seeds 3001) :=
  moveClause r 3001 (sparseMask 0x4b07bb07da) (by decide +kernel) fun h =>
  let h0 := pos h (eq1006 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq991 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3002 (r : Model) : Yes (asgn r) (seeds 3002) :=
  moveClause r 3002 (sparseMask 0x5607db) (by decide +kernel) fun h =>
  let h0 := neg h (eq1007 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.1

theorem seed3003 (r : Model) : Yes (asgn r) (seeds 3003) :=
  moveClause r 3003 (sparseMask 0x7c207db) (by decide +kernel) fun h =>
  let h0 := neg h (eq1007 r) rfl
  let h1 := pos h (eq994 r) rfl
  h1 h0.2

theorem seed3004 (r : Model) : Yes (asgn r) (seeds 3004) :=
  moveClause r 3004 (sparseMask 0x5507c107dc) (by decide +kernel) fun h =>
  let h0 := pos h (eq1007 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq994 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3005 (r : Model) : Yes (asgn r) (seeds 3005) :=
  moveClause r 3005 (sparseMask 0x6007dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1008 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.1

theorem seed3006 (r : Model) : Yes (asgn r) (seeds 3006) :=
  moveClause r 3006 (sparseMask 0x7c807dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1008 r) rfl
  let h1 := pos h (eq997 r) rfl
  h1 h0.2

theorem seed3007 (r : Model) : Yes (asgn r) (seeds 3007) :=
  moveClause r 3007 (sparseMask 0x5f07c707de) (by decide +kernel) fun h =>
  let h0 := pos h (eq1008 r) rfl
  let h1 := neg h (eq49 r) rfl
  let h2 := neg h (eq997 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3008 (r : Model) : Yes (asgn r) (seeds 3008) :=
  moveClause r 3008 (sparseMask 0x7dd07df) (by decide +kernel) fun h =>
  let h0 := neg h (eq1009 r) rfl
  let h1 := neg h (eq1008 r) rfl
  h0.1 h1

theorem seed3009 (r : Model) : Yes (asgn r) (seeds 3009) :=
  moveClause r 3009 (sparseMask 0x7db07df) (by decide +kernel) fun h =>
  let h0 := neg h (eq1009 r) rfl
  let h1 := neg h (eq1007 r) rfl
  h0.2.1 h1

theorem seed3010 (r : Model) : Yes (asgn r) (seeds 3010) :=
  moveClause r 3010 (sparseMask 0x7d907df) (by decide +kernel) fun h =>
  let h0 := neg h (eq1009 r) rfl
  let h1 := neg h (eq1006 r) rfl
  h0.2.2.1 h1

theorem seed3011 (r : Model) : Yes (asgn r) (seeds 3011) :=
  moveClause r 3011 (sparseMask 0x7d707df) (by decide +kernel) fun h =>
  let h0 := neg h (eq1009 r) rfl
  let h1 := neg h (eq1005 r) rfl
  h0.2.2.2.1 h1

theorem seed3012 (r : Model) : Yes (asgn r) (seeds 3012) :=
  moveClause r 3012 (sparseMask 0x7d507df) (by decide +kernel) fun h =>
  let h0 := neg h (eq1009 r) rfl
  let h1 := neg h (eq1004 r) rfl
  h0.2.2.2.2 h1

theorem seed3013 (r : Model) : Yes (asgn r) (seeds 3013) :=
  moveClause r 3013 (sparseMask 0x7d607d807da07dc07de07e0) (by decide +kernel) fun h =>
  let h0 := pos h (eq1009 r) rfl
  let h1 := pos h (eq1008 r) rfl
  let h2 := pos h (eq1007 r) rfl
  let h3 := pos h (eq1006 r) rfl
  let h4 := pos h (eq1005 r) rfl
  let h5 := pos h (eq1004 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed3014 (r : Model) : Yes (asgn r) (seeds 3014) :=
  moveClause r 3014 (sparseMask 0x29b07e0) (by decide +kernel) fun h =>
  let h0 := neg h (eq335 r) rfl
  let h1 := pos h (eq1009 r) rfl
  h1 ⟨(fun x : q1008 r => r.q.back 7 1 10 h0 x.1 ⟨(swap r 7 10 x.2.2),x.2.1⟩),(fun x : q1007 r => r.q.back 7 1 9 h0 x.1 ⟨(swap r 7 9 x.2.2),x.2.1⟩),(fun x : q1006 r => r.q.back 7 1 8 h0 x.1 ⟨(swap r 7 8 x.2.2),x.2.1⟩),(fun x : q1005 r => r.q.back 7 1 6 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1004 r => r.q.back 7 1 5 h0 x.1 ⟨x.2.2,x.2.1⟩)⟩

theorem seed3015 (r : Model) : Yes (asgn r) (seeds 3015) :=
  moveClause r 3015 (sparseMask 0x7a03a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq470 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 (swap r 7 2 (r.q.sub 7 2 h0))

theorem seed3016 (r : Model) : Yes (asgn r) (seeds 3016) :=
  moveClause r 3016 (sparseMask 0x2fd03a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq470 r) rfl
  let h1 := neg h (eq384 r) rfl
  r.q.asymm 7 2 h0 h1

theorem seed3017 (r : Model) : Yes (asgn r) (seeds 3017) :=
  moveClause r 3017 (sparseMask 0x790093) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq62 r) rfl
  r.q.gap 7 2 h0 (swap r 2 7 h1)

theorem seed3018 (r : Model) : Yes (asgn r) (seeds 3018) :=
  moveClause r 3018 (sparseMask 0x7e07e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1010 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.1

theorem seed3019 (r : Model) : Yes (asgn r) (seeds 3019) :=
  moveClause r 3019 (sparseMask 0x18407e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1010 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2

theorem seed3020 (r : Model) : Yes (asgn r) (seeds 3020) :=
  moveClause r 3020 (sparseMask 0x7d018307e2) (by decide +kernel) fun h =>
  let h0 := pos h (eq1010 r) rfl
  let h1 := neg h (eq64 r) rfl
  let h2 := neg h (eq195 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3021 (r : Model) : Yes (asgn r) (seeds 3021) :=
  moveClause r 3021 (sparseMask 0x8207e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1011 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.1

theorem seed3022 (r : Model) : Yes (asgn r) (seeds 3022) :=
  moveClause r 3022 (sparseMask 0x18807e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1011 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2

theorem seed3023 (r : Model) : Yes (asgn r) (seeds 3023) :=
  moveClause r 3023 (sparseMask 0x81018707e4) (by decide +kernel) fun h =>
  let h0 := pos h (eq1011 r) rfl
  let h1 := neg h (eq66 r) rfl
  let h2 := neg h (eq197 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3024 (r : Model) : Yes (asgn r) (seeds 3024) :=
  moveClause r 3024 (sparseMask 0x8607e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1012 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.1

theorem seed3025 (r : Model) : Yes (asgn r) (seeds 3025) :=
  moveClause r 3025 (sparseMask 0x18c07e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1012 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2

theorem seed3026 (r : Model) : Yes (asgn r) (seeds 3026) :=
  moveClause r 3026 (sparseMask 0x85018b07e6) (by decide +kernel) fun h =>
  let h0 := pos h (eq1012 r) rfl
  let h1 := neg h (eq68 r) rfl
  let h2 := neg h (eq199 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3027 (r : Model) : Yes (asgn r) (seeds 3027) :=
  moveClause r 3027 (sparseMask 0x7e507e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1013 r) rfl
  let h1 := neg h (eq1012 r) rfl
  h0.1 h1

theorem seed3028 (r : Model) : Yes (asgn r) (seeds 3028) :=
  moveClause r 3028 (sparseMask 0x7e307e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1013 r) rfl
  let h1 := neg h (eq1011 r) rfl
  h0.2.1 h1

theorem seed3029 (r : Model) : Yes (asgn r) (seeds 3029) :=
  moveClause r 3029 (sparseMask 0x7e107e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1013 r) rfl
  let h1 := neg h (eq1010 r) rfl
  h0.2.2 h1

theorem seed3030 (r : Model) : Yes (asgn r) (seeds 3030) :=
  moveClause r 3030 (sparseMask 0x7e207e407e607e8) (by decide +kernel) fun h =>
  let h0 := pos h (eq1013 r) rfl
  let h1 := pos h (eq1012 r) rfl
  let h2 := pos h (eq1011 r) rfl
  let h3 := pos h (eq1010 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed3031 (r : Model) : Yes (asgn r) (seeds 3031) :=
  moveClause r 3031 (sparseMask 0x3a907e8) (by decide +kernel) fun h =>
  let h0 := neg h (eq470 r) rfl
  let h1 := pos h (eq1013 r) rfl
  h1 ⟨(fun x : q1012 r => r.q.forward 7 2 10 h0 x.2 (swap r 2 10 x.1)),(fun x : q1011 r => r.q.forward 7 2 9 h0 x.2 (swap r 2 9 x.1)),(fun x : q1010 r => r.q.forward 7 2 8 h0 x.2 (swap r 2 8 x.1))⟩

theorem seed3032 (r : Model) : Yes (asgn r) (seeds 3032) :=
  moveClause r 3032 (sparseMask 0x8c07e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1014 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.1

theorem seed3033 (r : Model) : Yes (asgn r) (seeds 3033) :=
  moveClause r 3033 (sparseMask 0x7b207e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1014 r) rfl
  let h1 := pos h (eq986 r) rfl
  h1 h0.2

theorem seed3034 (r : Model) : Yes (asgn r) (seeds 3034) :=
  moveClause r 3034 (sparseMask 0x8b07b107ea) (by decide +kernel) fun h =>
  let h0 := pos h (eq1014 r) rfl
  let h1 := neg h (eq71 r) rfl
  let h2 := neg h (eq986 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3035 (r : Model) : Yes (asgn r) (seeds 3035) :=
  moveClause r 3035 (sparseMask 0x9007eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1015 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.1

theorem seed3036 (r : Model) : Yes (asgn r) (seeds 3036) :=
  moveClause r 3036 (sparseMask 0x7b607eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1015 r) rfl
  let h1 := pos h (eq988 r) rfl
  h1 h0.2

theorem seed3037 (r : Model) : Yes (asgn r) (seeds 3037) :=
  moveClause r 3037 (sparseMask 0x8f07b507ec) (by decide +kernel) fun h =>
  let h0 := pos h (eq1015 r) rfl
  let h1 := neg h (eq73 r) rfl
  let h2 := neg h (eq988 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3038 (r : Model) : Yes (asgn r) (seeds 3038) :=
  moveClause r 3038 (sparseMask 0x9807ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq1016 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.1

theorem seed3039 (r : Model) : Yes (asgn r) (seeds 3039) :=
  moveClause r 3039 (sparseMask 0x7bc07ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq1016 r) rfl
  let h1 := pos h (eq991 r) rfl
  h1 h0.2

theorem seed3040 (r : Model) : Yes (asgn r) (seeds 3040) :=
  moveClause r 3040 (sparseMask 0x9707bb07ee) (by decide +kernel) fun h =>
  let h0 := pos h (eq1016 r) rfl
  let h1 := neg h (eq77 r) rfl
  let h2 := neg h (eq991 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3041 (r : Model) : Yes (asgn r) (seeds 3041) :=
  moveClause r 3041 (sparseMask 0x9c07ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq1017 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.1

theorem seed3042 (r : Model) : Yes (asgn r) (seeds 3042) :=
  moveClause r 3042 (sparseMask 0x7c207ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq1017 r) rfl
  let h1 := pos h (eq994 r) rfl
  h1 h0.2

theorem seed3043 (r : Model) : Yes (asgn r) (seeds 3043) :=
  moveClause r 3043 (sparseMask 0x9b07c107f0) (by decide +kernel) fun h =>
  let h0 := pos h (eq1017 r) rfl
  let h1 := neg h (eq79 r) rfl
  let h2 := neg h (eq994 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3044 (r : Model) : Yes (asgn r) (seeds 3044) :=
  moveClause r 3044 (sparseMask 0xa007f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1018 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.1

theorem seed3045 (r : Model) : Yes (asgn r) (seeds 3045) :=
  moveClause r 3045 (sparseMask 0x7c807f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1018 r) rfl
  let h1 := pos h (eq997 r) rfl
  h1 h0.2

theorem seed3046 (r : Model) : Yes (asgn r) (seeds 3046) :=
  moveClause r 3046 (sparseMask 0x9f07c707f2) (by decide +kernel) fun h =>
  let h0 := pos h (eq1018 r) rfl
  let h1 := neg h (eq81 r) rfl
  let h2 := neg h (eq997 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3047 (r : Model) : Yes (asgn r) (seeds 3047) :=
  moveClause r 3047 (sparseMask 0x7f107f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1019 r) rfl
  let h1 := neg h (eq1018 r) rfl
  h0.1 h1

theorem seed3048 (r : Model) : Yes (asgn r) (seeds 3048) :=
  moveClause r 3048 (sparseMask 0x7ef07f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1019 r) rfl
  let h1 := neg h (eq1017 r) rfl
  h0.2.1 h1

theorem seed3049 (r : Model) : Yes (asgn r) (seeds 3049) :=
  moveClause r 3049 (sparseMask 0x7ed07f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1019 r) rfl
  let h1 := neg h (eq1016 r) rfl
  h0.2.2.1 h1

theorem seed3050 (r : Model) : Yes (asgn r) (seeds 3050) :=
  moveClause r 3050 (sparseMask 0x7eb07f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1019 r) rfl
  let h1 := neg h (eq1015 r) rfl
  h0.2.2.2.1 h1

theorem seed3051 (r : Model) : Yes (asgn r) (seeds 3051) :=
  moveClause r 3051 (sparseMask 0x7e907f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1019 r) rfl
  let h1 := neg h (eq1014 r) rfl
  h0.2.2.2.2 h1

theorem seed3052 (r : Model) : Yes (asgn r) (seeds 3052) :=
  moveClause r 3052 (sparseMask 0x7ea07ec07ee07f007f207f4) (by decide +kernel) fun h =>
  let h0 := pos h (eq1019 r) rfl
  let h1 := pos h (eq1018 r) rfl
  let h2 := pos h (eq1017 r) rfl
  let h3 := pos h (eq1016 r) rfl
  let h4 := pos h (eq1015 r) rfl
  let h5 := pos h (eq1014 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed3053 (r : Model) : Yes (asgn r) (seeds 3053) :=
  moveClause r 3053 (sparseMask 0x3a907f4) (by decide +kernel) fun h =>
  let h0 := neg h (eq470 r) rfl
  let h1 := pos h (eq1019 r) rfl
  h1 ⟨(fun x : q1018 r => r.q.back 7 2 10 h0 x.1 ⟨(swap r 7 10 x.2.2),x.2.1⟩),(fun x : q1017 r => r.q.back 7 2 9 h0 x.1 ⟨(swap r 7 9 x.2.2),x.2.1⟩),(fun x : q1016 r => r.q.back 7 2 8 h0 x.1 ⟨(swap r 7 8 x.2.2),x.2.1⟩),(fun x : q1015 r => r.q.back 7 2 6 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1014 r => r.q.back 7 2 5 h0 x.1 ⟨x.2.2,x.2.1⟩)⟩

theorem seed3054 (r : Model) : Yes (asgn r) (seeds 3054) :=
  moveClause r 3054 (sparseMask 0xb404b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq602 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 (swap r 7 3 (r.q.sub 7 3 h0))

theorem seed3055 (r : Model) : Yes (asgn r) (seeds 3055) :=
  moveClause r 3055 (sparseMask 0x40b04b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq602 r) rfl
  let h1 := neg h (eq519 r) rfl
  r.q.asymm 7 3 h0 h1

theorem seed3056 (r : Model) : Yes (asgn r) (seeds 3056) :=
  moveClause r 3056 (sparseMask 0xb300cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq91 r) rfl
  r.q.gap 7 3 h0 (swap r 3 7 h1)

theorem seed3057 (r : Model) : Yes (asgn r) (seeds 3057) :=
  moveClause r 3057 (sparseMask 0xb807f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1020 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.1

theorem seed3058 (r : Model) : Yes (asgn r) (seeds 3058) :=
  moveClause r 3058 (sparseMask 0x18407f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1020 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2

theorem seed3059 (r : Model) : Yes (asgn r) (seeds 3059) :=
  moveClause r 3059 (sparseMask 0xb7018307f6) (by decide +kernel) fun h =>
  let h0 := pos h (eq1020 r) rfl
  let h1 := neg h (eq93 r) rfl
  let h2 := neg h (eq195 r) rfl
  h0 ⟨h1,h2⟩

end ElevenFiveSAT
