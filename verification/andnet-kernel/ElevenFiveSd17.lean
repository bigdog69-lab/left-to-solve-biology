import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed3060 (r : Model) : Yes (asgn r) (seeds 3060) :=
  moveClause r 3060 (sparseMask 0xbc07f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1021 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.1

theorem seed3061 (r : Model) : Yes (asgn r) (seeds 3061) :=
  moveClause r 3061 (sparseMask 0x18807f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1021 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2

theorem seed3062 (r : Model) : Yes (asgn r) (seeds 3062) :=
  moveClause r 3062 (sparseMask 0xbb018707f8) (by decide +kernel) fun h =>
  let h0 := pos h (eq1021 r) rfl
  let h1 := neg h (eq95 r) rfl
  let h2 := neg h (eq197 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3063 (r : Model) : Yes (asgn r) (seeds 3063) :=
  moveClause r 3063 (sparseMask 0xc007f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1022 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.1

theorem seed3064 (r : Model) : Yes (asgn r) (seeds 3064) :=
  moveClause r 3064 (sparseMask 0x18c07f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1022 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2

theorem seed3065 (r : Model) : Yes (asgn r) (seeds 3065) :=
  moveClause r 3065 (sparseMask 0xbf018b07fa) (by decide +kernel) fun h =>
  let h0 := pos h (eq1022 r) rfl
  let h1 := neg h (eq97 r) rfl
  let h2 := neg h (eq199 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3066 (r : Model) : Yes (asgn r) (seeds 3066) :=
  moveClause r 3066 (sparseMask 0x7f907fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1023 r) rfl
  let h1 := neg h (eq1022 r) rfl
  h0.1 h1

theorem seed3067 (r : Model) : Yes (asgn r) (seeds 3067) :=
  moveClause r 3067 (sparseMask 0x7f707fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1023 r) rfl
  let h1 := neg h (eq1021 r) rfl
  h0.2.1 h1

theorem seed3068 (r : Model) : Yes (asgn r) (seeds 3068) :=
  moveClause r 3068 (sparseMask 0x7f507fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1023 r) rfl
  let h1 := neg h (eq1020 r) rfl
  h0.2.2 h1

theorem seed3069 (r : Model) : Yes (asgn r) (seeds 3069) :=
  moveClause r 3069 (sparseMask 0x7f607f807fa07fc) (by decide +kernel) fun h =>
  let h0 := pos h (eq1023 r) rfl
  let h1 := pos h (eq1022 r) rfl
  let h2 := pos h (eq1021 r) rfl
  let h3 := pos h (eq1020 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed3070 (r : Model) : Yes (asgn r) (seeds 3070) :=
  moveClause r 3070 (sparseMask 0x4b107fc) (by decide +kernel) fun h =>
  let h0 := neg h (eq602 r) rfl
  let h1 := pos h (eq1023 r) rfl
  h1 ⟨(fun x : q1022 r => r.q.forward 7 3 10 h0 x.2 (swap r 3 10 x.1)),(fun x : q1021 r => r.q.forward 7 3 9 h0 x.2 (swap r 3 9 x.1)),(fun x : q1020 r => r.q.forward 7 3 8 h0 x.2 (swap r 3 8 x.1))⟩

theorem seed3071 (r : Model) : Yes (asgn r) (seeds 3071) :=
  moveClause r 3071 (sparseMask 0xc607fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1024 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.1

theorem seed3072 (r : Model) : Yes (asgn r) (seeds 3072) :=
  moveClause r 3072 (sparseMask 0x7b207fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1024 r) rfl
  let h1 := pos h (eq986 r) rfl
  h1 h0.2

theorem seed3073 (r : Model) : Yes (asgn r) (seeds 3073) :=
  moveClause r 3073 (sparseMask 0xc507b107fe) (by decide +kernel) fun h =>
  let h0 := pos h (eq1024 r) rfl
  let h1 := neg h (eq100 r) rfl
  let h2 := neg h (eq986 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3074 (r : Model) : Yes (asgn r) (seeds 3074) :=
  moveClause r 3074 (sparseMask 0xca07ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1025 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.1

theorem seed3075 (r : Model) : Yes (asgn r) (seeds 3075) :=
  moveClause r 3075 (sparseMask 0x7b607ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1025 r) rfl
  let h1 := pos h (eq988 r) rfl
  h1 h0.2

theorem seed3076 (r : Model) : Yes (asgn r) (seeds 3076) :=
  moveClause r 3076 (sparseMask 0xc907b50800) (by decide +kernel) fun h =>
  let h0 := pos h (eq1025 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq988 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3077 (r : Model) : Yes (asgn r) (seeds 3077) :=
  moveClause r 3077 (sparseMask 0xd20801) (by decide +kernel) fun h =>
  let h0 := neg h (eq1026 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.1

theorem seed3078 (r : Model) : Yes (asgn r) (seeds 3078) :=
  moveClause r 3078 (sparseMask 0x7bc0801) (by decide +kernel) fun h =>
  let h0 := neg h (eq1026 r) rfl
  let h1 := pos h (eq991 r) rfl
  h1 h0.2

theorem seed3079 (r : Model) : Yes (asgn r) (seeds 3079) :=
  moveClause r 3079 (sparseMask 0xd107bb0802) (by decide +kernel) fun h =>
  let h0 := pos h (eq1026 r) rfl
  let h1 := neg h (eq106 r) rfl
  let h2 := neg h (eq991 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3080 (r : Model) : Yes (asgn r) (seeds 3080) :=
  moveClause r 3080 (sparseMask 0xd60803) (by decide +kernel) fun h =>
  let h0 := neg h (eq1027 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.1

theorem seed3081 (r : Model) : Yes (asgn r) (seeds 3081) :=
  moveClause r 3081 (sparseMask 0x7c20803) (by decide +kernel) fun h =>
  let h0 := neg h (eq1027 r) rfl
  let h1 := pos h (eq994 r) rfl
  h1 h0.2

theorem seed3082 (r : Model) : Yes (asgn r) (seeds 3082) :=
  moveClause r 3082 (sparseMask 0xd507c10804) (by decide +kernel) fun h =>
  let h0 := pos h (eq1027 r) rfl
  let h1 := neg h (eq108 r) rfl
  let h2 := neg h (eq994 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3083 (r : Model) : Yes (asgn r) (seeds 3083) :=
  moveClause r 3083 (sparseMask 0xda0805) (by decide +kernel) fun h =>
  let h0 := neg h (eq1028 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.1

theorem seed3084 (r : Model) : Yes (asgn r) (seeds 3084) :=
  moveClause r 3084 (sparseMask 0x7c80805) (by decide +kernel) fun h =>
  let h0 := neg h (eq1028 r) rfl
  let h1 := pos h (eq997 r) rfl
  h1 h0.2

theorem seed3085 (r : Model) : Yes (asgn r) (seeds 3085) :=
  moveClause r 3085 (sparseMask 0xd907c70806) (by decide +kernel) fun h =>
  let h0 := pos h (eq1028 r) rfl
  let h1 := neg h (eq110 r) rfl
  let h2 := neg h (eq997 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3086 (r : Model) : Yes (asgn r) (seeds 3086) :=
  moveClause r 3086 (sparseMask 0x8050807) (by decide +kernel) fun h =>
  let h0 := neg h (eq1029 r) rfl
  let h1 := neg h (eq1028 r) rfl
  h0.1 h1

theorem seed3087 (r : Model) : Yes (asgn r) (seeds 3087) :=
  moveClause r 3087 (sparseMask 0x8030807) (by decide +kernel) fun h =>
  let h0 := neg h (eq1029 r) rfl
  let h1 := neg h (eq1027 r) rfl
  h0.2.1 h1

theorem seed3088 (r : Model) : Yes (asgn r) (seeds 3088) :=
  moveClause r 3088 (sparseMask 0x8010807) (by decide +kernel) fun h =>
  let h0 := neg h (eq1029 r) rfl
  let h1 := neg h (eq1026 r) rfl
  h0.2.2.1 h1

theorem seed3089 (r : Model) : Yes (asgn r) (seeds 3089) :=
  moveClause r 3089 (sparseMask 0x7ff0807) (by decide +kernel) fun h =>
  let h0 := neg h (eq1029 r) rfl
  let h1 := neg h (eq1025 r) rfl
  h0.2.2.2.1 h1

theorem seed3090 (r : Model) : Yes (asgn r) (seeds 3090) :=
  moveClause r 3090 (sparseMask 0x7fd0807) (by decide +kernel) fun h =>
  let h0 := neg h (eq1029 r) rfl
  let h1 := neg h (eq1024 r) rfl
  h0.2.2.2.2 h1

theorem seed3091 (r : Model) : Yes (asgn r) (seeds 3091) :=
  moveClause r 3091 (sparseMask 0x7fe08000802080408060808) (by decide +kernel) fun h =>
  let h0 := pos h (eq1029 r) rfl
  let h1 := pos h (eq1028 r) rfl
  let h2 := pos h (eq1027 r) rfl
  let h3 := pos h (eq1026 r) rfl
  let h4 := pos h (eq1025 r) rfl
  let h5 := pos h (eq1024 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed3092 (r : Model) : Yes (asgn r) (seeds 3092) :=
  moveClause r 3092 (sparseMask 0x4b10808) (by decide +kernel) fun h =>
  let h0 := neg h (eq602 r) rfl
  let h1 := pos h (eq1029 r) rfl
  h1 ⟨(fun x : q1028 r => r.q.back 7 3 10 h0 x.1 ⟨(swap r 7 10 x.2.2),x.2.1⟩),(fun x : q1027 r => r.q.back 7 3 9 h0 x.1 ⟨(swap r 7 9 x.2.2),x.2.1⟩),(fun x : q1026 r => r.q.back 7 3 8 h0 x.1 ⟨(swap r 7 8 x.2.2),x.2.1⟩),(fun x : q1025 r => r.q.back 7 3 6 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1024 r => r.q.back 7 3 5 h0 x.1 ⟨x.2.2,x.2.1⟩)⟩

theorem seed3093 (r : Model) : Yes (asgn r) (seeds 3093) :=
  moveClause r 3093 (sparseMask 0xee05b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq731 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 (swap r 7 4 (r.q.sub 7 4 h0))

theorem seed3094 (r : Model) : Yes (asgn r) (seeds 3094) :=
  moveClause r 3094 (sparseMask 0x51305b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq731 r) rfl
  let h1 := neg h (eq651 r) rfl
  r.q.asymm 7 4 h0 h1

theorem seed3095 (r : Model) : Yes (asgn r) (seeds 3095) :=
  moveClause r 3095 (sparseMask 0xed0107) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq120 r) rfl
  r.q.gap 7 4 h0 (swap r 4 7 h1)

theorem seed3096 (r : Model) : Yes (asgn r) (seeds 3096) :=
  moveClause r 3096 (sparseMask 0xf20809) (by decide +kernel) fun h =>
  let h0 := neg h (eq1030 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.1

theorem seed3097 (r : Model) : Yes (asgn r) (seeds 3097) :=
  moveClause r 3097 (sparseMask 0x1840809) (by decide +kernel) fun h =>
  let h0 := neg h (eq1030 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2

theorem seed3098 (r : Model) : Yes (asgn r) (seeds 3098) :=
  moveClause r 3098 (sparseMask 0xf10183080a) (by decide +kernel) fun h =>
  let h0 := pos h (eq1030 r) rfl
  let h1 := neg h (eq122 r) rfl
  let h2 := neg h (eq195 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3099 (r : Model) : Yes (asgn r) (seeds 3099) :=
  moveClause r 3099 (sparseMask 0xf6080b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1031 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.1

theorem seed3100 (r : Model) : Yes (asgn r) (seeds 3100) :=
  moveClause r 3100 (sparseMask 0x188080b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1031 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2

theorem seed3101 (r : Model) : Yes (asgn r) (seeds 3101) :=
  moveClause r 3101 (sparseMask 0xf50187080c) (by decide +kernel) fun h =>
  let h0 := pos h (eq1031 r) rfl
  let h1 := neg h (eq124 r) rfl
  let h2 := neg h (eq197 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3102 (r : Model) : Yes (asgn r) (seeds 3102) :=
  moveClause r 3102 (sparseMask 0xfa080d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1032 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.1

theorem seed3103 (r : Model) : Yes (asgn r) (seeds 3103) :=
  moveClause r 3103 (sparseMask 0x18c080d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1032 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2

theorem seed3104 (r : Model) : Yes (asgn r) (seeds 3104) :=
  moveClause r 3104 (sparseMask 0xf9018b080e) (by decide +kernel) fun h =>
  let h0 := pos h (eq1032 r) rfl
  let h1 := neg h (eq126 r) rfl
  let h2 := neg h (eq199 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3105 (r : Model) : Yes (asgn r) (seeds 3105) :=
  moveClause r 3105 (sparseMask 0x80d080f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1033 r) rfl
  let h1 := neg h (eq1032 r) rfl
  h0.1 h1

theorem seed3106 (r : Model) : Yes (asgn r) (seeds 3106) :=
  moveClause r 3106 (sparseMask 0x80b080f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1033 r) rfl
  let h1 := neg h (eq1031 r) rfl
  h0.2.1 h1

theorem seed3107 (r : Model) : Yes (asgn r) (seeds 3107) :=
  moveClause r 3107 (sparseMask 0x809080f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1033 r) rfl
  let h1 := neg h (eq1030 r) rfl
  h0.2.2 h1

theorem seed3108 (r : Model) : Yes (asgn r) (seeds 3108) :=
  moveClause r 3108 (sparseMask 0x80a080c080e0810) (by decide +kernel) fun h =>
  let h0 := pos h (eq1033 r) rfl
  let h1 := pos h (eq1032 r) rfl
  let h2 := pos h (eq1031 r) rfl
  let h3 := pos h (eq1030 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed3109 (r : Model) : Yes (asgn r) (seeds 3109) :=
  moveClause r 3109 (sparseMask 0x5b30810) (by decide +kernel) fun h =>
  let h0 := neg h (eq731 r) rfl
  let h1 := pos h (eq1033 r) rfl
  h1 ⟨(fun x : q1032 r => r.q.forward 7 4 10 h0 x.2 (swap r 4 10 x.1)),(fun x : q1031 r => r.q.forward 7 4 9 h0 x.2 (swap r 4 9 x.1)),(fun x : q1030 r => r.q.forward 7 4 8 h0 x.2 (swap r 4 8 x.1))⟩

theorem seed3110 (r : Model) : Yes (asgn r) (seeds 3110) :=
  moveClause r 3110 (sparseMask 0x1000811) (by decide +kernel) fun h =>
  let h0 := neg h (eq1034 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.1

theorem seed3111 (r : Model) : Yes (asgn r) (seeds 3111) :=
  moveClause r 3111 (sparseMask 0x7b20811) (by decide +kernel) fun h =>
  let h0 := neg h (eq1034 r) rfl
  let h1 := pos h (eq986 r) rfl
  h1 h0.2

theorem seed3112 (r : Model) : Yes (asgn r) (seeds 3112) :=
  moveClause r 3112 (sparseMask 0xff07b10812) (by decide +kernel) fun h =>
  let h0 := pos h (eq1034 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := neg h (eq986 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3113 (r : Model) : Yes (asgn r) (seeds 3113) :=
  moveClause r 3113 (sparseMask 0x1040813) (by decide +kernel) fun h =>
  let h0 := neg h (eq1035 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.1

theorem seed3114 (r : Model) : Yes (asgn r) (seeds 3114) :=
  moveClause r 3114 (sparseMask 0x7b60813) (by decide +kernel) fun h =>
  let h0 := neg h (eq1035 r) rfl
  let h1 := pos h (eq988 r) rfl
  h1 h0.2

theorem seed3115 (r : Model) : Yes (asgn r) (seeds 3115) :=
  moveClause r 3115 (sparseMask 0x10307b50814) (by decide +kernel) fun h =>
  let h0 := pos h (eq1035 r) rfl
  let h1 := neg h (eq131 r) rfl
  let h2 := neg h (eq988 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3116 (r : Model) : Yes (asgn r) (seeds 3116) :=
  moveClause r 3116 (sparseMask 0x10c0815) (by decide +kernel) fun h =>
  let h0 := neg h (eq1036 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.1

theorem seed3117 (r : Model) : Yes (asgn r) (seeds 3117) :=
  moveClause r 3117 (sparseMask 0x7bc0815) (by decide +kernel) fun h =>
  let h0 := neg h (eq1036 r) rfl
  let h1 := pos h (eq991 r) rfl
  h1 h0.2

theorem seed3118 (r : Model) : Yes (asgn r) (seeds 3118) :=
  moveClause r 3118 (sparseMask 0x10b07bb0816) (by decide +kernel) fun h =>
  let h0 := pos h (eq1036 r) rfl
  let h1 := neg h (eq135 r) rfl
  let h2 := neg h (eq991 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3119 (r : Model) : Yes (asgn r) (seeds 3119) :=
  moveClause r 3119 (sparseMask 0x1100817) (by decide +kernel) fun h =>
  let h0 := neg h (eq1037 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.1

theorem seed3120 (r : Model) : Yes (asgn r) (seeds 3120) :=
  moveClause r 3120 (sparseMask 0x7c20817) (by decide +kernel) fun h =>
  let h0 := neg h (eq1037 r) rfl
  let h1 := pos h (eq994 r) rfl
  h1 h0.2

theorem seed3121 (r : Model) : Yes (asgn r) (seeds 3121) :=
  moveClause r 3121 (sparseMask 0x10f07c10818) (by decide +kernel) fun h =>
  let h0 := pos h (eq1037 r) rfl
  let h1 := neg h (eq137 r) rfl
  let h2 := neg h (eq994 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3122 (r : Model) : Yes (asgn r) (seeds 3122) :=
  moveClause r 3122 (sparseMask 0x1140819) (by decide +kernel) fun h =>
  let h0 := neg h (eq1038 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.1

theorem seed3123 (r : Model) : Yes (asgn r) (seeds 3123) :=
  moveClause r 3123 (sparseMask 0x7c80819) (by decide +kernel) fun h =>
  let h0 := neg h (eq1038 r) rfl
  let h1 := pos h (eq997 r) rfl
  h1 h0.2

theorem seed3124 (r : Model) : Yes (asgn r) (seeds 3124) :=
  moveClause r 3124 (sparseMask 0x11307c7081a) (by decide +kernel) fun h =>
  let h0 := pos h (eq1038 r) rfl
  let h1 := neg h (eq139 r) rfl
  let h2 := neg h (eq997 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3125 (r : Model) : Yes (asgn r) (seeds 3125) :=
  moveClause r 3125 (sparseMask 0x819081b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1039 r) rfl
  let h1 := neg h (eq1038 r) rfl
  h0.1 h1

theorem seed3126 (r : Model) : Yes (asgn r) (seeds 3126) :=
  moveClause r 3126 (sparseMask 0x817081b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1039 r) rfl
  let h1 := neg h (eq1037 r) rfl
  h0.2.1 h1

theorem seed3127 (r : Model) : Yes (asgn r) (seeds 3127) :=
  moveClause r 3127 (sparseMask 0x815081b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1039 r) rfl
  let h1 := neg h (eq1036 r) rfl
  h0.2.2.1 h1

theorem seed3128 (r : Model) : Yes (asgn r) (seeds 3128) :=
  moveClause r 3128 (sparseMask 0x813081b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1039 r) rfl
  let h1 := neg h (eq1035 r) rfl
  h0.2.2.2.1 h1

theorem seed3129 (r : Model) : Yes (asgn r) (seeds 3129) :=
  moveClause r 3129 (sparseMask 0x811081b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1039 r) rfl
  let h1 := neg h (eq1034 r) rfl
  h0.2.2.2.2 h1

theorem seed3130 (r : Model) : Yes (asgn r) (seeds 3130) :=
  moveClause r 3130 (sparseMask 0x812081408160818081a081c) (by decide +kernel) fun h =>
  let h0 := pos h (eq1039 r) rfl
  let h1 := pos h (eq1038 r) rfl
  let h2 := pos h (eq1037 r) rfl
  let h3 := pos h (eq1036 r) rfl
  let h4 := pos h (eq1035 r) rfl
  let h5 := pos h (eq1034 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed3131 (r : Model) : Yes (asgn r) (seeds 3131) :=
  moveClause r 3131 (sparseMask 0x5b3081c) (by decide +kernel) fun h =>
  let h0 := neg h (eq731 r) rfl
  let h1 := pos h (eq1039 r) rfl
  h1 ⟨(fun x : q1038 r => r.q.back 7 4 10 h0 x.1 ⟨(swap r 7 10 x.2.2),x.2.1⟩),(fun x : q1037 r => r.q.back 7 4 9 h0 x.1 ⟨(swap r 7 9 x.2.2),x.2.1⟩),(fun x : q1036 r => r.q.back 7 4 8 h0 x.1 ⟨(swap r 7 8 x.2.2),x.2.1⟩),(fun x : q1035 r => r.q.back 7 4 6 h0 x.1 ⟨x.2.2,x.2.1⟩),(fun x : q1034 r => r.q.back 7 4 5 h0 x.1 ⟨x.2.2,x.2.1⟩)⟩

theorem seed3132 (r : Model) : Yes (asgn r) (seeds 3132) :=
  moveClause r 3132 (sparseMask 0x120069d) (by decide +kernel) fun h =>
  let h0 := neg h (eq848 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 (swap r 7 5 (r.q.sub 7 5 h0))

theorem seed3133 (r : Model) : Yes (asgn r) (seeds 3133) :=
  moveClause r 3133 (sparseMask 0x60d069d) (by decide +kernel) fun h =>
  let h0 := neg h (eq848 r) rfl
  let h1 := neg h (eq776 r) rfl
  r.q.asymm 7 5 h0 h1

theorem seed3134 (r : Model) : Yes (asgn r) (seeds 3134) :=
  moveClause r 3134 (sparseMask 0x11f0135) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq145 r) rfl
  r.q.gap 7 5 h0 (swap r 5 7 h1)

theorem seed3135 (r : Model) : Yes (asgn r) (seeds 3135) :=
  moveClause r 3135 (sparseMask 0x124081d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1040 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.1

theorem seed3136 (r : Model) : Yes (asgn r) (seeds 3136) :=
  moveClause r 3136 (sparseMask 0x184081d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1040 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2

theorem seed3137 (r : Model) : Yes (asgn r) (seeds 3137) :=
  moveClause r 3137 (sparseMask 0x1230183081e) (by decide +kernel) fun h =>
  let h0 := pos h (eq1040 r) rfl
  let h1 := neg h (eq147 r) rfl
  let h2 := neg h (eq195 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3138 (r : Model) : Yes (asgn r) (seeds 3138) :=
  moveClause r 3138 (sparseMask 0x128081f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1041 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.1

theorem seed3139 (r : Model) : Yes (asgn r) (seeds 3139) :=
  moveClause r 3139 (sparseMask 0x188081f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1041 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2

theorem seed3140 (r : Model) : Yes (asgn r) (seeds 3140) :=
  moveClause r 3140 (sparseMask 0x12701870820) (by decide +kernel) fun h =>
  let h0 := pos h (eq1041 r) rfl
  let h1 := neg h (eq149 r) rfl
  let h2 := neg h (eq197 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3141 (r : Model) : Yes (asgn r) (seeds 3141) :=
  moveClause r 3141 (sparseMask 0x12c0821) (by decide +kernel) fun h =>
  let h0 := neg h (eq1042 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.1

theorem seed3142 (r : Model) : Yes (asgn r) (seeds 3142) :=
  moveClause r 3142 (sparseMask 0x18c0821) (by decide +kernel) fun h =>
  let h0 := neg h (eq1042 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2

theorem seed3143 (r : Model) : Yes (asgn r) (seeds 3143) :=
  moveClause r 3143 (sparseMask 0x12b018b0822) (by decide +kernel) fun h =>
  let h0 := pos h (eq1042 r) rfl
  let h1 := neg h (eq151 r) rfl
  let h2 := neg h (eq199 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3144 (r : Model) : Yes (asgn r) (seeds 3144) :=
  moveClause r 3144 (sparseMask 0x8210823) (by decide +kernel) fun h =>
  let h0 := neg h (eq1043 r) rfl
  let h1 := neg h (eq1042 r) rfl
  h0.1 h1

theorem seed3145 (r : Model) : Yes (asgn r) (seeds 3145) :=
  moveClause r 3145 (sparseMask 0x81f0823) (by decide +kernel) fun h =>
  let h0 := neg h (eq1043 r) rfl
  let h1 := neg h (eq1041 r) rfl
  h0.2.1 h1

theorem seed3146 (r : Model) : Yes (asgn r) (seeds 3146) :=
  moveClause r 3146 (sparseMask 0x81d0823) (by decide +kernel) fun h =>
  let h0 := neg h (eq1043 r) rfl
  let h1 := neg h (eq1040 r) rfl
  h0.2.2 h1

theorem seed3147 (r : Model) : Yes (asgn r) (seeds 3147) :=
  moveClause r 3147 (sparseMask 0x81e082008220824) (by decide +kernel) fun h =>
  let h0 := pos h (eq1043 r) rfl
  let h1 := pos h (eq1042 r) rfl
  let h2 := pos h (eq1041 r) rfl
  let h3 := pos h (eq1040 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed3148 (r : Model) : Yes (asgn r) (seeds 3148) :=
  moveClause r 3148 (sparseMask 0x69d0824) (by decide +kernel) fun h =>
  let h0 := neg h (eq848 r) rfl
  let h1 := pos h (eq1043 r) rfl
  h1 ⟨(fun x : q1042 r => r.q.forward 7 5 10 h0 x.2 (swap r 5 10 x.1)),(fun x : q1041 r => r.q.forward 7 5 9 h0 x.2 (swap r 5 9 x.1)),(fun x : q1040 r => r.q.forward 7 5 8 h0 x.2 (swap r 5 8 x.1))⟩

theorem seed3149 (r : Model) : Yes (asgn r) (seeds 3149) :=
  moveClause r 3149 (sparseMask 0x1320825) (by decide +kernel) fun h =>
  let h0 := neg h (eq1044 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.1

theorem seed3150 (r : Model) : Yes (asgn r) (seeds 3150) :=
  moveClause r 3150 (sparseMask 0x7b60825) (by decide +kernel) fun h =>
  let h0 := neg h (eq1044 r) rfl
  let h1 := pos h (eq988 r) rfl
  h1 h0.2

theorem seed3151 (r : Model) : Yes (asgn r) (seeds 3151) :=
  moveClause r 3151 (sparseMask 0x13107b50826) (by decide +kernel) fun h =>
  let h0 := pos h (eq1044 r) rfl
  let h1 := neg h (eq154 r) rfl
  let h2 := neg h (eq988 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3152 (r : Model) : Yes (asgn r) (seeds 3152) :=
  moveClause r 3152 (sparseMask 0x13a0827) (by decide +kernel) fun h =>
  let h0 := neg h (eq1045 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.1

theorem seed3153 (r : Model) : Yes (asgn r) (seeds 3153) :=
  moveClause r 3153 (sparseMask 0x7bc0827) (by decide +kernel) fun h =>
  let h0 := neg h (eq1045 r) rfl
  let h1 := pos h (eq991 r) rfl
  h1 h0.2

theorem seed3154 (r : Model) : Yes (asgn r) (seeds 3154) :=
  moveClause r 3154 (sparseMask 0x13907bb0828) (by decide +kernel) fun h =>
  let h0 := pos h (eq1045 r) rfl
  let h1 := neg h (eq158 r) rfl
  let h2 := neg h (eq991 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3155 (r : Model) : Yes (asgn r) (seeds 3155) :=
  moveClause r 3155 (sparseMask 0x13e0829) (by decide +kernel) fun h =>
  let h0 := neg h (eq1046 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.1

theorem seed3156 (r : Model) : Yes (asgn r) (seeds 3156) :=
  moveClause r 3156 (sparseMask 0x7c20829) (by decide +kernel) fun h =>
  let h0 := neg h (eq1046 r) rfl
  let h1 := pos h (eq994 r) rfl
  h1 h0.2

theorem seed3157 (r : Model) : Yes (asgn r) (seeds 3157) :=
  moveClause r 3157 (sparseMask 0x13d07c1082a) (by decide +kernel) fun h =>
  let h0 := pos h (eq1046 r) rfl
  let h1 := neg h (eq160 r) rfl
  let h2 := neg h (eq994 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3158 (r : Model) : Yes (asgn r) (seeds 3158) :=
  moveClause r 3158 (sparseMask 0x142082b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1047 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.1

theorem seed3159 (r : Model) : Yes (asgn r) (seeds 3159) :=
  moveClause r 3159 (sparseMask 0x7c8082b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1047 r) rfl
  let h1 := pos h (eq997 r) rfl
  h1 h0.2

theorem seed3160 (r : Model) : Yes (asgn r) (seeds 3160) :=
  moveClause r 3160 (sparseMask 0x14107c7082c) (by decide +kernel) fun h =>
  let h0 := pos h (eq1047 r) rfl
  let h1 := neg h (eq162 r) rfl
  let h2 := neg h (eq997 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3161 (r : Model) : Yes (asgn r) (seeds 3161) :=
  moveClause r 3161 (sparseMask 0x82b082d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1048 r) rfl
  let h1 := neg h (eq1047 r) rfl
  h0.1 h1

theorem seed3162 (r : Model) : Yes (asgn r) (seeds 3162) :=
  moveClause r 3162 (sparseMask 0x829082d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1048 r) rfl
  let h1 := neg h (eq1046 r) rfl
  h0.2.1 h1

theorem seed3163 (r : Model) : Yes (asgn r) (seeds 3163) :=
  moveClause r 3163 (sparseMask 0x827082d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1048 r) rfl
  let h1 := neg h (eq1045 r) rfl
  h0.2.2.1 h1

theorem seed3164 (r : Model) : Yes (asgn r) (seeds 3164) :=
  moveClause r 3164 (sparseMask 0x825082d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1048 r) rfl
  let h1 := neg h (eq1044 r) rfl
  h0.2.2.2 h1

theorem seed3165 (r : Model) : Yes (asgn r) (seeds 3165) :=
  moveClause r 3165 (sparseMask 0x8260828082a082c082e) (by decide +kernel) fun h =>
  let h0 := pos h (eq1048 r) rfl
  let h1 := pos h (eq1047 r) rfl
  let h2 := pos h (eq1046 r) rfl
  let h3 := pos h (eq1045 r) rfl
  let h4 := pos h (eq1044 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed3166 (r : Model) : Yes (asgn r) (seeds 3166) :=
  moveClause r 3166 (sparseMask 0x69d082e) (by decide +kernel) fun h =>
  let h0 := neg h (eq848 r) rfl
  let h1 := pos h (eq1048 r) rfl
  h1 ⟨(fun x : q1047 r => r.q.back 7 5 10 h0 x.1 ⟨(swap r 7 10 x.2.2),x.2.1⟩),(fun x : q1046 r => r.q.back 7 5 9 h0 x.1 ⟨(swap r 7 9 x.2.2),x.2.1⟩),(fun x : q1045 r => r.q.back 7 5 8 h0 x.1 ⟨(swap r 7 8 x.2.2),x.2.1⟩),(fun x : q1044 r => r.q.back 7 5 6 h0 x.1 ⟨x.2.2,x.2.1⟩)⟩

theorem seed3167 (r : Model) : Yes (asgn r) (seeds 3167) :=
  moveClause r 3167 (sparseMask 0x14c0771) (by decide +kernel) fun h =>
  let h0 := neg h (eq954 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 (swap r 7 6 (r.q.sub 7 6 h0))

theorem seed3168 (r : Model) : Yes (asgn r) (seeds 3168) :=
  moveClause r 3168 (sparseMask 0x6eb0771) (by decide +kernel) fun h =>
  let h0 := neg h (eq954 r) rfl
  let h1 := neg h (eq887 r) rfl
  r.q.asymm 7 6 h0 h1

theorem seed3169 (r : Model) : Yes (asgn r) (seeds 3169) :=
  moveClause r 3169 (sparseMask 0x14b015d) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq167 r) rfl
  r.q.gap 7 6 h0 (swap r 6 7 h1)

theorem seed3170 (r : Model) : Yes (asgn r) (seeds 3170) :=
  moveClause r 3170 (sparseMask 0x150082f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1049 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.1

theorem seed3171 (r : Model) : Yes (asgn r) (seeds 3171) :=
  moveClause r 3171 (sparseMask 0x184082f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1049 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2

theorem seed3172 (r : Model) : Yes (asgn r) (seeds 3172) :=
  moveClause r 3172 (sparseMask 0x14f01830830) (by decide +kernel) fun h =>
  let h0 := pos h (eq1049 r) rfl
  let h1 := neg h (eq169 r) rfl
  let h2 := neg h (eq195 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3173 (r : Model) : Yes (asgn r) (seeds 3173) :=
  moveClause r 3173 (sparseMask 0x1540831) (by decide +kernel) fun h =>
  let h0 := neg h (eq1050 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.1

theorem seed3174 (r : Model) : Yes (asgn r) (seeds 3174) :=
  moveClause r 3174 (sparseMask 0x1880831) (by decide +kernel) fun h =>
  let h0 := neg h (eq1050 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2

theorem seed3175 (r : Model) : Yes (asgn r) (seeds 3175) :=
  moveClause r 3175 (sparseMask 0x15301870832) (by decide +kernel) fun h =>
  let h0 := pos h (eq1050 r) rfl
  let h1 := neg h (eq171 r) rfl
  let h2 := neg h (eq197 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3176 (r : Model) : Yes (asgn r) (seeds 3176) :=
  moveClause r 3176 (sparseMask 0x1580833) (by decide +kernel) fun h =>
  let h0 := neg h (eq1051 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.1

theorem seed3177 (r : Model) : Yes (asgn r) (seeds 3177) :=
  moveClause r 3177 (sparseMask 0x18c0833) (by decide +kernel) fun h =>
  let h0 := neg h (eq1051 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2

theorem seed3178 (r : Model) : Yes (asgn r) (seeds 3178) :=
  moveClause r 3178 (sparseMask 0x157018b0834) (by decide +kernel) fun h =>
  let h0 := pos h (eq1051 r) rfl
  let h1 := neg h (eq173 r) rfl
  let h2 := neg h (eq199 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3179 (r : Model) : Yes (asgn r) (seeds 3179) :=
  moveClause r 3179 (sparseMask 0x8330835) (by decide +kernel) fun h =>
  let h0 := neg h (eq1052 r) rfl
  let h1 := neg h (eq1051 r) rfl
  h0.1 h1

theorem seed3180 (r : Model) : Yes (asgn r) (seeds 3180) :=
  moveClause r 3180 (sparseMask 0x8310835) (by decide +kernel) fun h =>
  let h0 := neg h (eq1052 r) rfl
  let h1 := neg h (eq1050 r) rfl
  h0.2.1 h1

theorem seed3181 (r : Model) : Yes (asgn r) (seeds 3181) :=
  moveClause r 3181 (sparseMask 0x82f0835) (by decide +kernel) fun h =>
  let h0 := neg h (eq1052 r) rfl
  let h1 := neg h (eq1049 r) rfl
  h0.2.2 h1

theorem seed3182 (r : Model) : Yes (asgn r) (seeds 3182) :=
  moveClause r 3182 (sparseMask 0x830083208340836) (by decide +kernel) fun h =>
  let h0 := pos h (eq1052 r) rfl
  let h1 := pos h (eq1051 r) rfl
  let h2 := pos h (eq1050 r) rfl
  let h3 := pos h (eq1049 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed3183 (r : Model) : Yes (asgn r) (seeds 3183) :=
  moveClause r 3183 (sparseMask 0x7710836) (by decide +kernel) fun h =>
  let h0 := neg h (eq954 r) rfl
  let h1 := pos h (eq1052 r) rfl
  h1 ⟨(fun x : q1051 r => r.q.forward 7 6 10 h0 x.2 (swap r 6 10 x.1)),(fun x : q1050 r => r.q.forward 7 6 9 h0 x.2 (swap r 6 9 x.1)),(fun x : q1049 r => r.q.forward 7 6 8 h0 x.2 (swap r 6 8 x.1))⟩

theorem seed3184 (r : Model) : Yes (asgn r) (seeds 3184) :=
  moveClause r 3184 (sparseMask 0x1620837) (by decide +kernel) fun h =>
  let h0 := neg h (eq1053 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.1

theorem seed3185 (r : Model) : Yes (asgn r) (seeds 3185) :=
  moveClause r 3185 (sparseMask 0x7bc0837) (by decide +kernel) fun h =>
  let h0 := neg h (eq1053 r) rfl
  let h1 := pos h (eq991 r) rfl
  h1 h0.2

theorem seed3186 (r : Model) : Yes (asgn r) (seeds 3186) :=
  moveClause r 3186 (sparseMask 0x16107bb0838) (by decide +kernel) fun h =>
  let h0 := pos h (eq1053 r) rfl
  let h1 := neg h (eq178 r) rfl
  let h2 := neg h (eq991 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3187 (r : Model) : Yes (asgn r) (seeds 3187) :=
  moveClause r 3187 (sparseMask 0x1660839) (by decide +kernel) fun h =>
  let h0 := neg h (eq1054 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.1

theorem seed3188 (r : Model) : Yes (asgn r) (seeds 3188) :=
  moveClause r 3188 (sparseMask 0x7c20839) (by decide +kernel) fun h =>
  let h0 := neg h (eq1054 r) rfl
  let h1 := pos h (eq994 r) rfl
  h1 h0.2

theorem seed3189 (r : Model) : Yes (asgn r) (seeds 3189) :=
  moveClause r 3189 (sparseMask 0x16507c1083a) (by decide +kernel) fun h =>
  let h0 := pos h (eq1054 r) rfl
  let h1 := neg h (eq180 r) rfl
  let h2 := neg h (eq994 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3190 (r : Model) : Yes (asgn r) (seeds 3190) :=
  moveClause r 3190 (sparseMask 0x16a083b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1055 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.1

theorem seed3191 (r : Model) : Yes (asgn r) (seeds 3191) :=
  moveClause r 3191 (sparseMask 0x7c8083b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1055 r) rfl
  let h1 := pos h (eq997 r) rfl
  h1 h0.2

theorem seed3192 (r : Model) : Yes (asgn r) (seeds 3192) :=
  moveClause r 3192 (sparseMask 0x16907c7083c) (by decide +kernel) fun h =>
  let h0 := pos h (eq1055 r) rfl
  let h1 := neg h (eq182 r) rfl
  let h2 := neg h (eq997 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3193 (r : Model) : Yes (asgn r) (seeds 3193) :=
  moveClause r 3193 (sparseMask 0x83b083d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1056 r) rfl
  let h1 := neg h (eq1055 r) rfl
  h0.1 h1

theorem seed3194 (r : Model) : Yes (asgn r) (seeds 3194) :=
  moveClause r 3194 (sparseMask 0x839083d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1056 r) rfl
  let h1 := neg h (eq1054 r) rfl
  h0.2.1 h1

theorem seed3195 (r : Model) : Yes (asgn r) (seeds 3195) :=
  moveClause r 3195 (sparseMask 0x837083d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1056 r) rfl
  let h1 := neg h (eq1053 r) rfl
  h0.2.2 h1

theorem seed3196 (r : Model) : Yes (asgn r) (seeds 3196) :=
  moveClause r 3196 (sparseMask 0x838083a083c083e) (by decide +kernel) fun h =>
  let h0 := pos h (eq1056 r) rfl
  let h1 := pos h (eq1055 r) rfl
  let h2 := pos h (eq1054 r) rfl
  let h3 := pos h (eq1053 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed3197 (r : Model) : Yes (asgn r) (seeds 3197) :=
  moveClause r 3197 (sparseMask 0x771083e) (by decide +kernel) fun h =>
  let h0 := neg h (eq954 r) rfl
  let h1 := pos h (eq1056 r) rfl
  h1 ⟨(fun x : q1055 r => r.q.back 7 6 10 h0 x.1 ⟨(swap r 7 10 x.2.2),x.2.1⟩),(fun x : q1054 r => r.q.back 7 6 9 h0 x.1 ⟨(swap r 7 9 x.2.2),x.2.1⟩),(fun x : q1053 r => r.q.back 7 6 8 h0 x.1 ⟨(swap r 7 8 x.2.2),x.2.1⟩)⟩

theorem seed3198 (r : Model) : Yes (asgn r) (seeds 3198) :=
  moveClause r 3198 (sparseMask 0x17607b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq990 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 ((r.q.sub 7 8 h0))

theorem seed3199 (r : Model) : Yes (asgn r) (seeds 3199) :=
  moveClause r 3199 (sparseMask 0x7b9083f) (by decide +kernel) fun h =>
  let h0 := neg h (eq990 r) rfl
  let h1 := neg h (eq1057 r) rfl
  r.q.asymm 7 8 h0 h1

theorem seed3200 (r : Model) : Yes (asgn r) (seeds 3200) :=
  moveClause r 3200 (sparseMask 0x1880841) (by decide +kernel) fun h =>
  let h0 := neg h (eq1058 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.1

theorem seed3201 (r : Model) : Yes (asgn r) (seeds 3201) :=
  moveClause r 3201 (sparseMask 0x19a0841) (by decide +kernel) fun h =>
  let h0 := neg h (eq1058 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2

theorem seed3202 (r : Model) : Yes (asgn r) (seeds 3202) :=
  moveClause r 3202 (sparseMask 0x18701990842) (by decide +kernel) fun h =>
  let h0 := pos h (eq1058 r) rfl
  let h1 := neg h (eq197 r) rfl
  let h2 := neg h (eq206 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3203 (r : Model) : Yes (asgn r) (seeds 3203) :=
  moveClause r 3203 (sparseMask 0x18c0843) (by decide +kernel) fun h =>
  let h0 := neg h (eq1059 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.1

theorem seed3204 (r : Model) : Yes (asgn r) (seeds 3204) :=
  moveClause r 3204 (sparseMask 0x19e0843) (by decide +kernel) fun h =>
  let h0 := neg h (eq1059 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2

theorem seed3205 (r : Model) : Yes (asgn r) (seeds 3205) :=
  moveClause r 3205 (sparseMask 0x18b019d0844) (by decide +kernel) fun h =>
  let h0 := pos h (eq1059 r) rfl
  let h1 := neg h (eq199 r) rfl
  let h2 := neg h (eq208 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3206 (r : Model) : Yes (asgn r) (seeds 3206) :=
  moveClause r 3206 (sparseMask 0x8430845) (by decide +kernel) fun h =>
  let h0 := neg h (eq1060 r) rfl
  let h1 := neg h (eq1059 r) rfl
  h0.1 h1

theorem seed3207 (r : Model) : Yes (asgn r) (seeds 3207) :=
  moveClause r 3207 (sparseMask 0x8410845) (by decide +kernel) fun h =>
  let h0 := neg h (eq1060 r) rfl
  let h1 := neg h (eq1058 r) rfl
  h0.2 h1

theorem seed3208 (r : Model) : Yes (asgn r) (seeds 3208) :=
  moveClause r 3208 (sparseMask 0x84208440846) (by decide +kernel) fun h =>
  let h0 := pos h (eq1060 r) rfl
  let h1 := pos h (eq1059 r) rfl
  let h2 := pos h (eq1058 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3209 (r : Model) : Yes (asgn r) (seeds 3209) :=
  moveClause r 3209 (sparseMask 0x7b90846) (by decide +kernel) fun h =>
  let h0 := neg h (eq990 r) rfl
  let h1 := pos h (eq1060 r) rfl
  h1 ⟨(fun x : q1059 r => r.q.forward 7 8 10 h0 x.1 (swap r 8 10 x.2)),(fun x : q1058 r => r.q.forward 7 8 9 h0 x.1 (swap r 8 9 x.2))⟩

theorem seed3210 (r : Model) : Yes (asgn r) (seeds 3210) :=
  moveClause r 3210 (sparseMask 0x1a40847) (by decide +kernel) fun h =>
  let h0 := neg h (eq1061 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.1

theorem seed3211 (r : Model) : Yes (asgn r) (seeds 3211) :=
  moveClause r 3211 (sparseMask 0x7c20847) (by decide +kernel) fun h =>
  let h0 := neg h (eq1061 r) rfl
  let h1 := pos h (eq994 r) rfl
  h1 h0.2

theorem seed3212 (r : Model) : Yes (asgn r) (seeds 3212) :=
  moveClause r 3212 (sparseMask 0x1a307c10848) (by decide +kernel) fun h =>
  let h0 := pos h (eq1061 r) rfl
  let h1 := neg h (eq211 r) rfl
  let h2 := neg h (eq994 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3213 (r : Model) : Yes (asgn r) (seeds 3213) :=
  moveClause r 3213 (sparseMask 0x1a80849) (by decide +kernel) fun h =>
  let h0 := neg h (eq1062 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.1

theorem seed3214 (r : Model) : Yes (asgn r) (seeds 3214) :=
  moveClause r 3214 (sparseMask 0x7c80849) (by decide +kernel) fun h =>
  let h0 := neg h (eq1062 r) rfl
  let h1 := pos h (eq997 r) rfl
  h1 h0.2

theorem seed3215 (r : Model) : Yes (asgn r) (seeds 3215) :=
  moveClause r 3215 (sparseMask 0x1a707c7084a) (by decide +kernel) fun h =>
  let h0 := pos h (eq1062 r) rfl
  let h1 := neg h (eq213 r) rfl
  let h2 := neg h (eq997 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3216 (r : Model) : Yes (asgn r) (seeds 3216) :=
  moveClause r 3216 (sparseMask 0x849084b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1063 r) rfl
  let h1 := neg h (eq1062 r) rfl
  h0.1 h1

theorem seed3217 (r : Model) : Yes (asgn r) (seeds 3217) :=
  moveClause r 3217 (sparseMask 0x847084b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1063 r) rfl
  let h1 := neg h (eq1061 r) rfl
  h0.2 h1

theorem seed3218 (r : Model) : Yes (asgn r) (seeds 3218) :=
  moveClause r 3218 (sparseMask 0x848084a084c) (by decide +kernel) fun h =>
  let h0 := pos h (eq1063 r) rfl
  let h1 := pos h (eq1062 r) rfl
  let h2 := pos h (eq1061 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3219 (r : Model) : Yes (asgn r) (seeds 3219) :=
  moveClause r 3219 (sparseMask 0x7b9084c) (by decide +kernel) fun h =>
  let h0 := neg h (eq990 r) rfl
  let h1 := pos h (eq1063 r) rfl
  h1 ⟨(fun x : q1062 r => r.q.back 7 8 10 h0 x.1 ⟨(swap r 7 10 x.2.2),x.2.1⟩),(fun x : q1061 r => r.q.back 7 8 9 h0 x.1 ⟨(swap r 7 9 x.2.2),x.2.1⟩)⟩

theorem seed3220 (r : Model) : Yes (asgn r) (seeds 3220) :=
  moveClause r 3220 (sparseMask 0x17a07bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq993 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 ((r.q.sub 7 9 h0))

theorem seed3221 (r : Model) : Yes (asgn r) (seeds 3221) :=
  moveClause r 3221 (sparseMask 0x7bf084d) (by decide +kernel) fun h =>
  let h0 := neg h (eq993 r) rfl
  let h1 := neg h (eq1064 r) rfl
  r.q.asymm 7 9 h0 h1

theorem seed3222 (r : Model) : Yes (asgn r) (seeds 3222) :=
  moveClause r 3222 (sparseMask 0x184084f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1065 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.1

theorem seed3223 (r : Model) : Yes (asgn r) (seeds 3223) :=
  moveClause r 3223 (sparseMask 0x19a084f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1065 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2

theorem seed3224 (r : Model) : Yes (asgn r) (seeds 3224) :=
  moveClause r 3224 (sparseMask 0x18301990850) (by decide +kernel) fun h =>
  let h0 := pos h (eq1065 r) rfl
  let h1 := neg h (eq195 r) rfl
  let h2 := neg h (eq206 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3225 (r : Model) : Yes (asgn r) (seeds 3225) :=
  moveClause r 3225 (sparseMask 0x18c0851) (by decide +kernel) fun h =>
  let h0 := neg h (eq1066 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.1

theorem seed3226 (r : Model) : Yes (asgn r) (seeds 3226) :=
  moveClause r 3226 (sparseMask 0x1b80851) (by decide +kernel) fun h =>
  let h0 := neg h (eq1066 r) rfl
  let h1 := pos h (eq221 r) rfl
  h1 h0.2

theorem seed3227 (r : Model) : Yes (asgn r) (seeds 3227) :=
  moveClause r 3227 (sparseMask 0x18b01b70852) (by decide +kernel) fun h =>
  let h0 := pos h (eq1066 r) rfl
  let h1 := neg h (eq199 r) rfl
  let h2 := neg h (eq221 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3228 (r : Model) : Yes (asgn r) (seeds 3228) :=
  moveClause r 3228 (sparseMask 0x8510853) (by decide +kernel) fun h =>
  let h0 := neg h (eq1067 r) rfl
  let h1 := neg h (eq1066 r) rfl
  h0.1 h1

theorem seed3229 (r : Model) : Yes (asgn r) (seeds 3229) :=
  moveClause r 3229 (sparseMask 0x84f0853) (by decide +kernel) fun h =>
  let h0 := neg h (eq1067 r) rfl
  let h1 := neg h (eq1065 r) rfl
  h0.2 h1

theorem seed3230 (r : Model) : Yes (asgn r) (seeds 3230) :=
  moveClause r 3230 (sparseMask 0x85008520854) (by decide +kernel) fun h =>
  let h0 := pos h (eq1067 r) rfl
  let h1 := pos h (eq1066 r) rfl
  let h2 := pos h (eq1065 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3231 (r : Model) : Yes (asgn r) (seeds 3231) :=
  moveClause r 3231 (sparseMask 0x7bf0854) (by decide +kernel) fun h =>
  let h0 := neg h (eq993 r) rfl
  let h1 := pos h (eq1067 r) rfl
  h1 ⟨(fun x : q1066 r => r.q.forward 7 9 10 h0 x.1 (swap r 9 10 x.2)),(fun x : q1065 r => r.q.forward 7 9 8 h0 x.1 x.2)⟩

theorem seed3232 (r : Model) : Yes (asgn r) (seeds 3232) :=
  moveClause r 3232 (sparseMask 0x1be0855) (by decide +kernel) fun h =>
  let h0 := neg h (eq1068 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.1

theorem seed3233 (r : Model) : Yes (asgn r) (seeds 3233) :=
  moveClause r 3233 (sparseMask 0x7c80855) (by decide +kernel) fun h =>
  let h0 := neg h (eq1068 r) rfl
  let h1 := pos h (eq997 r) rfl
  h1 h0.2

theorem seed3234 (r : Model) : Yes (asgn r) (seeds 3234) :=
  moveClause r 3234 (sparseMask 0x1bd07c70856) (by decide +kernel) fun h =>
  let h0 := pos h (eq1068 r) rfl
  let h1 := neg h (eq224 r) rfl
  let h2 := neg h (eq997 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3235 (r : Model) : Yes (asgn r) (seeds 3235) :=
  moveClause r 3235 (sparseMask 0x7bf0855) (by decide +kernel) fun h =>
  let h0 := neg h (eq993 r) rfl
  let h1 := neg h (eq1068 r) rfl
  (fun x : q1068 r => r.q.back 7 9 10 h0 x.1 ⟨(swap r 7 10 x.2.2),x.2.1⟩) h1

theorem seed3236 (r : Model) : Yes (asgn r) (seeds 3236) :=
  moveClause r 3236 (sparseMask 0x17e07c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq996 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 ((r.q.sub 7 10 h0))

theorem seed3237 (r : Model) : Yes (asgn r) (seeds 3237) :=
  moveClause r 3237 (sparseMask 0x7c50857) (by decide +kernel) fun h =>
  let h0 := neg h (eq996 r) rfl
  let h1 := neg h (eq1069 r) rfl
  r.q.asymm 7 10 h0 h1

theorem seed3238 (r : Model) : Yes (asgn r) (seeds 3238) :=
  moveClause r 3238 (sparseMask 0x1840859) (by decide +kernel) fun h =>
  let h0 := neg h (eq1070 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.1

theorem seed3239 (r : Model) : Yes (asgn r) (seeds 3239) :=
  moveClause r 3239 (sparseMask 0x19e0859) (by decide +kernel) fun h =>
  let h0 := neg h (eq1070 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2

end ElevenFiveSAT
