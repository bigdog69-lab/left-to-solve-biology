import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed9001 (r : Model) : Yes (asgn r) (seeds 9001) :=
  moveClause r 9001 (sparseMask 0x4d163b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2937 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed9002 (r : Model) : Yes (asgn r) (seeds 9002) :=
  moveClause r 9002 (sparseMask 0x124163b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2937 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.1

theorem seed9003 (r : Model) : Yes (asgn r) (seeds 9003) :=
  moveClause r 9003 (sparseMask 0x184163b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2937 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed9004 (r : Model) : Yes (asgn r) (seeds 9004) :=
  moveClause r 9004 (sparseMask 0x57163d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2938 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

theorem seed9005 (r : Model) : Yes (asgn r) (seeds 9005) :=
  moveClause r 9005 (sparseMask 0x128163d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2938 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.1

theorem seed9006 (r : Model) : Yes (asgn r) (seeds 9006) :=
  moveClause r 9006 (sparseMask 0x188163d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2938 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed9007 (r : Model) : Yes (asgn r) (seeds 9007) :=
  moveClause r 9007 (sparseMask 0x12c163f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2939 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.1

theorem seed9008 (r : Model) : Yes (asgn r) (seeds 9008) :=
  moveClause r 9008 (sparseMask 0x18c163f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2939 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed9010 (r : Model) : Yes (asgn r) (seeds 9010) :=
  moveClause r 9010 (sparseMask 0x7004e0123) (by decide +kernel) fun h =>
  let h0 := neg h (eq5 r) rfl
  let h1 := neg h (eq147 r) rfl
  let h2 := pos h (eq40 r) rfl
  h2 ((r.q.mono 5 0 8 h0 h1))

theorem seed9011 (r : Model) : Yes (asgn r) (seeds 9011) :=
  moveClause r 9011 (sparseMask 0x4f011906b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq142 r) rfl
  let h1 := neg h (eq41 r) rfl
  let h2 := neg h (eq858 r) rfl
  r.q.triangle 5 0 8 h0 h1 h2

theorem seed9013 (r : Model) : Yes (asgn r) (seeds 9013) :=
  moveClause r 9013 (sparseMask 0x571641) (by decide +kernel) fun h =>
  let h0 := neg h (eq2940 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

theorem seed9014 (r : Model) : Yes (asgn r) (seeds 9014) :=
  moveClause r 9014 (sparseMask 0x1281641) (by decide +kernel) fun h =>
  let h0 := neg h (eq2940 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.1

theorem seed9015 (r : Model) : Yes (asgn r) (seeds 9015) :=
  moveClause r 9015 (sparseMask 0x1a41641) (by decide +kernel) fun h =>
  let h0 := neg h (eq2940 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed9016 (r : Model) : Yes (asgn r) (seeds 9016) :=
  moveClause r 9016 (sparseMask 0x12c1643) (by decide +kernel) fun h =>
  let h0 := neg h (eq2941 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.1

theorem seed9017 (r : Model) : Yes (asgn r) (seeds 9017) :=
  moveClause r 9017 (sparseMask 0x1a81643) (by decide +kernel) fun h =>
  let h0 := neg h (eq2941 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed9019 (r : Model) : Yes (asgn r) (seeds 9019) :=
  moveClause r 9019 (sparseMask 0x700580127) (by decide +kernel) fun h =>
  let h0 := neg h (eq5 r) rfl
  let h1 := neg h (eq149 r) rfl
  let h2 := pos h (eq45 r) rfl
  h2 ((r.q.mono 5 0 9 h0 h1))

theorem seed9020 (r : Model) : Yes (asgn r) (seeds 9020) :=
  moveClause r 9020 (sparseMask 0x59011906c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq142 r) rfl
  let h1 := neg h (eq46 r) rfl
  let h2 := neg h (eq867 r) rfl
  r.q.triangle 5 0 9 h0 h1 h2

theorem seed9022 (r : Model) : Yes (asgn r) (seeds 9022) :=
  moveClause r 9022 (sparseMask 0x611645) (by decide +kernel) fun h =>
  let h0 := neg h (eq2942 r) rfl
  let h1 := neg h (eq50 r) rfl
  h0.1 h1

theorem seed9023 (r : Model) : Yes (asgn r) (seeds 9023) :=
  moveClause r 9023 (sparseMask 0x12c1645) (by decide +kernel) fun h =>
  let h0 := neg h (eq2942 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.1

theorem seed9024 (r : Model) : Yes (asgn r) (seeds 9024) :=
  moveClause r 9024 (sparseMask 0x1be1645) (by decide +kernel) fun h =>
  let h0 := neg h (eq2942 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed9026 (r : Model) : Yes (asgn r) (seeds 9026) :=
  moveClause r 9026 (sparseMask 0x70062012b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5 r) rfl
  let h1 := neg h (eq151 r) rfl
  let h2 := pos h (eq50 r) rfl
  h2 ((r.q.mono 5 0 10 h0 h1))

theorem seed9027 (r : Model) : Yes (asgn r) (seeds 9027) :=
  moveClause r 9027 (sparseMask 0x63011906d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq142 r) rfl
  let h1 := neg h (eq51 r) rfl
  let h2 := neg h (eq874 r) rfl
  r.q.triangle 5 0 10 h0 h1 h2

theorem seed9030 (r : Model) : Yes (asgn r) (seeds 9030) :=
  moveClause r 9030 (sparseMask 0x1002d0119) (by decide +kernel) fun h =>
  let h0 := neg h (eq24 r) rfl
  let h1 := neg h (eq142 r) rfl
  let h2 := neg h (eq2 r) rfl
  r.q.route 5 1 0 h0 h1 h2

theorem seed9032 (r : Model) : Yes (asgn r) (seeds 9032) :=
  moveClause r 9032 (sparseMask 0xe1647) (by decide +kernel) fun h =>
  let h0 := neg h (eq2943 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed9033 (r : Model) : Yes (asgn r) (seeds 9033) :=
  moveClause r 9033 (sparseMask 0x141649) (by decide +kernel) fun h =>
  let h0 := neg h (eq2944 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed9034 (r : Model) : Yes (asgn r) (seeds 9034) :=
  moveClause r 9034 (sparseMask 0x1201649) (by decide +kernel) fun h =>
  let h0 := neg h (eq2944 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed9035 (r : Model) : Yes (asgn r) (seeds 9035) :=
  moveClause r 9035 (sparseMask 0x1b164b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2945 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed9036 (r : Model) : Yes (asgn r) (seeds 9036) :=
  moveClause r 9036 (sparseMask 0x1a164b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2945 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed9037 (r : Model) : Yes (asgn r) (seeds 9037) :=
  moveClause r 9037 (sparseMask 0x124164b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2945 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed9038 (r : Model) : Yes (asgn r) (seeds 9038) :=
  moveClause r 9038 (sparseMask 0x21164d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2946 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.1 h1

theorem seed9039 (r : Model) : Yes (asgn r) (seeds 9039) :=
  moveClause r 9039 (sparseMask 0x20164d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2946 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed9040 (r : Model) : Yes (asgn r) (seeds 9040) :=
  moveClause r 9040 (sparseMask 0x128164d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2946 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed9041 (r : Model) : Yes (asgn r) (seeds 9041) :=
  moveClause r 9041 (sparseMask 0x27164f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2947 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed9042 (r : Model) : Yes (asgn r) (seeds 9042) :=
  moveClause r 9042 (sparseMask 0x26164f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2947 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.2.1

theorem seed9043 (r : Model) : Yes (asgn r) (seeds 9043) :=
  moveClause r 9043 (sparseMask 0x12c164f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2947 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed9045 (r : Model) : Yes (asgn r) (seeds 9045) :=
  moveClause r 9045 (sparseMask 0x2d00710206) (by decide +kernel) fun h =>
  let h0 := neg h (eq24 r) rfl
  let h1 := neg h (eq58 r) rfl
  let h2 := pos h (eq260 r) rfl
  h2 ((r.q.mono 5 1 2 h0 (swap r 2 5 h1)))

theorem seed9046 (r : Model) : Yes (asgn r) (seeds 9046) :=
  moveClause r 9046 (sparseMask 0x2d02070377) (by decide +kernel) fun h =>
  let h0 := neg h (eq24 r) rfl
  let h1 := neg h (eq445 r) rfl
  let h2 := neg h (eq261 r) rfl
  r.q.route 5 1 2 h0 h1 h2

theorem seed9048 (r : Model) : Yes (asgn r) (seeds 9048) :=
  moveClause r 9048 (sparseMask 0xf1651) (by decide +kernel) fun h =>
  let h0 := neg h (eq2948 r) rfl
  let h1 := neg h (eq9 r) rfl
  h0.1 h1

theorem seed9049 (r : Model) : Yes (asgn r) (seeds 9049) :=
  moveClause r 9049 (sparseMask 0x901651) (by decide +kernel) fun h =>
  let h0 := neg h (eq2948 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed9050 (r : Model) : Yes (asgn r) (seeds 9050) :=
  moveClause r 9050 (sparseMask 0x11c1651) (by decide +kernel) fun h =>
  let h0 := neg h (eq2948 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2.2

theorem seed9051 (r : Model) : Yes (asgn r) (seeds 9051) :=
  moveClause r 9051 (sparseMask 0x151653) (by decide +kernel) fun h =>
  let h0 := neg h (eq2949 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.1 h1

theorem seed9052 (r : Model) : Yes (asgn r) (seeds 9052) :=
  moveClause r 9052 (sparseMask 0x941653) (by decide +kernel) fun h =>
  let h0 := neg h (eq2949 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed9053 (r : Model) : Yes (asgn r) (seeds 9053) :=
  moveClause r 9053 (sparseMask 0x1201653) (by decide +kernel) fun h =>
  let h0 := neg h (eq2949 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed9054 (r : Model) : Yes (asgn r) (seeds 9054) :=
  moveClause r 9054 (sparseMask 0x1b1655) (by decide +kernel) fun h =>
  let h0 := neg h (eq2950 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed9055 (r : Model) : Yes (asgn r) (seeds 9055) :=
  moveClause r 9055 (sparseMask 0x981655) (by decide +kernel) fun h =>
  let h0 := neg h (eq2950 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.1

theorem seed9056 (r : Model) : Yes (asgn r) (seeds 9056) :=
  moveClause r 9056 (sparseMask 0x1241655) (by decide +kernel) fun h =>
  let h0 := neg h (eq2950 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed9057 (r : Model) : Yes (asgn r) (seeds 9057) :=
  moveClause r 9057 (sparseMask 0x9c1657) (by decide +kernel) fun h =>
  let h0 := neg h (eq2951 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed9058 (r : Model) : Yes (asgn r) (seeds 9058) :=
  moveClause r 9058 (sparseMask 0x1281657) (by decide +kernel) fun h =>
  let h0 := neg h (eq2951 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed9059 (r : Model) : Yes (asgn r) (seeds 9059) :=
  moveClause r 9059 (sparseMask 0x271659) (by decide +kernel) fun h =>
  let h0 := neg h (eq2952 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed9060 (r : Model) : Yes (asgn r) (seeds 9060) :=
  moveClause r 9060 (sparseMask 0xa01659) (by decide +kernel) fun h =>
  let h0 := neg h (eq2952 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.1

theorem seed9061 (r : Model) : Yes (asgn r) (seeds 9061) :=
  moveClause r 9061 (sparseMask 0x12c1659) (by decide +kernel) fun h =>
  let h0 := neg h (eq2952 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed9063 (r : Model) : Yes (asgn r) (seeds 9063) :=
  moveClause r 9063 (sparseMask 0x2d00ab0228) (by decide +kernel) fun h =>
  let h0 := neg h (eq24 r) rfl
  let h1 := neg h (eq87 r) rfl
  let h2 := pos h (eq277 r) rfl
  h2 ((r.q.mono 5 1 3 h0 (swap r 3 5 h1)))

theorem seed9064 (r : Model) : Yes (asgn r) (seeds 9064) :=
  moveClause r 9064 (sparseMask 0x2d0229047f) (by decide +kernel) fun h =>
  let h0 := neg h (eq24 r) rfl
  let h1 := neg h (eq577 r) rfl
  let h2 := neg h (eq278 r) rfl
  r.q.route 5 1 3 h0 h1 h2

theorem seed9066 (r : Model) : Yes (asgn r) (seeds 9066) :=
  moveClause r 9066 (sparseMask 0xf165b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2953 r) rfl
  let h1 := neg h (eq9 r) rfl
  h0.1 h1

theorem seed9067 (r : Model) : Yes (asgn r) (seeds 9067) :=
  moveClause r 9067 (sparseMask 0xca165b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2953 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.1

theorem seed9068 (r : Model) : Yes (asgn r) (seeds 9068) :=
  moveClause r 9068 (sparseMask 0x11c165b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2953 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2.2

theorem seed9069 (r : Model) : Yes (asgn r) (seeds 9069) :=
  moveClause r 9069 (sparseMask 0x15165d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2954 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.1 h1

theorem seed9070 (r : Model) : Yes (asgn r) (seeds 9070) :=
  moveClause r 9070 (sparseMask 0xce165d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2954 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.1

theorem seed9071 (r : Model) : Yes (asgn r) (seeds 9071) :=
  moveClause r 9071 (sparseMask 0x120165d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2954 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed9072 (r : Model) : Yes (asgn r) (seeds 9072) :=
  moveClause r 9072 (sparseMask 0x1b165f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2955 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed9073 (r : Model) : Yes (asgn r) (seeds 9073) :=
  moveClause r 9073 (sparseMask 0xd2165f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2955 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.1

theorem seed9074 (r : Model) : Yes (asgn r) (seeds 9074) :=
  moveClause r 9074 (sparseMask 0x124165f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2955 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed9075 (r : Model) : Yes (asgn r) (seeds 9075) :=
  moveClause r 9075 (sparseMask 0x211661) (by decide +kernel) fun h =>
  let h0 := neg h (eq2956 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.1 h1

theorem seed9076 (r : Model) : Yes (asgn r) (seeds 9076) :=
  moveClause r 9076 (sparseMask 0xd61661) (by decide +kernel) fun h =>
  let h0 := neg h (eq2956 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.1

theorem seed9077 (r : Model) : Yes (asgn r) (seeds 9077) :=
  moveClause r 9077 (sparseMask 0x1281661) (by decide +kernel) fun h =>
  let h0 := neg h (eq2956 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed9078 (r : Model) : Yes (asgn r) (seeds 9078) :=
  moveClause r 9078 (sparseMask 0x271663) (by decide +kernel) fun h =>
  let h0 := neg h (eq2957 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed9079 (r : Model) : Yes (asgn r) (seeds 9079) :=
  moveClause r 9079 (sparseMask 0xda1663) (by decide +kernel) fun h =>
  let h0 := neg h (eq2957 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.1

theorem seed9080 (r : Model) : Yes (asgn r) (seeds 9080) :=
  moveClause r 9080 (sparseMask 0x12c1663) (by decide +kernel) fun h =>
  let h0 := neg h (eq2957 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed9082 (r : Model) : Yes (asgn r) (seeds 9082) :=
  moveClause r 9082 (sparseMask 0x2d00e5024a) (by decide +kernel) fun h =>
  let h0 := neg h (eq24 r) rfl
  let h1 := neg h (eq116 r) rfl
  let h2 := pos h (eq294 r) rfl
  h2 ((r.q.mono 5 1 4 h0 (swap r 4 5 h1)))

theorem seed9083 (r : Model) : Yes (asgn r) (seeds 9083) :=
  moveClause r 9083 (sparseMask 0x2d024b0581) (by decide +kernel) fun h =>
  let h0 := neg h (eq24 r) rfl
  let h1 := neg h (eq706 r) rfl
  let h2 := neg h (eq295 r) rfl
  r.q.route 5 1 4 h0 h1 h2

theorem seed9085 (r : Model) : Yes (asgn r) (seeds 9085) :=
  moveClause r 9085 (sparseMask 0x11c1665) (by decide +kernel) fun h =>
  let h0 := neg h (eq2958 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2.2

theorem seed9086 (r : Model) : Yes (asgn r) (seeds 9086) :=
  moveClause r 9086 (sparseMask 0x1081667) (by decide +kernel) fun h =>
  let h0 := neg h (eq2959 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.1

theorem seed9087 (r : Model) : Yes (asgn r) (seeds 9087) :=
  moveClause r 9087 (sparseMask 0x1201667) (by decide +kernel) fun h =>
  let h0 := neg h (eq2959 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed9088 (r : Model) : Yes (asgn r) (seeds 9088) :=
  moveClause r 9088 (sparseMask 0x10c1669) (by decide +kernel) fun h =>
  let h0 := neg h (eq2960 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.1

theorem seed9089 (r : Model) : Yes (asgn r) (seeds 9089) :=
  moveClause r 9089 (sparseMask 0x1241669) (by decide +kernel) fun h =>
  let h0 := neg h (eq2960 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed9090 (r : Model) : Yes (asgn r) (seeds 9090) :=
  moveClause r 9090 (sparseMask 0x128166b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2961 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed9091 (r : Model) : Yes (asgn r) (seeds 9091) :=
  moveClause r 9091 (sparseMask 0x12c166d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2962 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed9093 (r : Model) : Yes (asgn r) (seeds 9093) :=
  moveClause r 9093 (sparseMask 0x10002d011b) (by decide +kernel) fun h =>
  let h0 := neg h (eq24 r) rfl
  let h1 := neg h (eq143 r) rfl
  let h2 := pos h (eq9 r) rfl
  h2 ((r.q.mono 5 1 6 h0 h1))

theorem seed9094 (r : Model) : Yes (asgn r) (seeds 9094) :=
  moveClause r 9094 (sparseMask 0x1e302690687) (by decide +kernel) fun h =>
  let h0 := neg h (eq310 r) rfl
  let h1 := neg h (eq243 r) rfl
  let h2 := neg h (eq837 r) rfl
  r.q.triangle 5 1 6 h0 h1 h2

theorem seed9096 (r : Model) : Yes (asgn r) (seeds 9096) :=
  moveClause r 9096 (sparseMask 0x15166f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2963 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.1 h1

theorem seed9097 (r : Model) : Yes (asgn r) (seeds 9097) :=
  moveClause r 9097 (sparseMask 0x120166f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2963 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.1

theorem seed9098 (r : Model) : Yes (asgn r) (seeds 9098) :=
  moveClause r 9098 (sparseMask 0x15e166f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2963 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.2

theorem seed9099 (r : Model) : Yes (asgn r) (seeds 9099) :=
  moveClause r 9099 (sparseMask 0x1b1671) (by decide +kernel) fun h =>
  let h0 := neg h (eq2964 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed9100 (r : Model) : Yes (asgn r) (seeds 9100) :=
  moveClause r 9100 (sparseMask 0x1241671) (by decide +kernel) fun h =>
  let h0 := neg h (eq2964 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.1

theorem seed9101 (r : Model) : Yes (asgn r) (seeds 9101) :=
  moveClause r 9101 (sparseMask 0x1621671) (by decide +kernel) fun h =>
  let h0 := neg h (eq2964 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.2

theorem seed9102 (r : Model) : Yes (asgn r) (seeds 9102) :=
  moveClause r 9102 (sparseMask 0x211673) (by decide +kernel) fun h =>
  let h0 := neg h (eq2965 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.1 h1

theorem seed9103 (r : Model) : Yes (asgn r) (seeds 9103) :=
  moveClause r 9103 (sparseMask 0x1281673) (by decide +kernel) fun h =>
  let h0 := neg h (eq2965 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.1

theorem seed9104 (r : Model) : Yes (asgn r) (seeds 9104) :=
  moveClause r 9104 (sparseMask 0x1661673) (by decide +kernel) fun h =>
  let h0 := neg h (eq2965 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.2

theorem seed9105 (r : Model) : Yes (asgn r) (seeds 9105) :=
  moveClause r 9105 (sparseMask 0x271675) (by decide +kernel) fun h =>
  let h0 := neg h (eq2966 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed9106 (r : Model) : Yes (asgn r) (seeds 9106) :=
  moveClause r 9106 (sparseMask 0x12c1675) (by decide +kernel) fun h =>
  let h0 := neg h (eq2966 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.1

theorem seed9107 (r : Model) : Yes (asgn r) (seeds 9107) :=
  moveClause r 9107 (sparseMask 0x16a1675) (by decide +kernel) fun h =>
  let h0 := neg h (eq2966 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.2

theorem seed9109 (r : Model) : Yes (asgn r) (seeds 9109) :=
  moveClause r 9109 (sparseMask 0x16002d011f) (by decide +kernel) fun h =>
  let h0 := neg h (eq24 r) rfl
  let h1 := neg h (eq145 r) rfl
  let h2 := pos h (eq12 r) rfl
  h2 ((r.q.mono 5 1 7 h0 h1))

theorem seed9110 (r : Model) : Yes (asgn r) (seeds 9110) :=
  moveClause r 9110 (sparseMask 0x1e90269069d) (by decide +kernel) fun h =>
  let h0 := neg h (eq310 r) rfl
  let h1 := neg h (eq246 r) rfl
  let h2 := neg h (eq848 r) rfl
  r.q.triangle 5 1 7 h0 h1 h2

theorem seed9112 (r : Model) : Yes (asgn r) (seeds 9112) :=
  moveClause r 9112 (sparseMask 0x1b1677) (by decide +kernel) fun h =>
  let h0 := neg h (eq2967 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed9113 (r : Model) : Yes (asgn r) (seeds 9113) :=
  moveClause r 9113 (sparseMask 0x1241677) (by decide +kernel) fun h =>
  let h0 := neg h (eq2967 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.1

theorem seed9114 (r : Model) : Yes (asgn r) (seeds 9114) :=
  moveClause r 9114 (sparseMask 0x1841677) (by decide +kernel) fun h =>
  let h0 := neg h (eq2967 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed9115 (r : Model) : Yes (asgn r) (seeds 9115) :=
  moveClause r 9115 (sparseMask 0x211679) (by decide +kernel) fun h =>
  let h0 := neg h (eq2968 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.1 h1

theorem seed9116 (r : Model) : Yes (asgn r) (seeds 9116) :=
  moveClause r 9116 (sparseMask 0x1281679) (by decide +kernel) fun h =>
  let h0 := neg h (eq2968 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.1

theorem seed9117 (r : Model) : Yes (asgn r) (seeds 9117) :=
  moveClause r 9117 (sparseMask 0x1881679) (by decide +kernel) fun h =>
  let h0 := neg h (eq2968 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed9118 (r : Model) : Yes (asgn r) (seeds 9118) :=
  moveClause r 9118 (sparseMask 0x27167b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2969 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed9119 (r : Model) : Yes (asgn r) (seeds 9119) :=
  moveClause r 9119 (sparseMask 0x12c167b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2969 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.1

theorem seed9120 (r : Model) : Yes (asgn r) (seeds 9120) :=
  moveClause r 9120 (sparseMask 0x18c167b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2969 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed9122 (r : Model) : Yes (asgn r) (seeds 9122) :=
  moveClause r 9122 (sparseMask 0x1c002d0123) (by decide +kernel) fun h =>
  let h0 := neg h (eq24 r) rfl
  let h1 := neg h (eq147 r) rfl
  let h2 := pos h (eq15 r) rfl
  h2 ((r.q.mono 5 1 8 h0 h1))

theorem seed9123 (r : Model) : Yes (asgn r) (seeds 9123) :=
  moveClause r 9123 (sparseMask 0x2d02b10613) (by decide +kernel) fun h =>
  let h0 := neg h (eq24 r) rfl
  let h1 := neg h (eq779 r) rfl
  let h2 := neg h (eq346 r) rfl
  r.q.route 5 1 8 h0 h1 h2

theorem seed9125 (r : Model) : Yes (asgn r) (seeds 9125) :=
  moveClause r 9125 (sparseMask 0x128167d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2970 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.1

theorem seed9126 (r : Model) : Yes (asgn r) (seeds 9126) :=
  moveClause r 9126 (sparseMask 0x1a4167d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2970 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed9127 (r : Model) : Yes (asgn r) (seeds 9127) :=
  moveClause r 9127 (sparseMask 0x27167f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2971 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed9128 (r : Model) : Yes (asgn r) (seeds 9128) :=
  moveClause r 9128 (sparseMask 0x12c167f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2971 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.1

theorem seed9129 (r : Model) : Yes (asgn r) (seeds 9129) :=
  moveClause r 9129 (sparseMask 0x1a8167f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2971 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed9131 (r : Model) : Yes (asgn r) (seeds 9131) :=
  moveClause r 9131 (sparseMask 0x22002d0127) (by decide +kernel) fun h =>
  let h0 := neg h (eq24 r) rfl
  let h1 := neg h (eq149 r) rfl
  let h2 := pos h (eq18 r) rfl
  h2 ((r.q.mono 5 1 9 h0 h1))

theorem seed9132 (r : Model) : Yes (asgn r) (seeds 9132) :=
  moveClause r 9132 (sparseMask 0x2d02c50619) (by decide +kernel) fun h =>
  let h0 := neg h (eq24 r) rfl
  let h1 := neg h (eq782 r) rfl
  let h2 := neg h (eq356 r) rfl
  r.q.route 5 1 9 h0 h1 h2

theorem seed9133 (r : Model) : Yes (asgn r) (seeds 9133) :=
  moveClause r 9133 (sparseMask 0x1f5026906c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq310 r) rfl
  let h1 := neg h (eq252 r) rfl
  let h2 := neg h (eq867 r) rfl
  r.q.triangle 5 1 9 h0 h1 h2

theorem seed9135 (r : Model) : Yes (asgn r) (seeds 9135) :=
  moveClause r 9135 (sparseMask 0x271681) (by decide +kernel) fun h =>
  let h0 := neg h (eq2972 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed9136 (r : Model) : Yes (asgn r) (seeds 9136) :=
  moveClause r 9136 (sparseMask 0x12c1681) (by decide +kernel) fun h =>
  let h0 := neg h (eq2972 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.1

theorem seed9137 (r : Model) : Yes (asgn r) (seeds 9137) :=
  moveClause r 9137 (sparseMask 0x1be1681) (by decide +kernel) fun h =>
  let h0 := neg h (eq2972 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed9139 (r : Model) : Yes (asgn r) (seeds 9139) :=
  moveClause r 9139 (sparseMask 0x28002d012b) (by decide +kernel) fun h =>
  let h0 := neg h (eq24 r) rfl
  let h1 := neg h (eq151 r) rfl
  let h2 := pos h (eq21 r) rfl
  h2 ((r.q.mono 5 1 10 h0 h1))

theorem seed9140 (r : Model) : Yes (asgn r) (seeds 9140) :=
  moveClause r 9140 (sparseMask 0x2d02d5061f) (by decide +kernel) fun h =>
  let h0 := neg h (eq24 r) rfl
  let h1 := neg h (eq785 r) rfl
  let h2 := neg h (eq364 r) rfl
  r.q.route 5 1 10 h0 h1 h2

theorem seed9141 (r : Model) : Yes (asgn r) (seeds 9141) :=
  moveClause r 9141 (sparseMask 0x1fb026906d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq310 r) rfl
  let h1 := neg h (eq255 r) rfl
  let h2 := neg h (eq874 r) rfl
  r.q.triangle 5 1 10 h0 h1 h2

theorem seed9144 (r : Model) : Yes (asgn r) (seeds 9144) :=
  moveClause r 9144 (sparseMask 0x2f006e008b) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq25 r) rfl
  let h2 := pos h (eq56 r) rfl
  h2 (swap r 2 0 (r.q.mono 5 2 0 h0 (swap r 0 5 h1)))

theorem seed9145 (r : Model) : Yes (asgn r) (seeds 9145) :=
  moveClause r 9145 (sparseMask 0x6b008b0119) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq142 r) rfl
  let h2 := neg h (eq55 r) rfl
  r.q.route 5 2 0 h0 h1 h2

theorem seed9147 (r : Model) : Yes (asgn r) (seeds 9147) :=
  moveClause r 9147 (sparseMask 0xe1683) (by decide +kernel) fun h =>
  let h0 := neg h (eq2973 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed9148 (r : Model) : Yes (asgn r) (seeds 9148) :=
  moveClause r 9148 (sparseMask 0x11c1683) (by decide +kernel) fun h =>
  let h0 := neg h (eq2973 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2.2

theorem seed9149 (r : Model) : Yes (asgn r) (seeds 9149) :=
  moveClause r 9149 (sparseMask 0x141685) (by decide +kernel) fun h =>
  let h0 := neg h (eq2974 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed9150 (r : Model) : Yes (asgn r) (seeds 9150) :=
  moveClause r 9150 (sparseMask 0x1201685) (by decide +kernel) fun h =>
  let h0 := neg h (eq2974 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed9151 (r : Model) : Yes (asgn r) (seeds 9151) :=
  moveClause r 9151 (sparseMask 0x7d1687) (by decide +kernel) fun h =>
  let h0 := neg h (eq2975 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed9152 (r : Model) : Yes (asgn r) (seeds 9152) :=
  moveClause r 9152 (sparseMask 0x1a1687) (by decide +kernel) fun h =>
  let h0 := neg h (eq2975 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed9153 (r : Model) : Yes (asgn r) (seeds 9153) :=
  moveClause r 9153 (sparseMask 0x1241687) (by decide +kernel) fun h =>
  let h0 := neg h (eq2975 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed9154 (r : Model) : Yes (asgn r) (seeds 9154) :=
  moveClause r 9154 (sparseMask 0x811689) (by decide +kernel) fun h =>
  let h0 := neg h (eq2976 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed9155 (r : Model) : Yes (asgn r) (seeds 9155) :=
  moveClause r 9155 (sparseMask 0x201689) (by decide +kernel) fun h =>
  let h0 := neg h (eq2976 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed9156 (r : Model) : Yes (asgn r) (seeds 9156) :=
  moveClause r 9156 (sparseMask 0x1281689) (by decide +kernel) fun h =>
  let h0 := neg h (eq2976 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed9157 (r : Model) : Yes (asgn r) (seeds 9157) :=
  moveClause r 9157 (sparseMask 0x85168b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2977 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed9158 (r : Model) : Yes (asgn r) (seeds 9158) :=
  moveClause r 9158 (sparseMask 0x26168b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2977 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.2.1

theorem seed9159 (r : Model) : Yes (asgn r) (seeds 9159) :=
  moveClause r 9159 (sparseMask 0x12c168b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2977 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed9161 (r : Model) : Yes (asgn r) (seeds 9161) :=
  moveClause r 9161 (sparseMask 0x9008b0206) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq6 r) rfl
  let h2 := pos h (eq260 r) rfl
  h2 (swap r 2 1 (r.q.mono 5 2 1 h0 (swap r 1 5 h1)))

theorem seed9162 (r : Model) : Yes (asgn r) (seeds 9162) :=
  moveClause r 9162 (sparseMask 0x8b02030269) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq310 r) rfl
  let h2 := neg h (eq259 r) rfl
  r.q.route 5 2 1 h0 h1 h2

theorem seed9164 (r : Model) : Yes (asgn r) (seeds 9164) :=
  moveClause r 9164 (sparseMask 0x38168d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2978 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed9165 (r : Model) : Yes (asgn r) (seeds 9165) :=
  moveClause r 9165 (sparseMask 0x11c168d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2978 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2.2

theorem seed9166 (r : Model) : Yes (asgn r) (seeds 9166) :=
  moveClause r 9166 (sparseMask 0x79168f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2979 r) rfl
  let h1 := neg h (eq62 r) rfl
  h0.1 h1

theorem seed9167 (r : Model) : Yes (asgn r) (seeds 9167) :=
  moveClause r 9167 (sparseMask 0x42168f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2979 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed9168 (r : Model) : Yes (asgn r) (seeds 9168) :=
  moveClause r 9168 (sparseMask 0x120168f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2979 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed9169 (r : Model) : Yes (asgn r) (seeds 9169) :=
  moveClause r 9169 (sparseMask 0x7d1691) (by decide +kernel) fun h =>
  let h0 := neg h (eq2980 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed9170 (r : Model) : Yes (asgn r) (seeds 9170) :=
  moveClause r 9170 (sparseMask 0x4c1691) (by decide +kernel) fun h =>
  let h0 := neg h (eq2980 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed9171 (r : Model) : Yes (asgn r) (seeds 9171) :=
  moveClause r 9171 (sparseMask 0x1241691) (by decide +kernel) fun h =>
  let h0 := neg h (eq2980 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2.2

theorem seed9172 (r : Model) : Yes (asgn r) (seeds 9172) :=
  moveClause r 9172 (sparseMask 0x811693) (by decide +kernel) fun h =>
  let h0 := neg h (eq2981 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed9173 (r : Model) : Yes (asgn r) (seeds 9173) :=
  moveClause r 9173 (sparseMask 0x561693) (by decide +kernel) fun h =>
  let h0 := neg h (eq2981 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed9174 (r : Model) : Yes (asgn r) (seeds 9174) :=
  moveClause r 9174 (sparseMask 0x1281693) (by decide +kernel) fun h =>
  let h0 := neg h (eq2981 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2.2

theorem seed9175 (r : Model) : Yes (asgn r) (seeds 9175) :=
  moveClause r 9175 (sparseMask 0x851695) (by decide +kernel) fun h =>
  let h0 := neg h (eq2982 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed9176 (r : Model) : Yes (asgn r) (seeds 9176) :=
  moveClause r 9176 (sparseMask 0x601695) (by decide +kernel) fun h =>
  let h0 := neg h (eq2982 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed9177 (r : Model) : Yes (asgn r) (seeds 9177) :=
  moveClause r 9177 (sparseMask 0x12c1695) (by decide +kernel) fun h =>
  let h0 := neg h (eq2982 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2.2

theorem seed9179 (r : Model) : Yes (asgn r) (seeds 9179) :=
  moveClause r 9179 (sparseMask 0x8b00ab0336) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq87 r) rfl
  let h2 := pos h (eq412 r) rfl
  h2 ((r.q.mono 5 2 3 h0 (swap r 3 5 h1)))

end ElevenFiveSAT
