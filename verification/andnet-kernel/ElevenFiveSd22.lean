import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed3960 (r : Model) : Yes (asgn r) (seeds 3960) :=
  moveClause r 3960 (sparseMask 0x2109dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1264 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.1 h1

theorem seed3961 (r : Model) : Yes (asgn r) (seeds 3961) :=
  moveClause r 3961 (sparseMask 0x5809dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1264 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed3962 (r : Model) : Yes (asgn r) (seeds 3962) :=
  moveClause r 3962 (sparseMask 0x9c09dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1264 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.2

theorem seed3963 (r : Model) : Yes (asgn r) (seeds 3963) :=
  moveClause r 3963 (sparseMask 0x2709df) (by decide +kernel) fun h =>
  let h0 := neg h (eq1265 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed3964 (r : Model) : Yes (asgn r) (seeds 3964) :=
  moveClause r 3964 (sparseMask 0x6209df) (by decide +kernel) fun h =>
  let h0 := neg h (eq1265 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed3965 (r : Model) : Yes (asgn r) (seeds 3965) :=
  moveClause r 3965 (sparseMask 0xa009df) (by decide +kernel) fun h =>
  let h0 := neg h (eq1265 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.2

theorem seed3967 (r : Model) : Yes (asgn r) (seeds 3967) :=
  moveClause r 3967 (sparseMask 0x509e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1266 r) rfl
  let h1 := neg h (eq4 r) rfl
  h0.1 h1

theorem seed3968 (r : Model) : Yes (asgn r) (seeds 3968) :=
  moveClause r 3968 (sparseMask 0x3000609e2) (by decide +kernel) fun h =>
  let h0 := pos h (eq1266 r) rfl
  let h1 := pos h (eq4 r) rfl
  let h2 := neg h (eq3 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3969 (r : Model) : Yes (asgn r) (seeds 3969) :=
  moveClause r 3969 (sparseMask 0x20709e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1267 r) rfl
  let h1 := neg h (eq261 r) rfl
  h0.1 h1

theorem seed3970 (r : Model) : Yes (asgn r) (seeds 3970) :=
  moveClause r 3970 (sparseMask 0x20609e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1267 r) rfl
  let h1 := pos h (eq260 r) rfl
  h1 h0.2

theorem seed3971 (r : Model) : Yes (asgn r) (seeds 3971) :=
  moveClause r 3971 (sparseMask 0x205020809e4) (by decide +kernel) fun h =>
  let h0 := pos h (eq1267 r) rfl
  let h1 := pos h (eq261 r) rfl
  let h2 := neg h (eq260 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3972 (r : Model) : Yes (asgn r) (seeds 3972) :=
  moveClause r 3972 (sparseMask 0x6a09e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1268 r) rfl
  let h1 := pos h (eq54 r) rfl
  h1 h0.1

theorem seed3973 (r : Model) : Yes (asgn r) (seeds 3973) :=
  moveClause r 3973 (sparseMask 0x20209e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1268 r) rfl
  let h1 := pos h (eq258 r) rfl
  h1 h0.2

theorem seed3974 (r : Model) : Yes (asgn r) (seeds 3974) :=
  moveClause r 3974 (sparseMask 0x69020109e6) (by decide +kernel) fun h =>
  let h0 := pos h (eq1268 r) rfl
  let h1 := neg h (eq54 r) rfl
  let h2 := neg h (eq258 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3975 (r : Model) : Yes (asgn r) (seeds 3975) :=
  moveClause r 3975 (sparseMask 0x22409e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1269 r) rfl
  let h1 := pos h (eq275 r) rfl
  h1 h0.1

theorem seed3976 (r : Model) : Yes (asgn r) (seeds 3976) :=
  moveClause r 3976 (sparseMask 0x33209e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1269 r) rfl
  let h1 := pos h (eq410 r) rfl
  h1 h0.2

theorem seed3977 (r : Model) : Yes (asgn r) (seeds 3977) :=
  moveClause r 3977 (sparseMask 0x223033109e8) (by decide +kernel) fun h =>
  let h0 := pos h (eq1269 r) rfl
  let h1 := neg h (eq275 r) rfl
  let h2 := neg h (eq410 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3979 (r : Model) : Yes (asgn r) (seeds 3979) :=
  moveClause r 3979 (sparseMask 0xa509e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq84 r) rfl
  h0.1 h1

theorem seed3980 (r : Model) : Yes (asgn r) (seeds 3980) :=
  moveClause r 3980 (sparseMask 0xa809e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := pos h (eq85 r) rfl
  h1 h0.2

theorem seed3981 (r : Model) : Yes (asgn r) (seeds 3981) :=
  moveClause r 3981 (sparseMask 0xa600a709ea) (by decide +kernel) fun h =>
  let h0 := pos h (eq1270 r) rfl
  let h1 := pos h (eq84 r) rfl
  let h2 := neg h (eq85 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3982 (r : Model) : Yes (asgn r) (seeds 3982) :=
  moveClause r 3982 (sparseMask 0xde09eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1271 r) rfl
  let h1 := pos h (eq112 r) rfl
  h1 h0.1

theorem seed3983 (r : Model) : Yes (asgn r) (seeds 3983) :=
  moveClause r 3983 (sparseMask 0x42409eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1271 r) rfl
  let h1 := pos h (eq531 r) rfl
  h1 h0.2

theorem seed3984 (r : Model) : Yes (asgn r) (seeds 3984) :=
  moveClause r 3984 (sparseMask 0xdd042309ec) (by decide +kernel) fun h =>
  let h0 := pos h (eq1271 r) rfl
  let h1 := neg h (eq112 r) rfl
  let h2 := neg h (eq531 r) rfl
  h0 ⟨h1,h2⟩

theorem seed3986 (r : Model) : Yes (asgn r) (seeds 3986) :=
  moveClause r 3986 (sparseMask 0x909ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq1272 r) rfl
  let h1 := neg h (eq6 r) rfl
  h0.1 h1

theorem seed3987 (r : Model) : Yes (asgn r) (seeds 3987) :=
  moveClause r 3987 (sparseMask 0x3009ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq1272 r) rfl
  let h1 := pos h (eq25 r) rfl
  h1 h0.2.1

theorem seed3988 (r : Model) : Yes (asgn r) (seeds 3988) :=
  moveClause r 3988 (sparseMask 0xc609ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq1272 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.2

theorem seed3989 (r : Model) : Yes (asgn r) (seeds 3989) :=
  moveClause r 3989 (sparseMask 0xf09ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq1273 r) rfl
  let h1 := neg h (eq9 r) rfl
  h0.1 h1

theorem seed3990 (r : Model) : Yes (asgn r) (seeds 3990) :=
  moveClause r 3990 (sparseMask 0x3a09ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq1273 r) rfl
  let h1 := pos h (eq30 r) rfl
  h1 h0.2.1

theorem seed3991 (r : Model) : Yes (asgn r) (seeds 3991) :=
  moveClause r 3991 (sparseMask 0xca09ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq1273 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.2

theorem seed3992 (r : Model) : Yes (asgn r) (seeds 3992) :=
  moveClause r 3992 (sparseMask 0x1509f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1274 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.1 h1

theorem seed3993 (r : Model) : Yes (asgn r) (seeds 3993) :=
  moveClause r 3993 (sparseMask 0x4409f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1274 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2.1

theorem seed3994 (r : Model) : Yes (asgn r) (seeds 3994) :=
  moveClause r 3994 (sparseMask 0xce09f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1274 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.2

theorem seed3995 (r : Model) : Yes (asgn r) (seeds 3995) :=
  moveClause r 3995 (sparseMask 0x1b09f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1275 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed3996 (r : Model) : Yes (asgn r) (seeds 3996) :=
  moveClause r 3996 (sparseMask 0x4e09f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1275 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed3997 (r : Model) : Yes (asgn r) (seeds 3997) :=
  moveClause r 3997 (sparseMask 0xd209f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1275 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.2

theorem seed3998 (r : Model) : Yes (asgn r) (seeds 3998) :=
  moveClause r 3998 (sparseMask 0x2109f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1276 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.1 h1

theorem seed3999 (r : Model) : Yes (asgn r) (seeds 3999) :=
  moveClause r 3999 (sparseMask 0x5809f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1276 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed4000 (r : Model) : Yes (asgn r) (seeds 4000) :=
  moveClause r 4000 (sparseMask 0xd609f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1276 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.2

theorem seed4001 (r : Model) : Yes (asgn r) (seeds 4001) :=
  moveClause r 4001 (sparseMask 0x2709f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1277 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed4002 (r : Model) : Yes (asgn r) (seeds 4002) :=
  moveClause r 4002 (sparseMask 0x6209f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1277 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4003 (r : Model) : Yes (asgn r) (seeds 4003) :=
  moveClause r 4003 (sparseMask 0xda09f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1277 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.2

theorem seed4005 (r : Model) : Yes (asgn r) (seeds 4005) :=
  moveClause r 4005 (sparseMask 0x22909f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1278 r) rfl
  let h1 := neg h (eq278 r) rfl
  h0.1 h1

theorem seed4006 (r : Model) : Yes (asgn r) (seeds 4006) :=
  moveClause r 4006 (sparseMask 0x22809f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1278 r) rfl
  let h1 := pos h (eq277 r) rfl
  h1 h0.2

theorem seed4007 (r : Model) : Yes (asgn r) (seeds 4007) :=
  moveClause r 4007 (sparseMask 0x227022a09fa) (by decide +kernel) fun h =>
  let h0 := pos h (eq1278 r) rfl
  let h1 := pos h (eq278 r) rfl
  let h2 := neg h (eq277 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4008 (r : Model) : Yes (asgn r) (seeds 4008) :=
  moveClause r 4008 (sparseMask 0x24609fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1279 r) rfl
  let h1 := pos h (eq292 r) rfl
  h1 h0.1

theorem seed4009 (r : Model) : Yes (asgn r) (seeds 4009) :=
  moveClause r 4009 (sparseMask 0x44009fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1279 r) rfl
  let h1 := pos h (eq545 r) rfl
  h1 h0.2

theorem seed4010 (r : Model) : Yes (asgn r) (seeds 4010) :=
  moveClause r 4010 (sparseMask 0x245043f09fc) (by decide +kernel) fun h =>
  let h0 := pos h (eq1279 r) rfl
  let h1 := neg h (eq292 r) rfl
  let h2 := neg h (eq545 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4012 (r : Model) : Yes (asgn r) (seeds 4012) :=
  moveClause r 4012 (sparseMask 0x100e30247) (by decide +kernel) fun h =>
  let h0 := neg h (eq2 r) rfl
  let h1 := neg h (eq293 r) rfl
  let h2 := neg h (eq115 r) rfl
  r.q.triangle 0 1 4 h0 h1 h2

theorem seed4013 (r : Model) : Yes (asgn r) (seeds 4013) :=
  moveClause r 4013 (sparseMask 0xdf09fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq113 r) rfl
  h0.1 h1

theorem seed4014 (r : Model) : Yes (asgn r) (seeds 4014) :=
  moveClause r 4014 (sparseMask 0xe209fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := pos h (eq114 r) rfl
  h1 h0.2

theorem seed4015 (r : Model) : Yes (asgn r) (seeds 4015) :=
  moveClause r 4015 (sparseMask 0xe000e109fe) (by decide +kernel) fun h =>
  let h0 := pos h (eq1280 r) rfl
  let h1 := pos h (eq113 r) rfl
  let h2 := neg h (eq114 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4016 (r : Model) : Yes (asgn r) (seeds 4016) :=
  moveClause r 4016 (sparseMask 0x11809ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1281 r) rfl
  let h1 := pos h (eq141 r) rfl
  h1 h0.1

theorem seed4017 (r : Model) : Yes (asgn r) (seeds 4017) :=
  moveClause r 4017 (sparseMask 0x52c09ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1281 r) rfl
  let h1 := pos h (eq663 r) rfl
  h1 h0.2

theorem seed4018 (r : Model) : Yes (asgn r) (seeds 4018) :=
  moveClause r 4018 (sparseMask 0x117052b0a00) (by decide +kernel) fun h =>
  let h0 := pos h (eq1281 r) rfl
  let h1 := neg h (eq141 r) rfl
  let h2 := neg h (eq663 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4020 (r : Model) : Yes (asgn r) (seeds 4020) :=
  moveClause r 4020 (sparseMask 0x90a01) (by decide +kernel) fun h =>
  let h0 := neg h (eq1282 r) rfl
  let h1 := neg h (eq6 r) rfl
  h0.1 h1

theorem seed4021 (r : Model) : Yes (asgn r) (seeds 4021) :=
  moveClause r 4021 (sparseMask 0x300a01) (by decide +kernel) fun h =>
  let h0 := neg h (eq1282 r) rfl
  let h1 := pos h (eq25 r) rfl
  h1 h0.2.1

theorem seed4022 (r : Model) : Yes (asgn r) (seeds 4022) :=
  moveClause r 4022 (sparseMask 0x1000a01) (by decide +kernel) fun h =>
  let h0 := neg h (eq1282 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2.2

theorem seed4023 (r : Model) : Yes (asgn r) (seeds 4023) :=
  moveClause r 4023 (sparseMask 0xf0a03) (by decide +kernel) fun h =>
  let h0 := neg h (eq1283 r) rfl
  let h1 := neg h (eq9 r) rfl
  h0.1 h1

theorem seed4024 (r : Model) : Yes (asgn r) (seeds 4024) :=
  moveClause r 4024 (sparseMask 0x3a0a03) (by decide +kernel) fun h =>
  let h0 := neg h (eq1283 r) rfl
  let h1 := pos h (eq30 r) rfl
  h1 h0.2.1

theorem seed4025 (r : Model) : Yes (asgn r) (seeds 4025) :=
  moveClause r 4025 (sparseMask 0x1040a03) (by decide +kernel) fun h =>
  let h0 := neg h (eq1283 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.2

theorem seed4026 (r : Model) : Yes (asgn r) (seeds 4026) :=
  moveClause r 4026 (sparseMask 0x150a05) (by decide +kernel) fun h =>
  let h0 := neg h (eq1284 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.1 h1

theorem seed4027 (r : Model) : Yes (asgn r) (seeds 4027) :=
  moveClause r 4027 (sparseMask 0x440a05) (by decide +kernel) fun h =>
  let h0 := neg h (eq1284 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2.1

theorem seed4028 (r : Model) : Yes (asgn r) (seeds 4028) :=
  moveClause r 4028 (sparseMask 0x1080a05) (by decide +kernel) fun h =>
  let h0 := neg h (eq1284 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.2

theorem seed4029 (r : Model) : Yes (asgn r) (seeds 4029) :=
  moveClause r 4029 (sparseMask 0x1b0a07) (by decide +kernel) fun h =>
  let h0 := neg h (eq1285 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed4030 (r : Model) : Yes (asgn r) (seeds 4030) :=
  moveClause r 4030 (sparseMask 0x4e0a07) (by decide +kernel) fun h =>
  let h0 := neg h (eq1285 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed4031 (r : Model) : Yes (asgn r) (seeds 4031) :=
  moveClause r 4031 (sparseMask 0x10c0a07) (by decide +kernel) fun h =>
  let h0 := neg h (eq1285 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.2

theorem seed4032 (r : Model) : Yes (asgn r) (seeds 4032) :=
  moveClause r 4032 (sparseMask 0x210a09) (by decide +kernel) fun h =>
  let h0 := neg h (eq1286 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.1 h1

theorem seed4033 (r : Model) : Yes (asgn r) (seeds 4033) :=
  moveClause r 4033 (sparseMask 0x580a09) (by decide +kernel) fun h =>
  let h0 := neg h (eq1286 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed4034 (r : Model) : Yes (asgn r) (seeds 4034) :=
  moveClause r 4034 (sparseMask 0x1100a09) (by decide +kernel) fun h =>
  let h0 := neg h (eq1286 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.2

theorem seed4035 (r : Model) : Yes (asgn r) (seeds 4035) :=
  moveClause r 4035 (sparseMask 0x270a0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1287 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed4036 (r : Model) : Yes (asgn r) (seeds 4036) :=
  moveClause r 4036 (sparseMask 0x620a0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1287 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4037 (r : Model) : Yes (asgn r) (seeds 4037) :=
  moveClause r 4037 (sparseMask 0x1140a0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1287 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.2

theorem seed4039 (r : Model) : Yes (asgn r) (seeds 4039) :=
  moveClause r 4039 (sparseMask 0x24b0a0d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1288 r) rfl
  let h1 := neg h (eq295 r) rfl
  h0.1 h1

theorem seed4040 (r : Model) : Yes (asgn r) (seeds 4040) :=
  moveClause r 4040 (sparseMask 0x24a0a0d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1288 r) rfl
  let h1 := pos h (eq294 r) rfl
  h1 h0.2

theorem seed4041 (r : Model) : Yes (asgn r) (seeds 4041) :=
  moveClause r 4041 (sparseMask 0x249024c0a0e) (by decide +kernel) fun h =>
  let h0 := pos h (eq1288 r) rfl
  let h1 := pos h (eq295 r) rfl
  let h2 := neg h (eq294 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4042 (r : Model) : Yes (asgn r) (seeds 4042) :=
  moveClause r 4042 (sparseMask 0x2680a0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1289 r) rfl
  let h1 := pos h (eq309 r) rfl
  h1 h0.1

theorem seed4043 (r : Model) : Yes (asgn r) (seeds 4043) :=
  moveClause r 4043 (sparseMask 0x5480a0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1289 r) rfl
  let h1 := pos h (eq677 r) rfl
  h1 h0.2

theorem seed4044 (r : Model) : Yes (asgn r) (seeds 4044) :=
  moveClause r 4044 (sparseMask 0x26705470a10) (by decide +kernel) fun h =>
  let h0 := pos h (eq1289 r) rfl
  let h1 := neg h (eq309 r) rfl
  let h2 := neg h (eq677 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4046 (r : Model) : Yes (asgn r) (seeds 4046) :=
  moveClause r 4046 (sparseMask 0x1011901dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2 r) rfl
  let h1 := neg h (eq240 r) rfl
  let h2 := neg h (eq142 r) rfl
  r.q.triangle 0 1 5 h0 h1 h2

theorem seed4047 (r : Model) : Yes (asgn r) (seeds 4047) :=
  moveClause r 4047 (sparseMask 0x1460a11) (by decide +kernel) fun h =>
  let h0 := neg h (eq1290 r) rfl
  let h1 := pos h (eq164 r) rfl
  h1 h0.1

theorem seed4048 (r : Model) : Yes (asgn r) (seeds 4048) :=
  moveClause r 4048 (sparseMask 0x6260a11) (by decide +kernel) fun h =>
  let h0 := neg h (eq1290 r) rfl
  let h1 := pos h (eq788 r) rfl
  h1 h0.2

theorem seed4049 (r : Model) : Yes (asgn r) (seeds 4049) :=
  moveClause r 4049 (sparseMask 0x14506250a12) (by decide +kernel) fun h =>
  let h0 := pos h (eq1290 r) rfl
  let h1 := neg h (eq164 r) rfl
  let h2 := neg h (eq788 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4051 (r : Model) : Yes (asgn r) (seeds 4051) :=
  moveClause r 4051 (sparseMask 0xf0a13) (by decide +kernel) fun h =>
  let h0 := neg h (eq1291 r) rfl
  let h1 := neg h (eq9 r) rfl
  h0.1 h1

theorem seed4052 (r : Model) : Yes (asgn r) (seeds 4052) :=
  moveClause r 4052 (sparseMask 0x3a0a13) (by decide +kernel) fun h =>
  let h0 := neg h (eq1291 r) rfl
  let h1 := pos h (eq30 r) rfl
  h1 h0.2.1

theorem seed4053 (r : Model) : Yes (asgn r) (seeds 4053) :=
  moveClause r 4053 (sparseMask 0x1320a13) (by decide +kernel) fun h =>
  let h0 := neg h (eq1291 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.2

theorem seed4054 (r : Model) : Yes (asgn r) (seeds 4054) :=
  moveClause r 4054 (sparseMask 0x150a15) (by decide +kernel) fun h =>
  let h0 := neg h (eq1292 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.1 h1

theorem seed4055 (r : Model) : Yes (asgn r) (seeds 4055) :=
  moveClause r 4055 (sparseMask 0x440a15) (by decide +kernel) fun h =>
  let h0 := neg h (eq1292 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2.1

theorem seed4056 (r : Model) : Yes (asgn r) (seeds 4056) :=
  moveClause r 4056 (sparseMask 0x1360a15) (by decide +kernel) fun h =>
  let h0 := neg h (eq1292 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.2

theorem seed4057 (r : Model) : Yes (asgn r) (seeds 4057) :=
  moveClause r 4057 (sparseMask 0x1b0a17) (by decide +kernel) fun h =>
  let h0 := neg h (eq1293 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed4058 (r : Model) : Yes (asgn r) (seeds 4058) :=
  moveClause r 4058 (sparseMask 0x4e0a17) (by decide +kernel) fun h =>
  let h0 := neg h (eq1293 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed4059 (r : Model) : Yes (asgn r) (seeds 4059) :=
  moveClause r 4059 (sparseMask 0x13a0a17) (by decide +kernel) fun h =>
  let h0 := neg h (eq1293 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.2

theorem seed4060 (r : Model) : Yes (asgn r) (seeds 4060) :=
  moveClause r 4060 (sparseMask 0x210a19) (by decide +kernel) fun h =>
  let h0 := neg h (eq1294 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.1 h1

theorem seed4061 (r : Model) : Yes (asgn r) (seeds 4061) :=
  moveClause r 4061 (sparseMask 0x580a19) (by decide +kernel) fun h =>
  let h0 := neg h (eq1294 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed4062 (r : Model) : Yes (asgn r) (seeds 4062) :=
  moveClause r 4062 (sparseMask 0x13e0a19) (by decide +kernel) fun h =>
  let h0 := neg h (eq1294 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.2

theorem seed4063 (r : Model) : Yes (asgn r) (seeds 4063) :=
  moveClause r 4063 (sparseMask 0x620a1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1295 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4064 (r : Model) : Yes (asgn r) (seeds 4064) :=
  moveClause r 4064 (sparseMask 0x1420a1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1295 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.2

theorem seed4066 (r : Model) : Yes (asgn r) (seeds 4066) :=
  moveClause r 4066 (sparseMask 0x2690a1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1296 r) rfl
  let h1 := neg h (eq310 r) rfl
  h0.1 h1

theorem seed4067 (r : Model) : Yes (asgn r) (seeds 4067) :=
  moveClause r 4067 (sparseMask 0xa0a1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1296 r) rfl
  let h1 := pos h (eq6 r) rfl
  h1 h0.2

theorem seed4068 (r : Model) : Yes (asgn r) (seeds 4068) :=
  moveClause r 4068 (sparseMask 0x9026a0a1e) (by decide +kernel) fun h =>
  let h0 := pos h (eq1296 r) rfl
  let h1 := pos h (eq310 r) rfl
  let h2 := neg h (eq6 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4069 (r : Model) : Yes (asgn r) (seeds 4069) :=
  moveClause r 4069 (sparseMask 0x2820a1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1297 r) rfl
  let h1 := pos h (eq322 r) rfl
  h1 h0.1

theorem seed4070 (r : Model) : Yes (asgn r) (seeds 4070) :=
  moveClause r 4070 (sparseMask 0x63e0a1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1297 r) rfl
  let h1 := pos h (eq800 r) rfl
  h1 h0.2

theorem seed4071 (r : Model) : Yes (asgn r) (seeds 4071) :=
  moveClause r 4071 (sparseMask 0x281063d0a20) (by decide +kernel) fun h =>
  let h0 := pos h (eq1297 r) rfl
  let h1 := neg h (eq322 r) rfl
  let h2 := neg h (eq800 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4073 (r : Model) : Yes (asgn r) (seeds 4073) :=
  moveClause r 4073 (sparseMask 0x1014701e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2 r) rfl
  let h1 := neg h (eq243 r) rfl
  let h2 := neg h (eq165 r) rfl
  r.q.triangle 0 1 6 h0 h1 h2

theorem seed4074 (r : Model) : Yes (asgn r) (seeds 4074) :=
  moveClause r 4074 (sparseMask 0x16e0a21) (by decide +kernel) fun h =>
  let h0 := neg h (eq1298 r) rfl
  let h1 := pos h (eq184 r) rfl
  h1 h0.1

theorem seed4075 (r : Model) : Yes (asgn r) (seeds 4075) :=
  moveClause r 4075 (sparseMask 0x7040a21) (by decide +kernel) fun h =>
  let h0 := neg h (eq1298 r) rfl
  let h1 := pos h (eq899 r) rfl
  h1 h0.2

theorem seed4076 (r : Model) : Yes (asgn r) (seeds 4076) :=
  moveClause r 4076 (sparseMask 0x16d07030a22) (by decide +kernel) fun h =>
  let h0 := pos h (eq1298 r) rfl
  let h1 := neg h (eq184 r) rfl
  let h2 := neg h (eq899 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4078 (r : Model) : Yes (asgn r) (seeds 4078) :=
  moveClause r 4078 (sparseMask 0x150a23) (by decide +kernel) fun h =>
  let h0 := neg h (eq1299 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.1 h1

theorem seed4079 (r : Model) : Yes (asgn r) (seeds 4079) :=
  moveClause r 4079 (sparseMask 0x440a23) (by decide +kernel) fun h =>
  let h0 := neg h (eq1299 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2.1

theorem seed4080 (r : Model) : Yes (asgn r) (seeds 4080) :=
  moveClause r 4080 (sparseMask 0x15e0a23) (by decide +kernel) fun h =>
  let h0 := neg h (eq1299 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.2

theorem seed4081 (r : Model) : Yes (asgn r) (seeds 4081) :=
  moveClause r 4081 (sparseMask 0x1b0a25) (by decide +kernel) fun h =>
  let h0 := neg h (eq1300 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed4082 (r : Model) : Yes (asgn r) (seeds 4082) :=
  moveClause r 4082 (sparseMask 0x4e0a25) (by decide +kernel) fun h =>
  let h0 := neg h (eq1300 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed4083 (r : Model) : Yes (asgn r) (seeds 4083) :=
  moveClause r 4083 (sparseMask 0x1620a25) (by decide +kernel) fun h =>
  let h0 := neg h (eq1300 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.2

theorem seed4084 (r : Model) : Yes (asgn r) (seeds 4084) :=
  moveClause r 4084 (sparseMask 0x210a27) (by decide +kernel) fun h =>
  let h0 := neg h (eq1301 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.1 h1

theorem seed4085 (r : Model) : Yes (asgn r) (seeds 4085) :=
  moveClause r 4085 (sparseMask 0x580a27) (by decide +kernel) fun h =>
  let h0 := neg h (eq1301 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed4086 (r : Model) : Yes (asgn r) (seeds 4086) :=
  moveClause r 4086 (sparseMask 0x1660a27) (by decide +kernel) fun h =>
  let h0 := neg h (eq1301 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.2

theorem seed4087 (r : Model) : Yes (asgn r) (seeds 4087) :=
  moveClause r 4087 (sparseMask 0x270a29) (by decide +kernel) fun h =>
  let h0 := neg h (eq1302 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed4088 (r : Model) : Yes (asgn r) (seeds 4088) :=
  moveClause r 4088 (sparseMask 0x620a29) (by decide +kernel) fun h =>
  let h0 := neg h (eq1302 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4089 (r : Model) : Yes (asgn r) (seeds 4089) :=
  moveClause r 4089 (sparseMask 0x16a0a29) (by decide +kernel) fun h =>
  let h0 := neg h (eq1302 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.2

theorem seed4091 (r : Model) : Yes (asgn r) (seeds 4091) :=
  moveClause r 4091 (sparseMask 0x2830a2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1303 r) rfl
  let h1 := neg h (eq323 r) rfl
  h0.1 h1

theorem seed4092 (r : Model) : Yes (asgn r) (seeds 4092) :=
  moveClause r 4092 (sparseMask 0x100a2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1303 r) rfl
  let h1 := pos h (eq9 r) rfl
  h1 h0.2

theorem seed4093 (r : Model) : Yes (asgn r) (seeds 4093) :=
  moveClause r 4093 (sparseMask 0xf02840a2c) (by decide +kernel) fun h =>
  let h0 := pos h (eq1303 r) rfl
  let h1 := pos h (eq323 r) rfl
  let h2 := neg h (eq9 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4094 (r : Model) : Yes (asgn r) (seeds 4094) :=
  moveClause r 4094 (sparseMask 0x29a0a2d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1304 r) rfl
  let h1 := pos h (eq334 r) rfl
  h1 h0.1

theorem seed4095 (r : Model) : Yes (asgn r) (seeds 4095) :=
  moveClause r 4095 (sparseMask 0x71a0a2d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1304 r) rfl
  let h1 := pos h (eq910 r) rfl
  h1 h0.2

theorem seed4096 (r : Model) : Yes (asgn r) (seeds 4096) :=
  moveClause r 4096 (sparseMask 0x29907190a2e) (by decide +kernel) fun h =>
  let h0 := pos h (eq1304 r) rfl
  let h1 := neg h (eq334 r) rfl
  let h2 := neg h (eq910 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4098 (r : Model) : Yes (asgn r) (seeds 4098) :=
  moveClause r 4098 (sparseMask 0x1016f01e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2 r) rfl
  let h1 := neg h (eq246 r) rfl
  let h2 := neg h (eq185 r) rfl
  r.q.triangle 0 1 7 h0 h1 h2

theorem seed4099 (r : Model) : Yes (asgn r) (seeds 4099) :=
  moveClause r 4099 (sparseMask 0x1900a2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1305 r) rfl
  let h1 := pos h (eq201 r) rfl
  h1 h0.1

theorem seed4100 (r : Model) : Yes (asgn r) (seeds 4100) :=
  moveClause r 4100 (sparseMask 0x7cc0a2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1305 r) rfl
  let h1 := pos h (eq999 r) rfl
  h1 h0.2

theorem seed4101 (r : Model) : Yes (asgn r) (seeds 4101) :=
  moveClause r 4101 (sparseMask 0x18f07cb0a30) (by decide +kernel) fun h =>
  let h0 := pos h (eq1305 r) rfl
  let h1 := neg h (eq201 r) rfl
  let h2 := neg h (eq999 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4103 (r : Model) : Yes (asgn r) (seeds 4103) :=
  moveClause r 4103 (sparseMask 0x1b0a31) (by decide +kernel) fun h =>
  let h0 := neg h (eq1306 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed4104 (r : Model) : Yes (asgn r) (seeds 4104) :=
  moveClause r 4104 (sparseMask 0x4e0a31) (by decide +kernel) fun h =>
  let h0 := neg h (eq1306 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed4105 (r : Model) : Yes (asgn r) (seeds 4105) :=
  moveClause r 4105 (sparseMask 0x1840a31) (by decide +kernel) fun h =>
  let h0 := neg h (eq1306 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed4106 (r : Model) : Yes (asgn r) (seeds 4106) :=
  moveClause r 4106 (sparseMask 0x210a33) (by decide +kernel) fun h =>
  let h0 := neg h (eq1307 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.1 h1

theorem seed4107 (r : Model) : Yes (asgn r) (seeds 4107) :=
  moveClause r 4107 (sparseMask 0x580a33) (by decide +kernel) fun h =>
  let h0 := neg h (eq1307 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed4108 (r : Model) : Yes (asgn r) (seeds 4108) :=
  moveClause r 4108 (sparseMask 0x1880a33) (by decide +kernel) fun h =>
  let h0 := neg h (eq1307 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed4109 (r : Model) : Yes (asgn r) (seeds 4109) :=
  moveClause r 4109 (sparseMask 0x620a35) (by decide +kernel) fun h =>
  let h0 := neg h (eq1308 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4110 (r : Model) : Yes (asgn r) (seeds 4110) :=
  moveClause r 4110 (sparseMask 0x18c0a35) (by decide +kernel) fun h =>
  let h0 := neg h (eq1308 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed4112 (r : Model) : Yes (asgn r) (seeds 4112) :=
  moveClause r 4112 (sparseMask 0x29b0a37) (by decide +kernel) fun h =>
  let h0 := neg h (eq1309 r) rfl
  let h1 := neg h (eq335 r) rfl
  h0.1 h1

theorem seed4113 (r : Model) : Yes (asgn r) (seeds 4113) :=
  moveClause r 4113 (sparseMask 0x160a37) (by decide +kernel) fun h =>
  let h0 := neg h (eq1309 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2

theorem seed4114 (r : Model) : Yes (asgn r) (seeds 4114) :=
  moveClause r 4114 (sparseMask 0x15029c0a38) (by decide +kernel) fun h =>
  let h0 := pos h (eq1309 r) rfl
  let h1 := pos h (eq335 r) rfl
  let h2 := neg h (eq12 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4115 (r : Model) : Yes (asgn r) (seeds 4115) :=
  moveClause r 4115 (sparseMask 0x2b00a39) (by decide +kernel) fun h =>
  let h0 := neg h (eq1310 r) rfl
  let h1 := pos h (eq345 r) rfl
  h1 h0.1

theorem seed4116 (r : Model) : Yes (asgn r) (seeds 4116) :=
  moveClause r 4116 (sparseMask 0x7e00a39) (by decide +kernel) fun h =>
  let h0 := neg h (eq1310 r) rfl
  let h1 := pos h (eq1009 r) rfl
  h1 h0.2

theorem seed4117 (r : Model) : Yes (asgn r) (seeds 4117) :=
  moveClause r 4117 (sparseMask 0x2af07df0a3a) (by decide +kernel) fun h =>
  let h0 := pos h (eq1310 r) rfl
  let h1 := neg h (eq345 r) rfl
  let h2 := neg h (eq1009 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4119 (r : Model) : Yes (asgn r) (seeds 4119) :=
  moveClause r 4119 (sparseMask 0x1019101ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq2 r) rfl
  let h1 := neg h (eq249 r) rfl
  let h2 := neg h (eq202 r) rfl
  r.q.triangle 0 1 8 h0 h1 h2

theorem seed4120 (r : Model) : Yes (asgn r) (seeds 4120) :=
  moveClause r 4120 (sparseMask 0x1ac0a3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1311 r) rfl
  let h1 := pos h (eq215 r) rfl
  h1 h0.1

theorem seed4121 (r : Model) : Yes (asgn r) (seeds 4121) :=
  moveClause r 4121 (sparseMask 0x87e0a3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1311 r) rfl
  let h1 := pos h (eq1088 r) rfl
  h1 h0.2

theorem seed4122 (r : Model) : Yes (asgn r) (seeds 4122) :=
  moveClause r 4122 (sparseMask 0x1ab087d0a3c) (by decide +kernel) fun h =>
  let h0 := pos h (eq1311 r) rfl
  let h1 := neg h (eq215 r) rfl
  let h2 := neg h (eq1088 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4124 (r : Model) : Yes (asgn r) (seeds 4124) :=
  moveClause r 4124 (sparseMask 0x210a3d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1312 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.1 h1

theorem seed4125 (r : Model) : Yes (asgn r) (seeds 4125) :=
  moveClause r 4125 (sparseMask 0x580a3d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1312 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed4126 (r : Model) : Yes (asgn r) (seeds 4126) :=
  moveClause r 4126 (sparseMask 0x1a40a3d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1312 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed4127 (r : Model) : Yes (asgn r) (seeds 4127) :=
  moveClause r 4127 (sparseMask 0x270a3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1313 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed4128 (r : Model) : Yes (asgn r) (seeds 4128) :=
  moveClause r 4128 (sparseMask 0x620a3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1313 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4129 (r : Model) : Yes (asgn r) (seeds 4129) :=
  moveClause r 4129 (sparseMask 0x1a80a3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1313 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed4131 (r : Model) : Yes (asgn r) (seeds 4131) :=
  moveClause r 4131 (sparseMask 0x2b10a41) (by decide +kernel) fun h =>
  let h0 := neg h (eq1314 r) rfl
  let h1 := neg h (eq346 r) rfl
  h0.1 h1

theorem seed4132 (r : Model) : Yes (asgn r) (seeds 4132) :=
  moveClause r 4132 (sparseMask 0x1c0a41) (by decide +kernel) fun h =>
  let h0 := neg h (eq1314 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2

theorem seed4133 (r : Model) : Yes (asgn r) (seeds 4133) :=
  moveClause r 4133 (sparseMask 0x1b02b20a42) (by decide +kernel) fun h =>
  let h0 := pos h (eq1314 r) rfl
  let h1 := pos h (eq346 r) rfl
  let h2 := neg h (eq15 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4134 (r : Model) : Yes (asgn r) (seeds 4134) :=
  moveClause r 4134 (sparseMask 0x2c40a43) (by decide +kernel) fun h =>
  let h0 := neg h (eq1315 r) rfl
  let h1 := pos h (eq355 r) rfl
  h1 h0.1

theorem seed4135 (r : Model) : Yes (asgn r) (seeds 4135) :=
  moveClause r 4135 (sparseMask 0x8900a43) (by decide +kernel) fun h =>
  let h0 := neg h (eq1315 r) rfl
  let h1 := pos h (eq1097 r) rfl
  h1 h0.2

theorem seed4136 (r : Model) : Yes (asgn r) (seeds 4136) :=
  moveClause r 4136 (sparseMask 0x2c3088f0a44) (by decide +kernel) fun h =>
  let h0 := pos h (eq1315 r) rfl
  let h1 := neg h (eq355 r) rfl
  let h2 := neg h (eq1097 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4138 (r : Model) : Yes (asgn r) (seeds 4138) :=
  moveClause r 4138 (sparseMask 0x101ad01f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2 r) rfl
  let h1 := neg h (eq252 r) rfl
  let h2 := neg h (eq216 r) rfl
  r.q.triangle 0 1 9 h0 h1 h2

theorem seed4139 (r : Model) : Yes (asgn r) (seeds 4139) :=
  moveClause r 4139 (sparseMask 0x1bf0a45) (by decide +kernel) fun h =>
  let h0 := neg h (eq1316 r) rfl
  let h1 := neg h (eq225 r) rfl
  h0.1 h1

end ElevenFiveSAT
