import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed4140 (r : Model) : Yes (asgn r) (seeds 4140) :=
  moveClause r 4140 (sparseMask 0x9140a45) (by decide +kernel) fun h =>
  let h0 := neg h (eq1316 r) rfl
  let h1 := pos h (eq1163 r) rfl
  h1 h0.2

theorem seed4141 (r : Model) : Yes (asgn r) (seeds 4141) :=
  moveClause r 4141 (sparseMask 0x1c009130a46) (by decide +kernel) fun h =>
  let h0 := pos h (eq1316 r) rfl
  let h1 := pos h (eq225 r) rfl
  let h2 := neg h (eq1163 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4143 (r : Model) : Yes (asgn r) (seeds 4143) :=
  moveClause r 4143 (sparseMask 0x270a47) (by decide +kernel) fun h =>
  let h0 := neg h (eq1317 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed4144 (r : Model) : Yes (asgn r) (seeds 4144) :=
  moveClause r 4144 (sparseMask 0x620a47) (by decide +kernel) fun h =>
  let h0 := neg h (eq1317 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4145 (r : Model) : Yes (asgn r) (seeds 4145) :=
  moveClause r 4145 (sparseMask 0x1be0a47) (by decide +kernel) fun h =>
  let h0 := neg h (eq1317 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed4147 (r : Model) : Yes (asgn r) (seeds 4147) :=
  moveClause r 4147 (sparseMask 0x2c50a49) (by decide +kernel) fun h =>
  let h0 := neg h (eq1318 r) rfl
  let h1 := neg h (eq356 r) rfl
  h0.1 h1

theorem seed4148 (r : Model) : Yes (asgn r) (seeds 4148) :=
  moveClause r 4148 (sparseMask 0x220a49) (by decide +kernel) fun h =>
  let h0 := neg h (eq1318 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2

theorem seed4149 (r : Model) : Yes (asgn r) (seeds 4149) :=
  moveClause r 4149 (sparseMask 0x2102c60a4a) (by decide +kernel) fun h =>
  let h0 := pos h (eq1318 r) rfl
  let h1 := pos h (eq356 r) rfl
  let h2 := neg h (eq18 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4150 (r : Model) : Yes (asgn r) (seeds 4150) :=
  moveClause r 4150 (sparseMask 0x2d30a4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1319 r) rfl
  let h1 := neg h (eq363 r) rfl
  h0.1 h1

theorem seed4151 (r : Model) : Yes (asgn r) (seeds 4151) :=
  moveClause r 4151 (sparseMask 0x9220a4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1319 r) rfl
  let h1 := pos h (eq1170 r) rfl
  h1 h0.2

theorem seed4152 (r : Model) : Yes (asgn r) (seeds 4152) :=
  moveClause r 4152 (sparseMask 0x2d409210a4c) (by decide +kernel) fun h =>
  let h0 := pos h (eq1319 r) rfl
  let h1 := pos h (eq363 r) rfl
  let h2 := neg h (eq1170 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4156 (r : Model) : Yes (asgn r) (seeds 4156) :=
  moveClause r 4156 (sparseMask 0x2d50a4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1320 r) rfl
  let h1 := neg h (eq364 r) rfl
  h0.1 h1

theorem seed4157 (r : Model) : Yes (asgn r) (seeds 4157) :=
  moveClause r 4157 (sparseMask 0x280a4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1320 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2

theorem seed4158 (r : Model) : Yes (asgn r) (seeds 4158) :=
  moveClause r 4158 (sparseMask 0x2702d60a4e) (by decide +kernel) fun h =>
  let h0 := pos h (eq1320 r) rfl
  let h1 := pos h (eq364 r) rfl
  let h2 := neg h (eq21 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4160 (r : Model) : Yes (asgn r) (seeds 4160) :=
  moveClause r 4160 (sparseMask 0x10a4f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq2 r) rfl
  h0.1 h1

theorem seed4161 (r : Model) : Yes (asgn r) (seeds 4161) :=
  moveClause r 4161 (sparseMask 0x200030a50) (by decide +kernel) fun h =>
  let h0 := pos h (eq1321 r) rfl
  let h1 := pos h (eq2 r) rfl
  let h2 := neg h (eq3 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4163 (r : Model) : Yes (asgn r) (seeds 4163) :=
  moveClause r 4163 (sparseMask 0x710a51) (by decide +kernel) fun h =>
  let h0 := neg h (eq1322 r) rfl
  let h1 := neg h (eq58 r) rfl
  h0.1 h1

theorem seed4164 (r : Model) : Yes (asgn r) (seeds 4164) :=
  moveClause r 4164 (sparseMask 0x2e0a51) (by decide +kernel) fun h =>
  let h0 := neg h (eq1322 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed4165 (r : Model) : Yes (asgn r) (seeds 4165) :=
  moveClause r 4165 (sparseMask 0x380a53) (by decide +kernel) fun h =>
  let h0 := neg h (eq1323 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed4166 (r : Model) : Yes (asgn r) (seeds 4166) :=
  moveClause r 4166 (sparseMask 0x3a0a53) (by decide +kernel) fun h =>
  let h0 := neg h (eq1323 r) rfl
  let h1 := pos h (eq30 r) rfl
  h1 h0.2.2

theorem seed4167 (r : Model) : Yes (asgn r) (seeds 4167) :=
  moveClause r 4167 (sparseMask 0x420a55) (by decide +kernel) fun h =>
  let h0 := neg h (eq1324 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed4168 (r : Model) : Yes (asgn r) (seeds 4168) :=
  moveClause r 4168 (sparseMask 0x440a55) (by decide +kernel) fun h =>
  let h0 := neg h (eq1324 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2.2

theorem seed4169 (r : Model) : Yes (asgn r) (seeds 4169) :=
  moveClause r 4169 (sparseMask 0x7d0a57) (by decide +kernel) fun h =>
  let h0 := neg h (eq1325 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed4170 (r : Model) : Yes (asgn r) (seeds 4170) :=
  moveClause r 4170 (sparseMask 0x4c0a57) (by decide +kernel) fun h =>
  let h0 := neg h (eq1325 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed4171 (r : Model) : Yes (asgn r) (seeds 4171) :=
  moveClause r 4171 (sparseMask 0x4e0a57) (by decide +kernel) fun h =>
  let h0 := neg h (eq1325 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.2

theorem seed4172 (r : Model) : Yes (asgn r) (seeds 4172) :=
  moveClause r 4172 (sparseMask 0x810a59) (by decide +kernel) fun h =>
  let h0 := neg h (eq1326 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed4173 (r : Model) : Yes (asgn r) (seeds 4173) :=
  moveClause r 4173 (sparseMask 0x560a59) (by decide +kernel) fun h =>
  let h0 := neg h (eq1326 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed4174 (r : Model) : Yes (asgn r) (seeds 4174) :=
  moveClause r 4174 (sparseMask 0x580a59) (by decide +kernel) fun h =>
  let h0 := neg h (eq1326 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.2

theorem seed4175 (r : Model) : Yes (asgn r) (seeds 4175) :=
  moveClause r 4175 (sparseMask 0x850a5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1327 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed4176 (r : Model) : Yes (asgn r) (seeds 4176) :=
  moveClause r 4176 (sparseMask 0x600a5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1327 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed4177 (r : Model) : Yes (asgn r) (seeds 4177) :=
  moveClause r 4177 (sparseMask 0x620a5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1327 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.2

theorem seed4179 (r : Model) : Yes (asgn r) (seeds 4179) :=
  moveClause r 4179 (sparseMask 0x6f0a5d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1328 r) rfl
  let h1 := neg h (eq57 r) rfl
  h0.1 h1

theorem seed4180 (r : Model) : Yes (asgn r) (seeds 4180) :=
  moveClause r 4180 (sparseMask 0x6e0a5d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1328 r) rfl
  let h1 := pos h (eq56 r) rfl
  h1 h0.2

theorem seed4181 (r : Model) : Yes (asgn r) (seeds 4181) :=
  moveClause r 4181 (sparseMask 0x6d00700a5e) (by decide +kernel) fun h =>
  let h0 := pos h (eq1328 r) rfl
  let h1 := pos h (eq57 r) rfl
  let h2 := neg h (eq56 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4182 (r : Model) : Yes (asgn r) (seeds 4182) :=
  moveClause r 4182 (sparseMask 0x2030a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq259 r) rfl
  h0.1 h1

theorem seed4183 (r : Model) : Yes (asgn r) (seeds 4183) :=
  moveClause r 4183 (sparseMask 0x2060a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := pos h (eq260 r) rfl
  h1 h0.2

theorem seed4184 (r : Model) : Yes (asgn r) (seeds 4184) :=
  moveClause r 4184 (sparseMask 0x20402050a60) (by decide +kernel) fun h =>
  let h0 := pos h (eq1329 r) rfl
  let h1 := pos h (eq259 r) rfl
  let h2 := neg h (eq260 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4186 (r : Model) : Yes (asgn r) (seeds 4186) :=
  moveClause r 4186 (sparseMask 0x6b00a90333) (by decide +kernel) fun h =>
  let h0 := neg h (eq55 r) rfl
  let h1 := neg h (eq411 r) rfl
  let h2 := neg h (eq86 r) rfl
  r.q.triangle 0 2 3 h0 h1 h2

theorem seed4188 (r : Model) : Yes (asgn r) (seeds 4188) :=
  moveClause r 4188 (sparseMask 0x710a61) (by decide +kernel) fun h =>
  let h0 := neg h (eq1330 r) rfl
  let h1 := neg h (eq58 r) rfl
  h0.1 h1

theorem seed4189 (r : Model) : Yes (asgn r) (seeds 4189) :=
  moveClause r 4189 (sparseMask 0x300a61) (by decide +kernel) fun h =>
  let h0 := neg h (eq1330 r) rfl
  let h1 := pos h (eq25 r) rfl
  h1 h0.2.1

theorem seed4190 (r : Model) : Yes (asgn r) (seeds 4190) :=
  moveClause r 4190 (sparseMask 0xc60a61) (by decide +kernel) fun h =>
  let h0 := neg h (eq1330 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.2

theorem seed4191 (r : Model) : Yes (asgn r) (seeds 4191) :=
  moveClause r 4191 (sparseMask 0x750a63) (by decide +kernel) fun h =>
  let h0 := neg h (eq1331 r) rfl
  let h1 := neg h (eq60 r) rfl
  h0.1 h1

theorem seed4192 (r : Model) : Yes (asgn r) (seeds 4192) :=
  moveClause r 4192 (sparseMask 0x3a0a63) (by decide +kernel) fun h =>
  let h0 := neg h (eq1331 r) rfl
  let h1 := pos h (eq30 r) rfl
  h1 h0.2.1

theorem seed4193 (r : Model) : Yes (asgn r) (seeds 4193) :=
  moveClause r 4193 (sparseMask 0xca0a63) (by decide +kernel) fun h =>
  let h0 := neg h (eq1331 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.2

theorem seed4194 (r : Model) : Yes (asgn r) (seeds 4194) :=
  moveClause r 4194 (sparseMask 0x790a65) (by decide +kernel) fun h =>
  let h0 := neg h (eq1332 r) rfl
  let h1 := neg h (eq62 r) rfl
  h0.1 h1

theorem seed4195 (r : Model) : Yes (asgn r) (seeds 4195) :=
  moveClause r 4195 (sparseMask 0x440a65) (by decide +kernel) fun h =>
  let h0 := neg h (eq1332 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2.1

theorem seed4196 (r : Model) : Yes (asgn r) (seeds 4196) :=
  moveClause r 4196 (sparseMask 0xce0a65) (by decide +kernel) fun h =>
  let h0 := neg h (eq1332 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.2

theorem seed4197 (r : Model) : Yes (asgn r) (seeds 4197) :=
  moveClause r 4197 (sparseMask 0x7d0a67) (by decide +kernel) fun h =>
  let h0 := neg h (eq1333 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed4198 (r : Model) : Yes (asgn r) (seeds 4198) :=
  moveClause r 4198 (sparseMask 0x4e0a67) (by decide +kernel) fun h =>
  let h0 := neg h (eq1333 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed4199 (r : Model) : Yes (asgn r) (seeds 4199) :=
  moveClause r 4199 (sparseMask 0xd20a67) (by decide +kernel) fun h =>
  let h0 := neg h (eq1333 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.2

theorem seed4200 (r : Model) : Yes (asgn r) (seeds 4200) :=
  moveClause r 4200 (sparseMask 0x810a69) (by decide +kernel) fun h =>
  let h0 := neg h (eq1334 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed4201 (r : Model) : Yes (asgn r) (seeds 4201) :=
  moveClause r 4201 (sparseMask 0x580a69) (by decide +kernel) fun h =>
  let h0 := neg h (eq1334 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed4202 (r : Model) : Yes (asgn r) (seeds 4202) :=
  moveClause r 4202 (sparseMask 0xd60a69) (by decide +kernel) fun h =>
  let h0 := neg h (eq1334 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.2

theorem seed4203 (r : Model) : Yes (asgn r) (seeds 4203) :=
  moveClause r 4203 (sparseMask 0x850a6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1335 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed4204 (r : Model) : Yes (asgn r) (seeds 4204) :=
  moveClause r 4204 (sparseMask 0x620a6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1335 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4205 (r : Model) : Yes (asgn r) (seeds 4205) :=
  moveClause r 4205 (sparseMask 0xda0a6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1335 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.2

theorem seed4207 (r : Model) : Yes (asgn r) (seeds 4207) :=
  moveClause r 4207 (sparseMask 0x3370a6d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1336 r) rfl
  let h1 := neg h (eq413 r) rfl
  h0.1 h1

theorem seed4208 (r : Model) : Yes (asgn r) (seeds 4208) :=
  moveClause r 4208 (sparseMask 0x3360a6d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1336 r) rfl
  let h1 := pos h (eq412 r) rfl
  h1 h0.2

theorem seed4209 (r : Model) : Yes (asgn r) (seeds 4209) :=
  moveClause r 4209 (sparseMask 0x33503380a6e) (by decide +kernel) fun h =>
  let h0 := pos h (eq1336 r) rfl
  let h1 := pos h (eq413 r) rfl
  let h2 := neg h (eq412 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4210 (r : Model) : Yes (asgn r) (seeds 4210) :=
  moveClause r 4210 (sparseMask 0x3540a6f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1337 r) rfl
  let h1 := pos h (eq427 r) rfl
  h1 h0.1

theorem seed4211 (r : Model) : Yes (asgn r) (seeds 4211) :=
  moveClause r 4211 (sparseMask 0x45c0a6f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1337 r) rfl
  let h1 := pos h (eq559 r) rfl
  h1 h0.2

theorem seed4212 (r : Model) : Yes (asgn r) (seeds 4212) :=
  moveClause r 4212 (sparseMask 0x353045b0a70) (by decide +kernel) fun h =>
  let h0 := pos h (eq1337 r) rfl
  let h1 := neg h (eq427 r) rfl
  let h2 := neg h (eq559 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4214 (r : Model) : Yes (asgn r) (seeds 4214) :=
  moveClause r 4214 (sparseMask 0x6b00e30355) (by decide +kernel) fun h =>
  let h0 := neg h (eq55 r) rfl
  let h1 := neg h (eq428 r) rfl
  let h2 := neg h (eq115 r) rfl
  r.q.triangle 0 2 4 h0 h1 h2

theorem seed4216 (r : Model) : Yes (asgn r) (seeds 4216) :=
  moveClause r 4216 (sparseMask 0x710a71) (by decide +kernel) fun h =>
  let h0 := neg h (eq1338 r) rfl
  let h1 := neg h (eq58 r) rfl
  h0.1 h1

theorem seed4217 (r : Model) : Yes (asgn r) (seeds 4217) :=
  moveClause r 4217 (sparseMask 0x300a71) (by decide +kernel) fun h =>
  let h0 := neg h (eq1338 r) rfl
  let h1 := pos h (eq25 r) rfl
  h1 h0.2.1

theorem seed4218 (r : Model) : Yes (asgn r) (seeds 4218) :=
  moveClause r 4218 (sparseMask 0x1000a71) (by decide +kernel) fun h =>
  let h0 := neg h (eq1338 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2.2

theorem seed4219 (r : Model) : Yes (asgn r) (seeds 4219) :=
  moveClause r 4219 (sparseMask 0x750a73) (by decide +kernel) fun h =>
  let h0 := neg h (eq1339 r) rfl
  let h1 := neg h (eq60 r) rfl
  h0.1 h1

theorem seed4220 (r : Model) : Yes (asgn r) (seeds 4220) :=
  moveClause r 4220 (sparseMask 0x3a0a73) (by decide +kernel) fun h =>
  let h0 := neg h (eq1339 r) rfl
  let h1 := pos h (eq30 r) rfl
  h1 h0.2.1

theorem seed4221 (r : Model) : Yes (asgn r) (seeds 4221) :=
  moveClause r 4221 (sparseMask 0x1040a73) (by decide +kernel) fun h =>
  let h0 := neg h (eq1339 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.2

theorem seed4222 (r : Model) : Yes (asgn r) (seeds 4222) :=
  moveClause r 4222 (sparseMask 0x790a75) (by decide +kernel) fun h =>
  let h0 := neg h (eq1340 r) rfl
  let h1 := neg h (eq62 r) rfl
  h0.1 h1

theorem seed4223 (r : Model) : Yes (asgn r) (seeds 4223) :=
  moveClause r 4223 (sparseMask 0x440a75) (by decide +kernel) fun h =>
  let h0 := neg h (eq1340 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2.1

theorem seed4224 (r : Model) : Yes (asgn r) (seeds 4224) :=
  moveClause r 4224 (sparseMask 0x1080a75) (by decide +kernel) fun h =>
  let h0 := neg h (eq1340 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.2

theorem seed4225 (r : Model) : Yes (asgn r) (seeds 4225) :=
  moveClause r 4225 (sparseMask 0x7d0a77) (by decide +kernel) fun h =>
  let h0 := neg h (eq1341 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed4226 (r : Model) : Yes (asgn r) (seeds 4226) :=
  moveClause r 4226 (sparseMask 0x4e0a77) (by decide +kernel) fun h =>
  let h0 := neg h (eq1341 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed4227 (r : Model) : Yes (asgn r) (seeds 4227) :=
  moveClause r 4227 (sparseMask 0x10c0a77) (by decide +kernel) fun h =>
  let h0 := neg h (eq1341 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.2

theorem seed4228 (r : Model) : Yes (asgn r) (seeds 4228) :=
  moveClause r 4228 (sparseMask 0x810a79) (by decide +kernel) fun h =>
  let h0 := neg h (eq1342 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed4229 (r : Model) : Yes (asgn r) (seeds 4229) :=
  moveClause r 4229 (sparseMask 0x580a79) (by decide +kernel) fun h =>
  let h0 := neg h (eq1342 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed4230 (r : Model) : Yes (asgn r) (seeds 4230) :=
  moveClause r 4230 (sparseMask 0x1100a79) (by decide +kernel) fun h =>
  let h0 := neg h (eq1342 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.2

theorem seed4231 (r : Model) : Yes (asgn r) (seeds 4231) :=
  moveClause r 4231 (sparseMask 0x850a7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1343 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed4232 (r : Model) : Yes (asgn r) (seeds 4232) :=
  moveClause r 4232 (sparseMask 0x620a7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1343 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4233 (r : Model) : Yes (asgn r) (seeds 4233) :=
  moveClause r 4233 (sparseMask 0x1140a7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1343 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.2

theorem seed4235 (r : Model) : Yes (asgn r) (seeds 4235) :=
  moveClause r 4235 (sparseMask 0x3590a7d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1344 r) rfl
  let h1 := neg h (eq430 r) rfl
  h0.1 h1

theorem seed4236 (r : Model) : Yes (asgn r) (seeds 4236) :=
  moveClause r 4236 (sparseMask 0x3580a7d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1344 r) rfl
  let h1 := pos h (eq429 r) rfl
  h1 h0.2

theorem seed4237 (r : Model) : Yes (asgn r) (seeds 4237) :=
  moveClause r 4237 (sparseMask 0x357035a0a7e) (by decide +kernel) fun h =>
  let h0 := pos h (eq1344 r) rfl
  let h1 := pos h (eq430 r) rfl
  let h2 := neg h (eq429 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4238 (r : Model) : Yes (asgn r) (seeds 4238) :=
  moveClause r 4238 (sparseMask 0x3760a7f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1345 r) rfl
  let h1 := pos h (eq444 r) rfl
  h1 h0.1

theorem seed4239 (r : Model) : Yes (asgn r) (seeds 4239) :=
  moveClause r 4239 (sparseMask 0x5640a7f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1345 r) rfl
  let h1 := pos h (eq691 r) rfl
  h1 h0.2

theorem seed4240 (r : Model) : Yes (asgn r) (seeds 4240) :=
  moveClause r 4240 (sparseMask 0x37505630a80) (by decide +kernel) fun h =>
  let h0 := pos h (eq1345 r) rfl
  let h1 := neg h (eq444 r) rfl
  let h2 := neg h (eq691 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4242 (r : Model) : Yes (asgn r) (seeds 4242) :=
  moveClause r 4242 (sparseMask 0x6b011902f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq55 r) rfl
  let h1 := neg h (eq378 r) rfl
  let h2 := neg h (eq142 r) rfl
  r.q.triangle 0 2 5 h0 h1 h2

theorem seed4244 (r : Model) : Yes (asgn r) (seeds 4244) :=
  moveClause r 4244 (sparseMask 0x750a81) (by decide +kernel) fun h =>
  let h0 := neg h (eq1346 r) rfl
  let h1 := neg h (eq60 r) rfl
  h0.1 h1

theorem seed4245 (r : Model) : Yes (asgn r) (seeds 4245) :=
  moveClause r 4245 (sparseMask 0x3a0a81) (by decide +kernel) fun h =>
  let h0 := neg h (eq1346 r) rfl
  let h1 := pos h (eq30 r) rfl
  h1 h0.2.1

theorem seed4246 (r : Model) : Yes (asgn r) (seeds 4246) :=
  moveClause r 4246 (sparseMask 0x1320a81) (by decide +kernel) fun h =>
  let h0 := neg h (eq1346 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.2

theorem seed4247 (r : Model) : Yes (asgn r) (seeds 4247) :=
  moveClause r 4247 (sparseMask 0x790a83) (by decide +kernel) fun h =>
  let h0 := neg h (eq1347 r) rfl
  let h1 := neg h (eq62 r) rfl
  h0.1 h1

theorem seed4248 (r : Model) : Yes (asgn r) (seeds 4248) :=
  moveClause r 4248 (sparseMask 0x440a83) (by decide +kernel) fun h =>
  let h0 := neg h (eq1347 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2.1

theorem seed4249 (r : Model) : Yes (asgn r) (seeds 4249) :=
  moveClause r 4249 (sparseMask 0x1360a83) (by decide +kernel) fun h =>
  let h0 := neg h (eq1347 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.2

theorem seed4250 (r : Model) : Yes (asgn r) (seeds 4250) :=
  moveClause r 4250 (sparseMask 0x7d0a85) (by decide +kernel) fun h =>
  let h0 := neg h (eq1348 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed4251 (r : Model) : Yes (asgn r) (seeds 4251) :=
  moveClause r 4251 (sparseMask 0x4e0a85) (by decide +kernel) fun h =>
  let h0 := neg h (eq1348 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed4252 (r : Model) : Yes (asgn r) (seeds 4252) :=
  moveClause r 4252 (sparseMask 0x13a0a85) (by decide +kernel) fun h =>
  let h0 := neg h (eq1348 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.2

theorem seed4253 (r : Model) : Yes (asgn r) (seeds 4253) :=
  moveClause r 4253 (sparseMask 0x4d007e01390a86) (by decide +kernel) fun h =>
  let h0 := pos h (eq1348 r) rfl
  let h1 := pos h (eq64 r) rfl
  let h2 := neg h (eq40 r) rfl
  let h3 := neg h (eq158 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed4254 (r : Model) : Yes (asgn r) (seeds 4254) :=
  moveClause r 4254 (sparseMask 0x810a87) (by decide +kernel) fun h =>
  let h0 := neg h (eq1349 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed4255 (r : Model) : Yes (asgn r) (seeds 4255) :=
  moveClause r 4255 (sparseMask 0x580a87) (by decide +kernel) fun h =>
  let h0 := neg h (eq1349 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed4256 (r : Model) : Yes (asgn r) (seeds 4256) :=
  moveClause r 4256 (sparseMask 0x13e0a87) (by decide +kernel) fun h =>
  let h0 := neg h (eq1349 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.2

theorem seed4257 (r : Model) : Yes (asgn r) (seeds 4257) :=
  moveClause r 4257 (sparseMask 0x850a89) (by decide +kernel) fun h =>
  let h0 := neg h (eq1350 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed4258 (r : Model) : Yes (asgn r) (seeds 4258) :=
  moveClause r 4258 (sparseMask 0x620a89) (by decide +kernel) fun h =>
  let h0 := neg h (eq1350 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4259 (r : Model) : Yes (asgn r) (seeds 4259) :=
  moveClause r 4259 (sparseMask 0x1420a89) (by decide +kernel) fun h =>
  let h0 := neg h (eq1350 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.2

theorem seed4261 (r : Model) : Yes (asgn r) (seeds 4261) :=
  moveClause r 4261 (sparseMask 0x3770a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1351 r) rfl
  let h1 := neg h (eq445 r) rfl
  h0.1 h1

theorem seed4262 (r : Model) : Yes (asgn r) (seeds 4262) :=
  moveClause r 4262 (sparseMask 0x720a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1351 r) rfl
  let h1 := pos h (eq58 r) rfl
  h1 h0.2

theorem seed4263 (r : Model) : Yes (asgn r) (seeds 4263) :=
  moveClause r 4263 (sparseMask 0x7103780a8c) (by decide +kernel) fun h =>
  let h0 := pos h (eq1351 r) rfl
  let h1 := pos h (eq445 r) rfl
  let h2 := neg h (eq58 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4264 (r : Model) : Yes (asgn r) (seeds 4264) :=
  moveClause r 4264 (sparseMask 0x3900a8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1352 r) rfl
  let h1 := pos h (eq457 r) rfl
  h1 h0.1

theorem seed4265 (r : Model) : Yes (asgn r) (seeds 4265) :=
  moveClause r 4265 (sparseMask 0x6560a8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1352 r) rfl
  let h1 := pos h (eq812 r) rfl
  h1 h0.2

theorem seed4266 (r : Model) : Yes (asgn r) (seeds 4266) :=
  moveClause r 4266 (sparseMask 0x38f06550a8e) (by decide +kernel) fun h =>
  let h0 := pos h (eq1352 r) rfl
  let h1 := neg h (eq457 r) rfl
  let h2 := neg h (eq812 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4268 (r : Model) : Yes (asgn r) (seeds 4268) :=
  moveClause r 4268 (sparseMask 0x6b014702f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq55 r) rfl
  let h1 := neg h (eq381 r) rfl
  let h2 := neg h (eq165 r) rfl
  r.q.triangle 0 2 6 h0 h1 h2

theorem seed4270 (r : Model) : Yes (asgn r) (seeds 4270) :=
  moveClause r 4270 (sparseMask 0x790a8f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1353 r) rfl
  let h1 := neg h (eq62 r) rfl
  h0.1 h1

theorem seed4271 (r : Model) : Yes (asgn r) (seeds 4271) :=
  moveClause r 4271 (sparseMask 0x440a8f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1353 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2.1

theorem seed4272 (r : Model) : Yes (asgn r) (seeds 4272) :=
  moveClause r 4272 (sparseMask 0x15e0a8f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1353 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.2

theorem seed4273 (r : Model) : Yes (asgn r) (seeds 4273) :=
  moveClause r 4273 (sparseMask 0x7d0a91) (by decide +kernel) fun h =>
  let h0 := neg h (eq1354 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed4274 (r : Model) : Yes (asgn r) (seeds 4274) :=
  moveClause r 4274 (sparseMask 0x4e0a91) (by decide +kernel) fun h =>
  let h0 := neg h (eq1354 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed4275 (r : Model) : Yes (asgn r) (seeds 4275) :=
  moveClause r 4275 (sparseMask 0x1620a91) (by decide +kernel) fun h =>
  let h0 := neg h (eq1354 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.2

theorem seed4276 (r : Model) : Yes (asgn r) (seeds 4276) :=
  moveClause r 4276 (sparseMask 0x810a93) (by decide +kernel) fun h =>
  let h0 := neg h (eq1355 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed4277 (r : Model) : Yes (asgn r) (seeds 4277) :=
  moveClause r 4277 (sparseMask 0x580a93) (by decide +kernel) fun h =>
  let h0 := neg h (eq1355 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed4278 (r : Model) : Yes (asgn r) (seeds 4278) :=
  moveClause r 4278 (sparseMask 0x1660a93) (by decide +kernel) fun h =>
  let h0 := neg h (eq1355 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.2

theorem seed4279 (r : Model) : Yes (asgn r) (seeds 4279) :=
  moveClause r 4279 (sparseMask 0x850a95) (by decide +kernel) fun h =>
  let h0 := neg h (eq1356 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed4280 (r : Model) : Yes (asgn r) (seeds 4280) :=
  moveClause r 4280 (sparseMask 0x620a95) (by decide +kernel) fun h =>
  let h0 := neg h (eq1356 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4281 (r : Model) : Yes (asgn r) (seeds 4281) :=
  moveClause r 4281 (sparseMask 0x16a0a95) (by decide +kernel) fun h =>
  let h0 := neg h (eq1356 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.2

theorem seed4283 (r : Model) : Yes (asgn r) (seeds 4283) :=
  moveClause r 4283 (sparseMask 0x3910a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq1357 r) rfl
  let h1 := neg h (eq458 r) rfl
  h0.1 h1

theorem seed4284 (r : Model) : Yes (asgn r) (seeds 4284) :=
  moveClause r 4284 (sparseMask 0x760a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq1357 r) rfl
  let h1 := pos h (eq60 r) rfl
  h1 h0.2

theorem seed4285 (r : Model) : Yes (asgn r) (seeds 4285) :=
  moveClause r 4285 (sparseMask 0x7503920a98) (by decide +kernel) fun h =>
  let h0 := pos h (eq1357 r) rfl
  let h1 := pos h (eq458 r) rfl
  let h2 := neg h (eq60 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4286 (r : Model) : Yes (asgn r) (seeds 4286) :=
  moveClause r 4286 (sparseMask 0x3a80a99) (by decide +kernel) fun h =>
  let h0 := neg h (eq1358 r) rfl
  let h1 := pos h (eq469 r) rfl
  h1 h0.1

theorem seed4287 (r : Model) : Yes (asgn r) (seeds 4287) :=
  moveClause r 4287 (sparseMask 0x7300a99) (by decide +kernel) fun h =>
  let h0 := neg h (eq1358 r) rfl
  let h1 := pos h (eq921 r) rfl
  h1 h0.2

theorem seed4288 (r : Model) : Yes (asgn r) (seeds 4288) :=
  moveClause r 4288 (sparseMask 0x3a7072f0a9a) (by decide +kernel) fun h =>
  let h0 := pos h (eq1358 r) rfl
  let h1 := neg h (eq469 r) rfl
  let h2 := neg h (eq921 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4291 (r : Model) : Yes (asgn r) (seeds 4291) :=
  moveClause r 4291 (sparseMask 0x7d0a9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1359 r) rfl
  let h1 := neg h (eq64 r) rfl
  h0.1 h1

theorem seed4292 (r : Model) : Yes (asgn r) (seeds 4292) :=
  moveClause r 4292 (sparseMask 0x4e0a9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1359 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2.1

theorem seed4293 (r : Model) : Yes (asgn r) (seeds 4293) :=
  moveClause r 4293 (sparseMask 0x1840a9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1359 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed4294 (r : Model) : Yes (asgn r) (seeds 4294) :=
  moveClause r 4294 (sparseMask 0x810a9d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1360 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed4295 (r : Model) : Yes (asgn r) (seeds 4295) :=
  moveClause r 4295 (sparseMask 0x580a9d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1360 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed4296 (r : Model) : Yes (asgn r) (seeds 4296) :=
  moveClause r 4296 (sparseMask 0x1880a9d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1360 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed4297 (r : Model) : Yes (asgn r) (seeds 4297) :=
  moveClause r 4297 (sparseMask 0x850a9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1361 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed4298 (r : Model) : Yes (asgn r) (seeds 4298) :=
  moveClause r 4298 (sparseMask 0x620a9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1361 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4299 (r : Model) : Yes (asgn r) (seeds 4299) :=
  moveClause r 4299 (sparseMask 0x18c0a9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1361 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed4301 (r : Model) : Yes (asgn r) (seeds 4301) :=
  moveClause r 4301 (sparseMask 0x3a90aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1362 r) rfl
  let h1 := neg h (eq470 r) rfl
  h0.1 h1

theorem seed4302 (r : Model) : Yes (asgn r) (seeds 4302) :=
  moveClause r 4302 (sparseMask 0x7a0aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1362 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2

theorem seed4303 (r : Model) : Yes (asgn r) (seeds 4303) :=
  moveClause r 4303 (sparseMask 0x7903aa0aa2) (by decide +kernel) fun h =>
  let h0 := pos h (eq1362 r) rfl
  let h1 := pos h (eq470 r) rfl
  let h2 := neg h (eq62 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4304 (r : Model) : Yes (asgn r) (seeds 4304) :=
  moveClause r 4304 (sparseMask 0x3be0aa3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1363 r) rfl
  let h1 := pos h (eq480 r) rfl
  h1 h0.1

theorem seed4305 (r : Model) : Yes (asgn r) (seeds 4305) :=
  moveClause r 4305 (sparseMask 0x7f40aa3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1363 r) rfl
  let h1 := pos h (eq1019 r) rfl
  h1 h0.2

theorem seed4306 (r : Model) : Yes (asgn r) (seeds 4306) :=
  moveClause r 4306 (sparseMask 0x3bd07f30aa4) (by decide +kernel) fun h =>
  let h0 := pos h (eq1363 r) rfl
  let h1 := neg h (eq480 r) rfl
  let h2 := neg h (eq1019 r) rfl
  h0 ⟨h1,h2⟩

theorem seed4308 (r : Model) : Yes (asgn r) (seeds 4308) :=
  moveClause r 4308 (sparseMask 0x6b01910303) (by decide +kernel) fun h =>
  let h0 := neg h (eq55 r) rfl
  let h1 := neg h (eq387 r) rfl
  let h2 := neg h (eq202 r) rfl
  r.q.triangle 0 2 8 h0 h1 h2

theorem seed4310 (r : Model) : Yes (asgn r) (seeds 4310) :=
  moveClause r 4310 (sparseMask 0x810aa5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1364 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed4311 (r : Model) : Yes (asgn r) (seeds 4311) :=
  moveClause r 4311 (sparseMask 0x580aa5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1364 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2.1

theorem seed4312 (r : Model) : Yes (asgn r) (seeds 4312) :=
  moveClause r 4312 (sparseMask 0x1a40aa5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1364 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed4313 (r : Model) : Yes (asgn r) (seeds 4313) :=
  moveClause r 4313 (sparseMask 0x850aa7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1365 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed4314 (r : Model) : Yes (asgn r) (seeds 4314) :=
  moveClause r 4314 (sparseMask 0x620aa7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1365 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2.1

theorem seed4315 (r : Model) : Yes (asgn r) (seeds 4315) :=
  moveClause r 4315 (sparseMask 0x1a80aa7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1365 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed4317 (r : Model) : Yes (asgn r) (seeds 4317) :=
  moveClause r 4317 (sparseMask 0x3bf0aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1366 r) rfl
  let h1 := neg h (eq481 r) rfl
  h0.1 h1

theorem seed4318 (r : Model) : Yes (asgn r) (seeds 4318) :=
  moveClause r 4318 (sparseMask 0x7e0aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1366 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2

theorem seed4319 (r : Model) : Yes (asgn r) (seeds 4319) :=
  moveClause r 4319 (sparseMask 0x7d03c00aaa) (by decide +kernel) fun h =>
  let h0 := pos h (eq1366 r) rfl
  let h1 := pos h (eq481 r) rfl
  let h2 := neg h (eq64 r) rfl
  h0 ⟨h1,h2⟩

end ElevenFiveSAT
