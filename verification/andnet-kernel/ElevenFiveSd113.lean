import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed20340 (r : Model) : Yes (asgn r) (seeds 20340) :=
  moveClause r 20340 (sparseMask 0xb752bef) (by decide +kernel) fun h =>
  let h0 := neg h (eq5905 r) rfl
  let h1 := neg h (eq1468 r) rfl
  h0.2.1 h1

theorem seed20341 (r : Model) : Yes (asgn r) (seeds 20341) :=
  moveClause r 20341 (sparseMask 0x9752bef) (by decide +kernel) fun h =>
  let h0 := neg h (eq5905 r) rfl
  let h1 := neg h (eq1212 r) rfl
  h0.2.2 h1

theorem seed20342 (r : Model) : Yes (asgn r) (seeds 20342) :=
  moveClause r 20342 (sparseMask 0x9760b762bee2bf0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5905 r) rfl
  let h1 := pos h (eq5904 r) rfl
  let h2 := pos h (eq1468 r) rfl
  let h3 := pos h (eq1212 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20344 (r : Model) : Yes (asgn r) (seeds 20344) :=
  moveClause r 20344 (sparseMask 0xe12bf1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5906 r) rfl
  let h1 := neg h (eq114 r) rfl
  h0.1 h1

theorem seed20345 (r : Model) : Yes (asgn r) (seeds 20345) :=
  moveClause r 20345 (sparseMask 0x432bf1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5906 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.2 h1

theorem seed20346 (r : Model) : Yes (asgn r) (seeds 20346) :=
  moveClause r 20346 (sparseMask 0x4400e22bf2) (by decide +kernel) fun h =>
  let h0 := pos h (eq5906 r) rfl
  let h1 := pos h (eq114 r) rfl
  let h2 := pos h (eq35 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20347 (r : Model) : Yes (asgn r) (seeds 20347) :=
  moveClause r 20347 (sparseMask 0x2bf12bf3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5907 r) rfl
  let h1 := neg h (eq5906 r) rfl
  h0.1 h1

theorem seed20348 (r : Model) : Yes (asgn r) (seeds 20348) :=
  moveClause r 20348 (sparseMask 0x9fd2bf3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5907 r) rfl
  let h1 := neg h (eq1280 r) rfl
  h0.2.1 h1

theorem seed20349 (r : Model) : Yes (asgn r) (seeds 20349) :=
  moveClause r 20349 (sparseMask 0x472bf3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5907 r) rfl
  let h1 := neg h (eq37 r) rfl
  h0.2.2 h1

theorem seed20350 (r : Model) : Yes (asgn r) (seeds 20350) :=
  moveClause r 20350 (sparseMask 0x4809fe2bf22bf4) (by decide +kernel) fun h =>
  let h0 := pos h (eq5907 r) rfl
  let h1 := pos h (eq5906 r) rfl
  let h2 := pos h (eq1280 r) rfl
  let h3 := pos h (eq37 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20351 (r : Model) : Yes (asgn r) (seeds 20351) :=
  moveClause r 20351 (sparseMask 0x2492bf5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5908 r) rfl
  let h1 := neg h (eq294 r) rfl
  h0.1 h1

theorem seed20352 (r : Model) : Yes (asgn r) (seeds 20352) :=
  moveClause r 20352 (sparseMask 0x152bf5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5908 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.2 h1

theorem seed20353 (r : Model) : Yes (asgn r) (seeds 20353) :=
  moveClause r 20353 (sparseMask 0x16024a2bf6) (by decide +kernel) fun h =>
  let h0 := pos h (eq5908 r) rfl
  let h1 := pos h (eq294 r) rfl
  let h2 := pos h (eq12 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20354 (r : Model) : Yes (asgn r) (seeds 20354) :=
  moveClause r 20354 (sparseMask 0x2bf52bf7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5909 r) rfl
  let h1 := neg h (eq5908 r) rfl
  h0.1 h1

theorem seed20355 (r : Model) : Yes (asgn r) (seeds 20355) :=
  moveClause r 20355 (sparseMask 0xb252bf7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5909 r) rfl
  let h1 := neg h (eq1428 r) rfl
  h0.2.1 h1

theorem seed20356 (r : Model) : Yes (asgn r) (seeds 20356) :=
  moveClause r 20356 (sparseMask 0x1eb2bf7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5909 r) rfl
  let h1 := neg h (eq247 r) rfl
  h0.2.2 h1

theorem seed20357 (r : Model) : Yes (asgn r) (seeds 20357) :=
  moveClause r 20357 (sparseMask 0x1ec0b262bf62bf8) (by decide +kernel) fun h =>
  let h0 := pos h (eq5909 r) rfl
  let h1 := pos h (eq5908 r) rfl
  let h2 := pos h (eq1428 r) rfl
  let h3 := pos h (eq247 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20358 (r : Model) : Yes (asgn r) (seeds 20358) :=
  moveClause r 20358 (sparseMask 0x3572bf9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5910 r) rfl
  let h1 := neg h (eq429 r) rfl
  h0.1 h1

theorem seed20359 (r : Model) : Yes (asgn r) (seeds 20359) :=
  moveClause r 20359 (sparseMask 0x7a03582bfa) (by decide +kernel) fun h =>
  let h0 := pos h (eq5910 r) rfl
  let h1 := pos h (eq429 r) rfl
  let h2 := pos h (eq62 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20360 (r : Model) : Yes (asgn r) (seeds 20360) :=
  moveClause r 20360 (sparseMask 0x2bf92bfb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5911 r) rfl
  let h1 := neg h (eq5910 r) rfl
  h0.1 h1

theorem seed20361 (r : Model) : Yes (asgn r) (seeds 20361) :=
  moveClause r 20361 (sparseMask 0xb332bfb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5911 r) rfl
  let h1 := neg h (eq1435 r) rfl
  h0.2.1 h1

theorem seed20362 (r : Model) : Yes (asgn r) (seeds 20362) :=
  moveClause r 20362 (sparseMask 0x2ff2bfb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5911 r) rfl
  let h1 := neg h (eq385 r) rfl
  h0.2.2 h1

theorem seed20363 (r : Model) : Yes (asgn r) (seeds 20363) :=
  moveClause r 20363 (sparseMask 0x3000b342bfa2bfc) (by decide +kernel) fun h =>
  let h0 := pos h (eq5911 r) rfl
  let h1 := pos h (eq5910 r) rfl
  let h2 := pos h (eq1435 r) rfl
  let h3 := pos h (eq385 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20364 (r : Model) : Yes (asgn r) (seeds 20364) :=
  moveClause r 20364 (sparseMask 0x45f2bfd) (by decide +kernel) fun h =>
  let h0 := neg h (eq5912 r) rfl
  let h1 := neg h (eq561 r) rfl
  h0.1 h1

theorem seed20365 (r : Model) : Yes (asgn r) (seeds 20365) :=
  moveClause r 20365 (sparseMask 0xb32bfd) (by decide +kernel) fun h =>
  let h0 := neg h (eq5912 r) rfl
  let h1 := neg h (eq91 r) rfl
  h0.2 h1

theorem seed20366 (r : Model) : Yes (asgn r) (seeds 20366) :=
  moveClause r 20366 (sparseMask 0xb404602bfe) (by decide +kernel) fun h =>
  let h0 := pos h (eq5912 r) rfl
  let h1 := pos h (eq561 r) rfl
  let h2 := pos h (eq91 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20367 (r : Model) : Yes (asgn r) (seeds 20367) :=
  moveClause r 20367 (sparseMask 0x2bfd2bff) (by decide +kernel) fun h =>
  let h0 := neg h (eq5913 r) rfl
  let h1 := neg h (eq5912 r) rfl
  h0.1 h1

theorem seed20368 (r : Model) : Yes (asgn r) (seeds 20368) :=
  moveClause r 20368 (sparseMask 0xb412bff) (by decide +kernel) fun h =>
  let h0 := neg h (eq5913 r) rfl
  let h1 := neg h (eq1442 r) rfl
  h0.2.1 h1

theorem seed20369 (r : Model) : Yes (asgn r) (seeds 20369) :=
  moveClause r 20369 (sparseMask 0x40d2bff) (by decide +kernel) fun h =>
  let h0 := neg h (eq5913 r) rfl
  let h1 := neg h (eq520 r) rfl
  h0.2.2 h1

theorem seed20370 (r : Model) : Yes (asgn r) (seeds 20370) :=
  moveClause r 20370 (sparseMask 0x40e0b422bfe2c00) (by decide +kernel) fun h =>
  let h0 := pos h (eq5913 r) rfl
  let h1 := pos h (eq5912 r) rfl
  let h2 := pos h (eq1442 r) rfl
  let h3 := pos h (eq520 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20371 (r : Model) : Yes (asgn r) (seeds 20371) :=
  moveClause r 20371 (sparseMask 0x11f2c01) (by decide +kernel) fun h =>
  let h0 := neg h (eq5914 r) rfl
  let h1 := neg h (eq145 r) rfl
  h0.1 h1

theorem seed20372 (r : Model) : Yes (asgn r) (seeds 20372) :=
  moveClause r 20372 (sparseMask 0xe52c01) (by decide +kernel) fun h =>
  let h0 := neg h (eq5914 r) rfl
  let h1 := neg h (eq116 r) rfl
  h0.2 h1

theorem seed20373 (r : Model) : Yes (asgn r) (seeds 20373) :=
  moveClause r 20373 (sparseMask 0xe601202c02) (by decide +kernel) fun h =>
  let h0 := pos h (eq5914 r) rfl
  let h1 := pos h (eq145 r) rfl
  let h2 := pos h (eq116 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20374 (r : Model) : Yes (asgn r) (seeds 20374) :=
  moveClause r 20374 (sparseMask 0x2c012c03) (by decide +kernel) fun h =>
  let h0 := neg h (eq5915 r) rfl
  let h1 := neg h (eq5914 r) rfl
  h0.1 h1

theorem seed20375 (r : Model) : Yes (asgn r) (seeds 20375) :=
  moveClause r 20375 (sparseMask 0xb4d2c03) (by decide +kernel) fun h =>
  let h0 := neg h (eq5915 r) rfl
  let h1 := neg h (eq1448 r) rfl
  h0.2.1 h1

theorem seed20376 (r : Model) : Yes (asgn r) (seeds 20376) :=
  moveClause r 20376 (sparseMask 0x60f2c03) (by decide +kernel) fun h =>
  let h0 := neg h (eq5915 r) rfl
  let h1 := neg h (eq777 r) rfl
  h0.2.2 h1

theorem seed20377 (r : Model) : Yes (asgn r) (seeds 20377) :=
  moveClause r 20377 (sparseMask 0x6100b4e2c022c04) (by decide +kernel) fun h =>
  let h0 := pos h (eq5915 r) rfl
  let h1 := pos h (eq5914 r) rfl
  let h2 := pos h (eq1448 r) rfl
  let h3 := pos h (eq777 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20378 (r : Model) : Yes (asgn r) (seeds 20378) :=
  moveClause r 20378 (sparseMask 0xe92c05) (by decide +kernel) fun h =>
  let h0 := neg h (eq5916 r) rfl
  let h1 := neg h (eq118 r) rfl
  h0.2 h1

theorem seed20379 (r : Model) : Yes (asgn r) (seeds 20379) :=
  moveClause r 20379 (sparseMask 0xea014c2c06) (by decide +kernel) fun h =>
  let h0 := pos h (eq5916 r) rfl
  let h1 := pos h (eq167 r) rfl
  let h2 := pos h (eq118 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20380 (r : Model) : Yes (asgn r) (seeds 20380) :=
  moveClause r 20380 (sparseMask 0x2c052c07) (by decide +kernel) fun h =>
  let h0 := neg h (eq5917 r) rfl
  let h1 := neg h (eq5916 r) rfl
  h0.1 h1

theorem seed20381 (r : Model) : Yes (asgn r) (seeds 20381) :=
  moveClause r 20381 (sparseMask 0xb592c07) (by decide +kernel) fun h =>
  let h0 := neg h (eq5917 r) rfl
  let h1 := neg h (eq1454 r) rfl
  h0.2.1 h1

theorem seed20382 (r : Model) : Yes (asgn r) (seeds 20382) :=
  moveClause r 20382 (sparseMask 0x6ed2c07) (by decide +kernel) fun h =>
  let h0 := neg h (eq5917 r) rfl
  let h1 := neg h (eq888 r) rfl
  h0.2.2 h1

theorem seed20383 (r : Model) : Yes (asgn r) (seeds 20383) :=
  moveClause r 20383 (sparseMask 0x6ee0b5a2c062c08) (by decide +kernel) fun h =>
  let h0 := pos h (eq5917 r) rfl
  let h1 := pos h (eq5916 r) rfl
  let h2 := pos h (eq1454 r) rfl
  let h3 := pos h (eq888 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20384 (r : Model) : Yes (asgn r) (seeds 20384) :=
  moveClause r 20384 (sparseMask 0x1752c09) (by decide +kernel) fun h =>
  let h0 := neg h (eq5918 r) rfl
  let h1 := neg h (eq188 r) rfl
  h0.1 h1

theorem seed20385 (r : Model) : Yes (asgn r) (seeds 20385) :=
  moveClause r 20385 (sparseMask 0xf12c09) (by decide +kernel) fun h =>
  let h0 := neg h (eq5918 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.2 h1

theorem seed20386 (r : Model) : Yes (asgn r) (seeds 20386) :=
  moveClause r 20386 (sparseMask 0xf201762c0a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5918 r) rfl
  let h1 := pos h (eq188 r) rfl
  let h2 := pos h (eq122 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20387 (r : Model) : Yes (asgn r) (seeds 20387) :=
  moveClause r 20387 (sparseMask 0x2c092c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5919 r) rfl
  let h1 := neg h (eq5918 r) rfl
  h0.1 h1

theorem seed20388 (r : Model) : Yes (asgn r) (seeds 20388) :=
  moveClause r 20388 (sparseMask 0xb6b2c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5919 r) rfl
  let h1 := neg h (eq1463 r) rfl
  h0.2.1 h1

theorem seed20389 (r : Model) : Yes (asgn r) (seeds 20389) :=
  moveClause r 20389 (sparseMask 0x86d2c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5919 r) rfl
  let h1 := neg h (eq1080 r) rfl
  h0.2.2 h1

theorem seed20390 (r : Model) : Yes (asgn r) (seeds 20390) :=
  moveClause r 20390 (sparseMask 0x86e0b6c2c0a2c0c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5919 r) rfl
  let h1 := pos h (eq5918 r) rfl
  let h2 := pos h (eq1463 r) rfl
  let h3 := pos h (eq1080 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20391 (r : Model) : Yes (asgn r) (seeds 20391) :=
  moveClause r 20391 (sparseMask 0x1792c0d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5920 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.1 h1

theorem seed20392 (r : Model) : Yes (asgn r) (seeds 20392) :=
  moveClause r 20392 (sparseMask 0xf52c0d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5920 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.2 h1

theorem seed20393 (r : Model) : Yes (asgn r) (seeds 20393) :=
  moveClause r 20393 (sparseMask 0xf6017a2c0e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5920 r) rfl
  let h1 := pos h (eq190 r) rfl
  let h2 := pos h (eq124 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20394 (r : Model) : Yes (asgn r) (seeds 20394) :=
  moveClause r 20394 (sparseMask 0x2c0d2c0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5921 r) rfl
  let h1 := neg h (eq5920 r) rfl
  h0.1 h1

theorem seed20395 (r : Model) : Yes (asgn r) (seeds 20395) :=
  moveClause r 20395 (sparseMask 0xb712c0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5921 r) rfl
  let h1 := neg h (eq1466 r) rfl
  h0.2.1 h1

theorem seed20396 (r : Model) : Yes (asgn r) (seeds 20396) :=
  moveClause r 20396 (sparseMask 0x9052c0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5921 r) rfl
  let h1 := neg h (eq1156 r) rfl
  h0.2.2 h1

theorem seed20397 (r : Model) : Yes (asgn r) (seeds 20397) :=
  moveClause r 20397 (sparseMask 0x9060b722c0e2c10) (by decide +kernel) fun h =>
  let h0 := pos h (eq5921 r) rfl
  let h1 := pos h (eq5920 r) rfl
  let h2 := pos h (eq1466 r) rfl
  let h3 := pos h (eq1156 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20398 (r : Model) : Yes (asgn r) (seeds 20398) :=
  moveClause r 20398 (sparseMask 0x17d2c11) (by decide +kernel) fun h =>
  let h0 := neg h (eq5922 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed20399 (r : Model) : Yes (asgn r) (seeds 20399) :=
  moveClause r 20399 (sparseMask 0xf92c11) (by decide +kernel) fun h =>
  let h0 := neg h (eq5922 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.2 h1

theorem seed20400 (r : Model) : Yes (asgn r) (seeds 20400) :=
  moveClause r 20400 (sparseMask 0xfa017e2c12) (by decide +kernel) fun h =>
  let h0 := pos h (eq5922 r) rfl
  let h1 := pos h (eq192 r) rfl
  let h2 := pos h (eq126 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20401 (r : Model) : Yes (asgn r) (seeds 20401) :=
  moveClause r 20401 (sparseMask 0x2c112c13) (by decide +kernel) fun h =>
  let h0 := neg h (eq5923 r) rfl
  let h1 := neg h (eq5922 r) rfl
  h0.1 h1

theorem seed20402 (r : Model) : Yes (asgn r) (seeds 20402) :=
  moveClause r 20402 (sparseMask 0xb752c13) (by decide +kernel) fun h =>
  let h0 := neg h (eq5923 r) rfl
  let h1 := neg h (eq1468 r) rfl
  h0.2.1 h1

theorem seed20403 (r : Model) : Yes (asgn r) (seeds 20403) :=
  moveClause r 20403 (sparseMask 0x9792c13) (by decide +kernel) fun h =>
  let h0 := neg h (eq5923 r) rfl
  let h1 := neg h (eq1214 r) rfl
  h0.2.2 h1

theorem seed20404 (r : Model) : Yes (asgn r) (seeds 20404) :=
  moveClause r 20404 (sparseMask 0x97a0b762c122c14) (by decide +kernel) fun h =>
  let h0 := pos h (eq5923 r) rfl
  let h1 := pos h (eq5922 r) rfl
  let h2 := pos h (eq1468 r) rfl
  let h3 := pos h (eq1214 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20406 (r : Model) : Yes (asgn r) (seeds 20406) :=
  moveClause r 20406 (sparseMask 0xe12c15) (by decide +kernel) fun h =>
  let h0 := neg h (eq5924 r) rfl
  let h1 := neg h (eq114 r) rfl
  h0.1 h1

theorem seed20407 (r : Model) : Yes (asgn r) (seeds 20407) :=
  moveClause r 20407 (sparseMask 0x4d2c15) (by decide +kernel) fun h =>
  let h0 := neg h (eq5924 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.2 h1

theorem seed20408 (r : Model) : Yes (asgn r) (seeds 20408) :=
  moveClause r 20408 (sparseMask 0x4e00e22c16) (by decide +kernel) fun h =>
  let h0 := pos h (eq5924 r) rfl
  let h1 := pos h (eq114 r) rfl
  let h2 := pos h (eq40 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20409 (r : Model) : Yes (asgn r) (seeds 20409) :=
  moveClause r 20409 (sparseMask 0x2c152c17) (by decide +kernel) fun h =>
  let h0 := neg h (eq5925 r) rfl
  let h1 := neg h (eq5924 r) rfl
  h0.1 h1

theorem seed20410 (r : Model) : Yes (asgn r) (seeds 20410) :=
  moveClause r 20410 (sparseMask 0x9fd2c17) (by decide +kernel) fun h =>
  let h0 := neg h (eq5925 r) rfl
  let h1 := neg h (eq1280 r) rfl
  h0.2.1 h1

theorem seed20411 (r : Model) : Yes (asgn r) (seeds 20411) :=
  moveClause r 20411 (sparseMask 0x512c17) (by decide +kernel) fun h =>
  let h0 := neg h (eq5925 r) rfl
  let h1 := neg h (eq42 r) rfl
  h0.2.2 h1

theorem seed20412 (r : Model) : Yes (asgn r) (seeds 20412) :=
  moveClause r 20412 (sparseMask 0x5209fe2c162c18) (by decide +kernel) fun h =>
  let h0 := pos h (eq5925 r) rfl
  let h1 := pos h (eq5924 r) rfl
  let h2 := pos h (eq1280 r) rfl
  let h3 := pos h (eq42 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20413 (r : Model) : Yes (asgn r) (seeds 20413) :=
  moveClause r 20413 (sparseMask 0x2492c19) (by decide +kernel) fun h =>
  let h0 := neg h (eq5926 r) rfl
  let h1 := neg h (eq294 r) rfl
  h0.1 h1

theorem seed20414 (r : Model) : Yes (asgn r) (seeds 20414) :=
  moveClause r 20414 (sparseMask 0x1b2c19) (by decide +kernel) fun h =>
  let h0 := neg h (eq5926 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.2 h1

theorem seed20415 (r : Model) : Yes (asgn r) (seeds 20415) :=
  moveClause r 20415 (sparseMask 0x1c024a2c1a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5926 r) rfl
  let h1 := pos h (eq294 r) rfl
  let h2 := pos h (eq15 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20416 (r : Model) : Yes (asgn r) (seeds 20416) :=
  moveClause r 20416 (sparseMask 0x2c192c1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5927 r) rfl
  let h1 := neg h (eq5926 r) rfl
  h0.1 h1

theorem seed20417 (r : Model) : Yes (asgn r) (seeds 20417) :=
  moveClause r 20417 (sparseMask 0xb252c1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5927 r) rfl
  let h1 := neg h (eq1428 r) rfl
  h0.2.1 h1

theorem seed20418 (r : Model) : Yes (asgn r) (seeds 20418) :=
  moveClause r 20418 (sparseMask 0x1f12c1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5927 r) rfl
  let h1 := neg h (eq250 r) rfl
  h0.2.2 h1

theorem seed20419 (r : Model) : Yes (asgn r) (seeds 20419) :=
  moveClause r 20419 (sparseMask 0x1f20b262c1a2c1c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5927 r) rfl
  let h1 := pos h (eq5926 r) rfl
  let h2 := pos h (eq1428 r) rfl
  let h3 := pos h (eq250 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20420 (r : Model) : Yes (asgn r) (seeds 20420) :=
  moveClause r 20420 (sparseMask 0x3572c1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5928 r) rfl
  let h1 := neg h (eq429 r) rfl
  h0.1 h1

theorem seed20421 (r : Model) : Yes (asgn r) (seeds 20421) :=
  moveClause r 20421 (sparseMask 0x7e03582c1e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5928 r) rfl
  let h1 := pos h (eq429 r) rfl
  let h2 := pos h (eq64 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20422 (r : Model) : Yes (asgn r) (seeds 20422) :=
  moveClause r 20422 (sparseMask 0x2c1d2c1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5929 r) rfl
  let h1 := neg h (eq5928 r) rfl
  h0.1 h1

theorem seed20423 (r : Model) : Yes (asgn r) (seeds 20423) :=
  moveClause r 20423 (sparseMask 0xb332c1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5929 r) rfl
  let h1 := neg h (eq1435 r) rfl
  h0.2.1 h1

theorem seed20424 (r : Model) : Yes (asgn r) (seeds 20424) :=
  moveClause r 20424 (sparseMask 0x3052c1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5929 r) rfl
  let h1 := neg h (eq388 r) rfl
  h0.2.2 h1

theorem seed20425 (r : Model) : Yes (asgn r) (seeds 20425) :=
  moveClause r 20425 (sparseMask 0x3060b342c1e2c20) (by decide +kernel) fun h =>
  let h0 := pos h (eq5929 r) rfl
  let h1 := pos h (eq5928 r) rfl
  let h2 := pos h (eq1435 r) rfl
  let h3 := pos h (eq388 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20426 (r : Model) : Yes (asgn r) (seeds 20426) :=
  moveClause r 20426 (sparseMask 0x45f2c21) (by decide +kernel) fun h =>
  let h0 := neg h (eq5930 r) rfl
  let h1 := neg h (eq561 r) rfl
  h0.1 h1

theorem seed20427 (r : Model) : Yes (asgn r) (seeds 20427) :=
  moveClause r 20427 (sparseMask 0xb72c21) (by decide +kernel) fun h =>
  let h0 := neg h (eq5930 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.2 h1

theorem seed20428 (r : Model) : Yes (asgn r) (seeds 20428) :=
  moveClause r 20428 (sparseMask 0xb804602c22) (by decide +kernel) fun h =>
  let h0 := pos h (eq5930 r) rfl
  let h1 := pos h (eq561 r) rfl
  let h2 := pos h (eq93 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20429 (r : Model) : Yes (asgn r) (seeds 20429) :=
  moveClause r 20429 (sparseMask 0x2c212c23) (by decide +kernel) fun h =>
  let h0 := neg h (eq5931 r) rfl
  let h1 := neg h (eq5930 r) rfl
  h0.1 h1

theorem seed20430 (r : Model) : Yes (asgn r) (seeds 20430) :=
  moveClause r 20430 (sparseMask 0xb412c23) (by decide +kernel) fun h =>
  let h0 := neg h (eq5931 r) rfl
  let h1 := neg h (eq1442 r) rfl
  h0.2.1 h1

theorem seed20431 (r : Model) : Yes (asgn r) (seeds 20431) :=
  moveClause r 20431 (sparseMask 0x4132c23) (by decide +kernel) fun h =>
  let h0 := neg h (eq5931 r) rfl
  let h1 := neg h (eq523 r) rfl
  h0.2.2 h1

theorem seed20432 (r : Model) : Yes (asgn r) (seeds 20432) :=
  moveClause r 20432 (sparseMask 0x4140b422c222c24) (by decide +kernel) fun h =>
  let h0 := pos h (eq5931 r) rfl
  let h1 := pos h (eq5930 r) rfl
  let h2 := pos h (eq1442 r) rfl
  let h3 := pos h (eq523 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20433 (r : Model) : Yes (asgn r) (seeds 20433) :=
  moveClause r 20433 (sparseMask 0xe601242c26) (by decide +kernel) fun h =>
  let h0 := pos h (eq5932 r) rfl
  let h1 := pos h (eq147 r) rfl
  let h2 := pos h (eq116 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20434 (r : Model) : Yes (asgn r) (seeds 20434) :=
  moveClause r 20434 (sparseMask 0x2c252c27) (by decide +kernel) fun h =>
  let h0 := neg h (eq5933 r) rfl
  let h1 := neg h (eq5932 r) rfl
  h0.1 h1

theorem seed20435 (r : Model) : Yes (asgn r) (seeds 20435) :=
  moveClause r 20435 (sparseMask 0xb4d2c27) (by decide +kernel) fun h =>
  let h0 := neg h (eq5933 r) rfl
  let h1 := neg h (eq1448 r) rfl
  h0.2.1 h1

theorem seed20436 (r : Model) : Yes (asgn r) (seeds 20436) :=
  moveClause r 20436 (sparseMask 0x6152c27) (by decide +kernel) fun h =>
  let h0 := neg h (eq5933 r) rfl
  let h1 := neg h (eq780 r) rfl
  h0.2.2 h1

theorem seed20437 (r : Model) : Yes (asgn r) (seeds 20437) :=
  moveClause r 20437 (sparseMask 0x14f2c29) (by decide +kernel) fun h =>
  let h0 := neg h (eq5934 r) rfl
  let h1 := neg h (eq169 r) rfl
  h0.1 h1

theorem seed20438 (r : Model) : Yes (asgn r) (seeds 20438) :=
  moveClause r 20438 (sparseMask 0xe92c29) (by decide +kernel) fun h =>
  let h0 := neg h (eq5934 r) rfl
  let h1 := neg h (eq118 r) rfl
  h0.2 h1

theorem seed20439 (r : Model) : Yes (asgn r) (seeds 20439) :=
  moveClause r 20439 (sparseMask 0xea01502c2a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5934 r) rfl
  let h1 := pos h (eq169 r) rfl
  let h2 := pos h (eq118 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20440 (r : Model) : Yes (asgn r) (seeds 20440) :=
  moveClause r 20440 (sparseMask 0x2c292c2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5935 r) rfl
  let h1 := neg h (eq5934 r) rfl
  h0.1 h1

theorem seed20441 (r : Model) : Yes (asgn r) (seeds 20441) :=
  moveClause r 20441 (sparseMask 0xb592c2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5935 r) rfl
  let h1 := neg h (eq1454 r) rfl
  h0.2.1 h1

theorem seed20442 (r : Model) : Yes (asgn r) (seeds 20442) :=
  moveClause r 20442 (sparseMask 0x6f32c2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5935 r) rfl
  let h1 := neg h (eq891 r) rfl
  h0.2.2 h1

theorem seed20443 (r : Model) : Yes (asgn r) (seeds 20443) :=
  moveClause r 20443 (sparseMask 0x6f40b5a2c2a2c2c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5935 r) rfl
  let h1 := pos h (eq5934 r) rfl
  let h2 := pos h (eq1454 r) rfl
  let h3 := pos h (eq891 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20444 (r : Model) : Yes (asgn r) (seeds 20444) :=
  moveClause r 20444 (sparseMask 0x1752c2d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5936 r) rfl
  let h1 := neg h (eq188 r) rfl
  h0.1 h1

theorem seed20445 (r : Model) : Yes (asgn r) (seeds 20445) :=
  moveClause r 20445 (sparseMask 0xed2c2d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5936 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.2 h1

theorem seed20446 (r : Model) : Yes (asgn r) (seeds 20446) :=
  moveClause r 20446 (sparseMask 0xee01762c2e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5936 r) rfl
  let h1 := pos h (eq188 r) rfl
  let h2 := pos h (eq120 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20447 (r : Model) : Yes (asgn r) (seeds 20447) :=
  moveClause r 20447 (sparseMask 0x2c2d2c2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5937 r) rfl
  let h1 := neg h (eq5936 r) rfl
  h0.1 h1

theorem seed20448 (r : Model) : Yes (asgn r) (seeds 20448) :=
  moveClause r 20448 (sparseMask 0xb632c2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5937 r) rfl
  let h1 := neg h (eq1459 r) rfl
  h0.2.1 h1

theorem seed20449 (r : Model) : Yes (asgn r) (seeds 20449) :=
  moveClause r 20449 (sparseMask 0x7bb2c2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5937 r) rfl
  let h1 := neg h (eq991 r) rfl
  h0.2.2 h1

theorem seed20450 (r : Model) : Yes (asgn r) (seeds 20450) :=
  moveClause r 20450 (sparseMask 0x7bc0b642c2e2c30) (by decide +kernel) fun h =>
  let h0 := pos h (eq5937 r) rfl
  let h1 := pos h (eq5936 r) rfl
  let h2 := pos h (eq1459 r) rfl
  let h3 := pos h (eq991 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20451 (r : Model) : Yes (asgn r) (seeds 20451) :=
  moveClause r 20451 (sparseMask 0x1992c31) (by decide +kernel) fun h =>
  let h0 := neg h (eq5938 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed20452 (r : Model) : Yes (asgn r) (seeds 20452) :=
  moveClause r 20452 (sparseMask 0xf52c31) (by decide +kernel) fun h =>
  let h0 := neg h (eq5938 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.2 h1

theorem seed20453 (r : Model) : Yes (asgn r) (seeds 20453) :=
  moveClause r 20453 (sparseMask 0xf6019a2c32) (by decide +kernel) fun h =>
  let h0 := pos h (eq5938 r) rfl
  let h1 := pos h (eq206 r) rfl
  let h2 := pos h (eq124 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20454 (r : Model) : Yes (asgn r) (seeds 20454) :=
  moveClause r 20454 (sparseMask 0x2c312c33) (by decide +kernel) fun h =>
  let h0 := neg h (eq5939 r) rfl
  let h1 := neg h (eq5938 r) rfl
  h0.1 h1

theorem seed20455 (r : Model) : Yes (asgn r) (seeds 20455) :=
  moveClause r 20455 (sparseMask 0xb712c33) (by decide +kernel) fun h =>
  let h0 := neg h (eq5939 r) rfl
  let h1 := neg h (eq1466 r) rfl
  h0.2.1 h1

theorem seed20456 (r : Model) : Yes (asgn r) (seeds 20456) :=
  moveClause r 20456 (sparseMask 0x9092c33) (by decide +kernel) fun h =>
  let h0 := neg h (eq5939 r) rfl
  let h1 := neg h (eq1158 r) rfl
  h0.2.2 h1

theorem seed20457 (r : Model) : Yes (asgn r) (seeds 20457) :=
  moveClause r 20457 (sparseMask 0x90a0b722c322c34) (by decide +kernel) fun h =>
  let h0 := pos h (eq5939 r) rfl
  let h1 := pos h (eq5938 r) rfl
  let h2 := pos h (eq1466 r) rfl
  let h3 := pos h (eq1158 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20458 (r : Model) : Yes (asgn r) (seeds 20458) :=
  moveClause r 20458 (sparseMask 0x19d2c35) (by decide +kernel) fun h =>
  let h0 := neg h (eq5940 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed20459 (r : Model) : Yes (asgn r) (seeds 20459) :=
  moveClause r 20459 (sparseMask 0xf92c35) (by decide +kernel) fun h =>
  let h0 := neg h (eq5940 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.2 h1

theorem seed20460 (r : Model) : Yes (asgn r) (seeds 20460) :=
  moveClause r 20460 (sparseMask 0xfa019e2c36) (by decide +kernel) fun h =>
  let h0 := pos h (eq5940 r) rfl
  let h1 := pos h (eq208 r) rfl
  let h2 := pos h (eq126 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20461 (r : Model) : Yes (asgn r) (seeds 20461) :=
  moveClause r 20461 (sparseMask 0x2c352c37) (by decide +kernel) fun h =>
  let h0 := neg h (eq5941 r) rfl
  let h1 := neg h (eq5940 r) rfl
  h0.1 h1

theorem seed20462 (r : Model) : Yes (asgn r) (seeds 20462) :=
  moveClause r 20462 (sparseMask 0xb752c37) (by decide +kernel) fun h =>
  let h0 := neg h (eq5941 r) rfl
  let h1 := neg h (eq1468 r) rfl
  h0.2.1 h1

theorem seed20463 (r : Model) : Yes (asgn r) (seeds 20463) :=
  moveClause r 20463 (sparseMask 0x97d2c37) (by decide +kernel) fun h =>
  let h0 := neg h (eq5941 r) rfl
  let h1 := neg h (eq1216 r) rfl
  h0.2.2 h1

theorem seed20464 (r : Model) : Yes (asgn r) (seeds 20464) :=
  moveClause r 20464 (sparseMask 0x97e0b762c362c38) (by decide +kernel) fun h =>
  let h0 := pos h (eq5941 r) rfl
  let h1 := pos h (eq5940 r) rfl
  let h2 := pos h (eq1468 r) rfl
  let h3 := pos h (eq1216 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20466 (r : Model) : Yes (asgn r) (seeds 20466) :=
  moveClause r 20466 (sparseMask 0xe12c39) (by decide +kernel) fun h =>
  let h0 := neg h (eq5942 r) rfl
  let h1 := neg h (eq114 r) rfl
  h0.1 h1

theorem seed20467 (r : Model) : Yes (asgn r) (seeds 20467) :=
  moveClause r 20467 (sparseMask 0x5800e22c3a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5942 r) rfl
  let h1 := pos h (eq114 r) rfl
  let h2 := pos h (eq45 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20468 (r : Model) : Yes (asgn r) (seeds 20468) :=
  moveClause r 20468 (sparseMask 0x2c392c3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5943 r) rfl
  let h1 := neg h (eq5942 r) rfl
  h0.1 h1

theorem seed20469 (r : Model) : Yes (asgn r) (seeds 20469) :=
  moveClause r 20469 (sparseMask 0x9fd2c3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5943 r) rfl
  let h1 := neg h (eq1280 r) rfl
  h0.2.1 h1

theorem seed20470 (r : Model) : Yes (asgn r) (seeds 20470) :=
  moveClause r 20470 (sparseMask 0x5b2c3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5943 r) rfl
  let h1 := neg h (eq47 r) rfl
  h0.2.2 h1

theorem seed20471 (r : Model) : Yes (asgn r) (seeds 20471) :=
  moveClause r 20471 (sparseMask 0x5c09fe2c3a2c3c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5943 r) rfl
  let h1 := pos h (eq5942 r) rfl
  let h2 := pos h (eq1280 r) rfl
  let h3 := pos h (eq47 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20472 (r : Model) : Yes (asgn r) (seeds 20472) :=
  moveClause r 20472 (sparseMask 0x2492c3d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5944 r) rfl
  let h1 := neg h (eq294 r) rfl
  h0.1 h1

theorem seed20473 (r : Model) : Yes (asgn r) (seeds 20473) :=
  moveClause r 20473 (sparseMask 0x212c3d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5944 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.2 h1

theorem seed20474 (r : Model) : Yes (asgn r) (seeds 20474) :=
  moveClause r 20474 (sparseMask 0x22024a2c3e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5944 r) rfl
  let h1 := pos h (eq294 r) rfl
  let h2 := pos h (eq18 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20475 (r : Model) : Yes (asgn r) (seeds 20475) :=
  moveClause r 20475 (sparseMask 0x2c3d2c3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5945 r) rfl
  let h1 := neg h (eq5944 r) rfl
  h0.1 h1

theorem seed20476 (r : Model) : Yes (asgn r) (seeds 20476) :=
  moveClause r 20476 (sparseMask 0xb252c3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5945 r) rfl
  let h1 := neg h (eq1428 r) rfl
  h0.2.1 h1

theorem seed20477 (r : Model) : Yes (asgn r) (seeds 20477) :=
  moveClause r 20477 (sparseMask 0x1f72c3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5945 r) rfl
  let h1 := neg h (eq253 r) rfl
  h0.2.2 h1

theorem seed20478 (r : Model) : Yes (asgn r) (seeds 20478) :=
  moveClause r 20478 (sparseMask 0x1f80b262c3e2c40) (by decide +kernel) fun h =>
  let h0 := pos h (eq5945 r) rfl
  let h1 := pos h (eq5944 r) rfl
  let h2 := pos h (eq1428 r) rfl
  let h3 := pos h (eq253 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20479 (r : Model) : Yes (asgn r) (seeds 20479) :=
  moveClause r 20479 (sparseMask 0x3572c41) (by decide +kernel) fun h =>
  let h0 := neg h (eq5946 r) rfl
  let h1 := neg h (eq429 r) rfl
  h0.1 h1

theorem seed20480 (r : Model) : Yes (asgn r) (seeds 20480) :=
  moveClause r 20480 (sparseMask 0x8203582c42) (by decide +kernel) fun h =>
  let h0 := pos h (eq5946 r) rfl
  let h1 := pos h (eq429 r) rfl
  let h2 := pos h (eq66 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20481 (r : Model) : Yes (asgn r) (seeds 20481) :=
  moveClause r 20481 (sparseMask 0x2c412c43) (by decide +kernel) fun h =>
  let h0 := neg h (eq5947 r) rfl
  let h1 := neg h (eq5946 r) rfl
  h0.1 h1

theorem seed20482 (r : Model) : Yes (asgn r) (seeds 20482) :=
  moveClause r 20482 (sparseMask 0xb332c43) (by decide +kernel) fun h =>
  let h0 := neg h (eq5947 r) rfl
  let h1 := neg h (eq1435 r) rfl
  h0.2.1 h1

theorem seed20483 (r : Model) : Yes (asgn r) (seeds 20483) :=
  moveClause r 20483 (sparseMask 0x30b2c43) (by decide +kernel) fun h =>
  let h0 := neg h (eq5947 r) rfl
  let h1 := neg h (eq391 r) rfl
  h0.2.2 h1

theorem seed20484 (r : Model) : Yes (asgn r) (seeds 20484) :=
  moveClause r 20484 (sparseMask 0x30c0b342c422c44) (by decide +kernel) fun h =>
  let h0 := pos h (eq5947 r) rfl
  let h1 := pos h (eq5946 r) rfl
  let h2 := pos h (eq1435 r) rfl
  let h3 := pos h (eq391 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20485 (r : Model) : Yes (asgn r) (seeds 20485) :=
  moveClause r 20485 (sparseMask 0x45f2c45) (by decide +kernel) fun h =>
  let h0 := neg h (eq5948 r) rfl
  let h1 := neg h (eq561 r) rfl
  h0.1 h1

theorem seed20486 (r : Model) : Yes (asgn r) (seeds 20486) :=
  moveClause r 20486 (sparseMask 0xbb2c45) (by decide +kernel) fun h =>
  let h0 := neg h (eq5948 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.2 h1

theorem seed20487 (r : Model) : Yes (asgn r) (seeds 20487) :=
  moveClause r 20487 (sparseMask 0xbc04602c46) (by decide +kernel) fun h =>
  let h0 := pos h (eq5948 r) rfl
  let h1 := pos h (eq561 r) rfl
  let h2 := pos h (eq95 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20488 (r : Model) : Yes (asgn r) (seeds 20488) :=
  moveClause r 20488 (sparseMask 0x2c452c47) (by decide +kernel) fun h =>
  let h0 := neg h (eq5949 r) rfl
  let h1 := neg h (eq5948 r) rfl
  h0.1 h1

theorem seed20489 (r : Model) : Yes (asgn r) (seeds 20489) :=
  moveClause r 20489 (sparseMask 0xb412c47) (by decide +kernel) fun h =>
  let h0 := neg h (eq5949 r) rfl
  let h1 := neg h (eq1442 r) rfl
  h0.2.1 h1

theorem seed20490 (r : Model) : Yes (asgn r) (seeds 20490) :=
  moveClause r 20490 (sparseMask 0x4192c47) (by decide +kernel) fun h =>
  let h0 := neg h (eq5949 r) rfl
  let h1 := neg h (eq526 r) rfl
  h0.2.2 h1

theorem seed20491 (r : Model) : Yes (asgn r) (seeds 20491) :=
  moveClause r 20491 (sparseMask 0x41a0b422c462c48) (by decide +kernel) fun h =>
  let h0 := pos h (eq5949 r) rfl
  let h1 := pos h (eq5948 r) rfl
  let h2 := pos h (eq1442 r) rfl
  let h3 := pos h (eq526 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20492 (r : Model) : Yes (asgn r) (seeds 20492) :=
  moveClause r 20492 (sparseMask 0x1272c49) (by decide +kernel) fun h =>
  let h0 := neg h (eq5950 r) rfl
  let h1 := neg h (eq149 r) rfl
  h0.1 h1

theorem seed20493 (r : Model) : Yes (asgn r) (seeds 20493) :=
  moveClause r 20493 (sparseMask 0xe52c49) (by decide +kernel) fun h =>
  let h0 := neg h (eq5950 r) rfl
  let h1 := neg h (eq116 r) rfl
  h0.2 h1

theorem seed20494 (r : Model) : Yes (asgn r) (seeds 20494) :=
  moveClause r 20494 (sparseMask 0xe601282c4a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5950 r) rfl
  let h1 := pos h (eq149 r) rfl
  let h2 := pos h (eq116 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20495 (r : Model) : Yes (asgn r) (seeds 20495) :=
  moveClause r 20495 (sparseMask 0x2c492c4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5951 r) rfl
  let h1 := neg h (eq5950 r) rfl
  h0.1 h1

theorem seed20496 (r : Model) : Yes (asgn r) (seeds 20496) :=
  moveClause r 20496 (sparseMask 0xb4d2c4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5951 r) rfl
  let h1 := neg h (eq1448 r) rfl
  h0.2.1 h1

theorem seed20497 (r : Model) : Yes (asgn r) (seeds 20497) :=
  moveClause r 20497 (sparseMask 0x61b2c4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5951 r) rfl
  let h1 := neg h (eq783 r) rfl
  h0.2.2 h1

theorem seed20498 (r : Model) : Yes (asgn r) (seeds 20498) :=
  moveClause r 20498 (sparseMask 0x61c0b4e2c4a2c4c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5951 r) rfl
  let h1 := pos h (eq5950 r) rfl
  let h2 := pos h (eq1448 r) rfl
  let h3 := pos h (eq783 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20499 (r : Model) : Yes (asgn r) (seeds 20499) :=
  moveClause r 20499 (sparseMask 0x1532c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5952 r) rfl
  let h1 := neg h (eq171 r) rfl
  h0.1 h1

theorem seed20500 (r : Model) : Yes (asgn r) (seeds 20500) :=
  moveClause r 20500 (sparseMask 0xe92c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5952 r) rfl
  let h1 := neg h (eq118 r) rfl
  h0.2 h1

theorem seed20501 (r : Model) : Yes (asgn r) (seeds 20501) :=
  moveClause r 20501 (sparseMask 0xea01542c4e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5952 r) rfl
  let h1 := pos h (eq171 r) rfl
  let h2 := pos h (eq118 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20502 (r : Model) : Yes (asgn r) (seeds 20502) :=
  moveClause r 20502 (sparseMask 0x2c4d2c4f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5953 r) rfl
  let h1 := neg h (eq5952 r) rfl
  h0.1 h1

theorem seed20503 (r : Model) : Yes (asgn r) (seeds 20503) :=
  moveClause r 20503 (sparseMask 0xb592c4f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5953 r) rfl
  let h1 := neg h (eq1454 r) rfl
  h0.2.1 h1

theorem seed20504 (r : Model) : Yes (asgn r) (seeds 20504) :=
  moveClause r 20504 (sparseMask 0x6f92c4f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5953 r) rfl
  let h1 := neg h (eq894 r) rfl
  h0.2.2 h1

theorem seed20505 (r : Model) : Yes (asgn r) (seeds 20505) :=
  moveClause r 20505 (sparseMask 0x6fa0b5a2c4e2c50) (by decide +kernel) fun h =>
  let h0 := pos h (eq5953 r) rfl
  let h1 := pos h (eq5952 r) rfl
  let h2 := pos h (eq1454 r) rfl
  let h3 := pos h (eq894 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20506 (r : Model) : Yes (asgn r) (seeds 20506) :=
  moveClause r 20506 (sparseMask 0x1792c51) (by decide +kernel) fun h =>
  let h0 := neg h (eq5954 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.1 h1

theorem seed20507 (r : Model) : Yes (asgn r) (seeds 20507) :=
  moveClause r 20507 (sparseMask 0xed2c51) (by decide +kernel) fun h =>
  let h0 := neg h (eq5954 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.2 h1

theorem seed20508 (r : Model) : Yes (asgn r) (seeds 20508) :=
  moveClause r 20508 (sparseMask 0xee017a2c52) (by decide +kernel) fun h =>
  let h0 := pos h (eq5954 r) rfl
  let h1 := pos h (eq190 r) rfl
  let h2 := pos h (eq120 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20509 (r : Model) : Yes (asgn r) (seeds 20509) :=
  moveClause r 20509 (sparseMask 0x2c512c53) (by decide +kernel) fun h =>
  let h0 := neg h (eq5955 r) rfl
  let h1 := neg h (eq5954 r) rfl
  h0.1 h1

theorem seed20510 (r : Model) : Yes (asgn r) (seeds 20510) :=
  moveClause r 20510 (sparseMask 0xb632c53) (by decide +kernel) fun h =>
  let h0 := neg h (eq5955 r) rfl
  let h1 := neg h (eq1459 r) rfl
  h0.2.1 h1

theorem seed20511 (r : Model) : Yes (asgn r) (seeds 20511) :=
  moveClause r 20511 (sparseMask 0x7c12c53) (by decide +kernel) fun h =>
  let h0 := neg h (eq5955 r) rfl
  let h1 := neg h (eq994 r) rfl
  h0.2.2 h1

theorem seed20512 (r : Model) : Yes (asgn r) (seeds 20512) :=
  moveClause r 20512 (sparseMask 0x7c20b642c522c54) (by decide +kernel) fun h =>
  let h0 := pos h (eq5955 r) rfl
  let h1 := pos h (eq5954 r) rfl
  let h2 := pos h (eq1459 r) rfl
  let h3 := pos h (eq994 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20513 (r : Model) : Yes (asgn r) (seeds 20513) :=
  moveClause r 20513 (sparseMask 0x1992c55) (by decide +kernel) fun h =>
  let h0 := neg h (eq5956 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed20514 (r : Model) : Yes (asgn r) (seeds 20514) :=
  moveClause r 20514 (sparseMask 0xf12c55) (by decide +kernel) fun h =>
  let h0 := neg h (eq5956 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.2 h1

theorem seed20515 (r : Model) : Yes (asgn r) (seeds 20515) :=
  moveClause r 20515 (sparseMask 0xf2019a2c56) (by decide +kernel) fun h =>
  let h0 := pos h (eq5956 r) rfl
  let h1 := pos h (eq206 r) rfl
  let h2 := pos h (eq122 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20516 (r : Model) : Yes (asgn r) (seeds 20516) :=
  moveClause r 20516 (sparseMask 0x2c552c57) (by decide +kernel) fun h =>
  let h0 := neg h (eq5957 r) rfl
  let h1 := neg h (eq5956 r) rfl
  h0.1 h1

theorem seed20517 (r : Model) : Yes (asgn r) (seeds 20517) :=
  moveClause r 20517 (sparseMask 0xb6b2c57) (by decide +kernel) fun h =>
  let h0 := neg h (eq5957 r) rfl
  let h1 := neg h (eq1463 r) rfl
  h0.2.1 h1

theorem seed20518 (r : Model) : Yes (asgn r) (seeds 20518) :=
  moveClause r 20518 (sparseMask 0x8732c57) (by decide +kernel) fun h =>
  let h0 := neg h (eq5957 r) rfl
  let h1 := neg h (eq1083 r) rfl
  h0.2.2 h1

theorem seed20519 (r : Model) : Yes (asgn r) (seeds 20519) :=
  moveClause r 20519 (sparseMask 0x8740b6c2c562c58) (by decide +kernel) fun h =>
  let h0 := pos h (eq5957 r) rfl
  let h1 := pos h (eq5956 r) rfl
  let h2 := pos h (eq1463 r) rfl
  let h3 := pos h (eq1083 r) rfl
  h0 ⟨h1,h2,h3⟩

end ElevenFiveSAT
