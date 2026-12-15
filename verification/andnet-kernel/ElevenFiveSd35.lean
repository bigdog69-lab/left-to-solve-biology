import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed6300 (r : Model) : Yes (asgn r) (seeds 6300) :=
  moveClause r 6300 (sparseMask 0x220f61) (by decide +kernel) fun h =>
  let h0 := neg h (eq1975 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed6301 (r : Model) : Yes (asgn r) (seeds 6301) :=
  moveClause r 6301 (sparseMask 0x1880f61) (by decide +kernel) fun h =>
  let h0 := neg h (eq1975 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed6304 (r : Model) : Yes (asgn r) (seeds 6304) :=
  moveClause r 6304 (sparseMask 0x1fb02b108f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq255 r) rfl
  let h1 := neg h (eq1149 r) rfl
  let h2 := neg h (eq346 r) rfl
  r.q.triangle 1 10 8 h0 h1 h2

theorem seed6306 (r : Model) : Yes (asgn r) (seeds 6306) :=
  moveClause r 6306 (sparseMask 0x220f63) (by decide +kernel) fun h =>
  let h0 := neg h (eq1976 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2.1

theorem seed6307 (r : Model) : Yes (asgn r) (seeds 6307) :=
  moveClause r 6307 (sparseMask 0x1a40f63) (by decide +kernel) fun h =>
  let h0 := neg h (eq1976 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed6310 (r : Model) : Yes (asgn r) (seeds 6310) :=
  moveClause r 6310 (sparseMask 0x1fb02c5096f) (by decide +kernel) fun h =>
  let h0 := neg h (eq255 r) rfl
  let h1 := neg h (eq1209 r) rfl
  let h2 := neg h (eq356 r) rfl
  r.q.triangle 1 10 9 h0 h1 h2

theorem seed6314 (r : Model) : Yes (asgn r) (seeds 6314) :=
  moveClause r 6314 (sparseMask 0x2e0f65) (by decide +kernel) fun h =>
  let h0 := neg h (eq1977 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed6315 (r : Model) : Yes (asgn r) (seeds 6315) :=
  moveClause r 6315 (sparseMask 0x720f65) (by decide +kernel) fun h =>
  let h0 := neg h (eq1977 r) rfl
  let h1 := pos h (eq58 r) rfl
  h1 h0.2.2

theorem seed6316 (r : Model) : Yes (asgn r) (seeds 6316) :=
  moveClause r 6316 (sparseMask 0x390f67) (by decide +kernel) fun h =>
  let h0 := neg h (eq1978 r) rfl
  let h1 := neg h (eq30 r) rfl
  h0.1 h1

theorem seed6317 (r : Model) : Yes (asgn r) (seeds 6317) :=
  moveClause r 6317 (sparseMask 0x380f67) (by decide +kernel) fun h =>
  let h0 := neg h (eq1978 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed6318 (r : Model) : Yes (asgn r) (seeds 6318) :=
  moveClause r 6318 (sparseMask 0x760f67) (by decide +kernel) fun h =>
  let h0 := neg h (eq1978 r) rfl
  let h1 := pos h (eq60 r) rfl
  h1 h0.2.2

theorem seed6319 (r : Model) : Yes (asgn r) (seeds 6319) :=
  moveClause r 6319 (sparseMask 0x430f69) (by decide +kernel) fun h =>
  let h0 := neg h (eq1979 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.1 h1

theorem seed6320 (r : Model) : Yes (asgn r) (seeds 6320) :=
  moveClause r 6320 (sparseMask 0x420f69) (by decide +kernel) fun h =>
  let h0 := neg h (eq1979 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed6321 (r : Model) : Yes (asgn r) (seeds 6321) :=
  moveClause r 6321 (sparseMask 0x7a0f69) (by decide +kernel) fun h =>
  let h0 := neg h (eq1979 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2.2

theorem seed6322 (r : Model) : Yes (asgn r) (seeds 6322) :=
  moveClause r 6322 (sparseMask 0x4d0f6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1980 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed6323 (r : Model) : Yes (asgn r) (seeds 6323) :=
  moveClause r 6323 (sparseMask 0x4c0f6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1980 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed6324 (r : Model) : Yes (asgn r) (seeds 6324) :=
  moveClause r 6324 (sparseMask 0x7e0f6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1980 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.2

theorem seed6325 (r : Model) : Yes (asgn r) (seeds 6325) :=
  moveClause r 6325 (sparseMask 0x570f6d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1981 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

theorem seed6326 (r : Model) : Yes (asgn r) (seeds 6326) :=
  moveClause r 6326 (sparseMask 0x560f6d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1981 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed6327 (r : Model) : Yes (asgn r) (seeds 6327) :=
  moveClause r 6327 (sparseMask 0x820f6d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1981 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.2

theorem seed6328 (r : Model) : Yes (asgn r) (seeds 6328) :=
  moveClause r 6328 (sparseMask 0x610f6f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1982 r) rfl
  let h1 := neg h (eq50 r) rfl
  h0.1 h1

theorem seed6329 (r : Model) : Yes (asgn r) (seeds 6329) :=
  moveClause r 6329 (sparseMask 0x600f6f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1982 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed6330 (r : Model) : Yes (asgn r) (seeds 6330) :=
  moveClause r 6330 (sparseMask 0x860f6f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1982 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.2

theorem seed6332 (r : Model) : Yes (asgn r) (seeds 6332) :=
  moveClause r 6332 (sparseMask 0x6f00a50337) (by decide +kernel) fun h =>
  let h0 := neg h (eq57 r) rfl
  let h1 := neg h (eq84 r) rfl
  let h2 := neg h (eq413 r) rfl
  r.q.triangle 2 0 3 h0 h1 h2

theorem seed6334 (r : Model) : Yes (asgn r) (seeds 6334) :=
  moveClause r 6334 (sparseMask 0x2f0f71) (by decide +kernel) fun h =>
  let h0 := neg h (eq1983 r) rfl
  let h1 := neg h (eq25 r) rfl
  h0.1 h1

theorem seed6335 (r : Model) : Yes (asgn r) (seeds 6335) :=
  moveClause r 6335 (sparseMask 0x720f71) (by decide +kernel) fun h =>
  let h0 := neg h (eq1983 r) rfl
  let h1 := pos h (eq58 r) rfl
  h1 h0.2.1

theorem seed6336 (r : Model) : Yes (asgn r) (seeds 6336) :=
  moveClause r 6336 (sparseMask 0xc60f71) (by decide +kernel) fun h =>
  let h0 := neg h (eq1983 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.2

theorem seed6337 (r : Model) : Yes (asgn r) (seeds 6337) :=
  moveClause r 6337 (sparseMask 0x390f73) (by decide +kernel) fun h =>
  let h0 := neg h (eq1984 r) rfl
  let h1 := neg h (eq30 r) rfl
  h0.1 h1

theorem seed6338 (r : Model) : Yes (asgn r) (seeds 6338) :=
  moveClause r 6338 (sparseMask 0x760f73) (by decide +kernel) fun h =>
  let h0 := neg h (eq1984 r) rfl
  let h1 := pos h (eq60 r) rfl
  h1 h0.2.1

theorem seed6339 (r : Model) : Yes (asgn r) (seeds 6339) :=
  moveClause r 6339 (sparseMask 0xca0f73) (by decide +kernel) fun h =>
  let h0 := neg h (eq1984 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.2

theorem seed6340 (r : Model) : Yes (asgn r) (seeds 6340) :=
  moveClause r 6340 (sparseMask 0x430f75) (by decide +kernel) fun h =>
  let h0 := neg h (eq1985 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.1 h1

theorem seed6341 (r : Model) : Yes (asgn r) (seeds 6341) :=
  moveClause r 6341 (sparseMask 0x7a0f75) (by decide +kernel) fun h =>
  let h0 := neg h (eq1985 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2.1

theorem seed6342 (r : Model) : Yes (asgn r) (seeds 6342) :=
  moveClause r 6342 (sparseMask 0xce0f75) (by decide +kernel) fun h =>
  let h0 := neg h (eq1985 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.2

theorem seed6343 (r : Model) : Yes (asgn r) (seeds 6343) :=
  moveClause r 6343 (sparseMask 0x4d0f77) (by decide +kernel) fun h =>
  let h0 := neg h (eq1986 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed6344 (r : Model) : Yes (asgn r) (seeds 6344) :=
  moveClause r 6344 (sparseMask 0x7e0f77) (by decide +kernel) fun h =>
  let h0 := neg h (eq1986 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.1

theorem seed6345 (r : Model) : Yes (asgn r) (seeds 6345) :=
  moveClause r 6345 (sparseMask 0xd20f77) (by decide +kernel) fun h =>
  let h0 := neg h (eq1986 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.2

theorem seed6346 (r : Model) : Yes (asgn r) (seeds 6346) :=
  moveClause r 6346 (sparseMask 0x570f79) (by decide +kernel) fun h =>
  let h0 := neg h (eq1987 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

theorem seed6347 (r : Model) : Yes (asgn r) (seeds 6347) :=
  moveClause r 6347 (sparseMask 0x820f79) (by decide +kernel) fun h =>
  let h0 := neg h (eq1987 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.1

theorem seed6348 (r : Model) : Yes (asgn r) (seeds 6348) :=
  moveClause r 6348 (sparseMask 0xd60f79) (by decide +kernel) fun h =>
  let h0 := neg h (eq1987 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.2

theorem seed6349 (r : Model) : Yes (asgn r) (seeds 6349) :=
  moveClause r 6349 (sparseMask 0x860f7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1988 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.1

theorem seed6350 (r : Model) : Yes (asgn r) (seeds 6350) :=
  moveClause r 6350 (sparseMask 0xda0f7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1988 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.2

theorem seed6352 (r : Model) : Yes (asgn r) (seeds 6352) :=
  moveClause r 6352 (sparseMask 0x6f00df0359) (by decide +kernel) fun h =>
  let h0 := neg h (eq57 r) rfl
  let h1 := neg h (eq113 r) rfl
  let h2 := neg h (eq430 r) rfl
  r.q.triangle 2 0 4 h0 h1 h2

theorem seed6354 (r : Model) : Yes (asgn r) (seeds 6354) :=
  moveClause r 6354 (sparseMask 0x2f0f7d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1989 r) rfl
  let h1 := neg h (eq25 r) rfl
  h0.1 h1

theorem seed6355 (r : Model) : Yes (asgn r) (seeds 6355) :=
  moveClause r 6355 (sparseMask 0x720f7d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1989 r) rfl
  let h1 := pos h (eq58 r) rfl
  h1 h0.2.1

theorem seed6356 (r : Model) : Yes (asgn r) (seeds 6356) :=
  moveClause r 6356 (sparseMask 0x1000f7d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1989 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2.2

theorem seed6357 (r : Model) : Yes (asgn r) (seeds 6357) :=
  moveClause r 6357 (sparseMask 0x390f7f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1990 r) rfl
  let h1 := neg h (eq30 r) rfl
  h0.1 h1

theorem seed6358 (r : Model) : Yes (asgn r) (seeds 6358) :=
  moveClause r 6358 (sparseMask 0x760f7f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1990 r) rfl
  let h1 := pos h (eq60 r) rfl
  h1 h0.2.1

theorem seed6359 (r : Model) : Yes (asgn r) (seeds 6359) :=
  moveClause r 6359 (sparseMask 0x1040f7f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1990 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.2

theorem seed6360 (r : Model) : Yes (asgn r) (seeds 6360) :=
  moveClause r 6360 (sparseMask 0x430f81) (by decide +kernel) fun h =>
  let h0 := neg h (eq1991 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.1 h1

theorem seed6361 (r : Model) : Yes (asgn r) (seeds 6361) :=
  moveClause r 6361 (sparseMask 0x7a0f81) (by decide +kernel) fun h =>
  let h0 := neg h (eq1991 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2.1

theorem seed6362 (r : Model) : Yes (asgn r) (seeds 6362) :=
  moveClause r 6362 (sparseMask 0x1080f81) (by decide +kernel) fun h =>
  let h0 := neg h (eq1991 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.2

theorem seed6363 (r : Model) : Yes (asgn r) (seeds 6363) :=
  moveClause r 6363 (sparseMask 0x4d0f83) (by decide +kernel) fun h =>
  let h0 := neg h (eq1992 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed6364 (r : Model) : Yes (asgn r) (seeds 6364) :=
  moveClause r 6364 (sparseMask 0x7e0f83) (by decide +kernel) fun h =>
  let h0 := neg h (eq1992 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.1

theorem seed6365 (r : Model) : Yes (asgn r) (seeds 6365) :=
  moveClause r 6365 (sparseMask 0x10c0f83) (by decide +kernel) fun h =>
  let h0 := neg h (eq1992 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.2

theorem seed6366 (r : Model) : Yes (asgn r) (seeds 6366) :=
  moveClause r 6366 (sparseMask 0x570f85) (by decide +kernel) fun h =>
  let h0 := neg h (eq1993 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

theorem seed6367 (r : Model) : Yes (asgn r) (seeds 6367) :=
  moveClause r 6367 (sparseMask 0x820f85) (by decide +kernel) fun h =>
  let h0 := neg h (eq1993 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.1

theorem seed6368 (r : Model) : Yes (asgn r) (seeds 6368) :=
  moveClause r 6368 (sparseMask 0x1100f85) (by decide +kernel) fun h =>
  let h0 := neg h (eq1993 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.2

theorem seed6369 (r : Model) : Yes (asgn r) (seeds 6369) :=
  moveClause r 6369 (sparseMask 0x610f87) (by decide +kernel) fun h =>
  let h0 := neg h (eq1994 r) rfl
  let h1 := neg h (eq50 r) rfl
  h0.1 h1

theorem seed6370 (r : Model) : Yes (asgn r) (seeds 6370) :=
  moveClause r 6370 (sparseMask 0x860f87) (by decide +kernel) fun h =>
  let h0 := neg h (eq1994 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.1

theorem seed6371 (r : Model) : Yes (asgn r) (seeds 6371) :=
  moveClause r 6371 (sparseMask 0x1140f87) (by decide +kernel) fun h =>
  let h0 := neg h (eq1994 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.2

theorem seed6373 (r : Model) : Yes (asgn r) (seeds 6373) :=
  moveClause r 6373 (sparseMask 0x31006f0377) (by decide +kernel) fun h =>
  let h0 := neg h (eq57 r) rfl
  let h1 := neg h (eq26 r) rfl
  let h2 := neg h (eq445 r) rfl
  r.q.triangle 2 0 5 h0 h1 h2

theorem seed6375 (r : Model) : Yes (asgn r) (seeds 6375) :=
  moveClause r 6375 (sparseMask 0x390f89) (by decide +kernel) fun h =>
  let h0 := neg h (eq1995 r) rfl
  let h1 := neg h (eq30 r) rfl
  h0.1 h1

theorem seed6376 (r : Model) : Yes (asgn r) (seeds 6376) :=
  moveClause r 6376 (sparseMask 0x760f89) (by decide +kernel) fun h =>
  let h0 := neg h (eq1995 r) rfl
  let h1 := pos h (eq60 r) rfl
  h1 h0.2.1

theorem seed6377 (r : Model) : Yes (asgn r) (seeds 6377) :=
  moveClause r 6377 (sparseMask 0x1320f89) (by decide +kernel) fun h =>
  let h0 := neg h (eq1995 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.2

theorem seed6378 (r : Model) : Yes (asgn r) (seeds 6378) :=
  moveClause r 6378 (sparseMask 0x430f8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1996 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.1 h1

theorem seed6379 (r : Model) : Yes (asgn r) (seeds 6379) :=
  moveClause r 6379 (sparseMask 0x7a0f8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1996 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2.1

theorem seed6380 (r : Model) : Yes (asgn r) (seeds 6380) :=
  moveClause r 6380 (sparseMask 0x1360f8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1996 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.2

theorem seed6381 (r : Model) : Yes (asgn r) (seeds 6381) :=
  moveClause r 6381 (sparseMask 0x4d0f8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1997 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed6382 (r : Model) : Yes (asgn r) (seeds 6382) :=
  moveClause r 6382 (sparseMask 0x7e0f8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1997 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.1

theorem seed6383 (r : Model) : Yes (asgn r) (seeds 6383) :=
  moveClause r 6383 (sparseMask 0x13a0f8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1997 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.2

theorem seed6384 (r : Model) : Yes (asgn r) (seeds 6384) :=
  moveClause r 6384 (sparseMask 0x570f8f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1998 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

theorem seed6385 (r : Model) : Yes (asgn r) (seeds 6385) :=
  moveClause r 6385 (sparseMask 0x820f8f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1998 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.1

theorem seed6386 (r : Model) : Yes (asgn r) (seeds 6386) :=
  moveClause r 6386 (sparseMask 0x13e0f8f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1998 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.2

theorem seed6387 (r : Model) : Yes (asgn r) (seeds 6387) :=
  moveClause r 6387 (sparseMask 0x860f91) (by decide +kernel) fun h =>
  let h0 := neg h (eq1999 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.1

theorem seed6388 (r : Model) : Yes (asgn r) (seeds 6388) :=
  moveClause r 6388 (sparseMask 0x1420f91) (by decide +kernel) fun h =>
  let h0 := neg h (eq1999 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.2

theorem seed6391 (r : Model) : Yes (asgn r) (seeds 6391) :=
  moveClause r 6391 (sparseMask 0x430f93) (by decide +kernel) fun h =>
  let h0 := neg h (eq2000 r) rfl
  let h1 := neg h (eq35 r) rfl
  h0.1 h1

theorem seed6392 (r : Model) : Yes (asgn r) (seeds 6392) :=
  moveClause r 6392 (sparseMask 0x7a0f93) (by decide +kernel) fun h =>
  let h0 := neg h (eq2000 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2.1

theorem seed6393 (r : Model) : Yes (asgn r) (seeds 6393) :=
  moveClause r 6393 (sparseMask 0x15e0f93) (by decide +kernel) fun h =>
  let h0 := neg h (eq2000 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2.2

theorem seed6394 (r : Model) : Yes (asgn r) (seeds 6394) :=
  moveClause r 6394 (sparseMask 0x4d0f95) (by decide +kernel) fun h =>
  let h0 := neg h (eq2001 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed6395 (r : Model) : Yes (asgn r) (seeds 6395) :=
  moveClause r 6395 (sparseMask 0x7e0f95) (by decide +kernel) fun h =>
  let h0 := neg h (eq2001 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.1

theorem seed6396 (r : Model) : Yes (asgn r) (seeds 6396) :=
  moveClause r 6396 (sparseMask 0x1620f95) (by decide +kernel) fun h =>
  let h0 := neg h (eq2001 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.2

theorem seed6397 (r : Model) : Yes (asgn r) (seeds 6397) :=
  moveClause r 6397 (sparseMask 0x570f97) (by decide +kernel) fun h =>
  let h0 := neg h (eq2002 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

theorem seed6398 (r : Model) : Yes (asgn r) (seeds 6398) :=
  moveClause r 6398 (sparseMask 0x820f97) (by decide +kernel) fun h =>
  let h0 := neg h (eq2002 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.1

theorem seed6399 (r : Model) : Yes (asgn r) (seeds 6399) :=
  moveClause r 6399 (sparseMask 0x1660f97) (by decide +kernel) fun h =>
  let h0 := neg h (eq2002 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.2

theorem seed6400 (r : Model) : Yes (asgn r) (seeds 6400) :=
  moveClause r 6400 (sparseMask 0x610f99) (by decide +kernel) fun h =>
  let h0 := neg h (eq2003 r) rfl
  let h1 := neg h (eq50 r) rfl
  h0.1 h1

theorem seed6401 (r : Model) : Yes (asgn r) (seeds 6401) :=
  moveClause r 6401 (sparseMask 0x860f99) (by decide +kernel) fun h =>
  let h0 := neg h (eq2003 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.1

theorem seed6402 (r : Model) : Yes (asgn r) (seeds 6402) :=
  moveClause r 6402 (sparseMask 0x16a0f99) (by decide +kernel) fun h =>
  let h0 := neg h (eq2003 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.2

theorem seed6405 (r : Model) : Yes (asgn r) (seeds 6405) :=
  moveClause r 6405 (sparseMask 0x4d0f9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2004 r) rfl
  let h1 := neg h (eq40 r) rfl
  h0.1 h1

theorem seed6406 (r : Model) : Yes (asgn r) (seeds 6406) :=
  moveClause r 6406 (sparseMask 0x7e0f9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2004 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.1

theorem seed6407 (r : Model) : Yes (asgn r) (seeds 6407) :=
  moveClause r 6407 (sparseMask 0x1840f9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2004 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed6408 (r : Model) : Yes (asgn r) (seeds 6408) :=
  moveClause r 6408 (sparseMask 0x570f9d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2005 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

theorem seed6409 (r : Model) : Yes (asgn r) (seeds 6409) :=
  moveClause r 6409 (sparseMask 0x820f9d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2005 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.1

theorem seed6410 (r : Model) : Yes (asgn r) (seeds 6410) :=
  moveClause r 6410 (sparseMask 0x1880f9d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2005 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed6411 (r : Model) : Yes (asgn r) (seeds 6411) :=
  moveClause r 6411 (sparseMask 0x860f9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2006 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.1

theorem seed6412 (r : Model) : Yes (asgn r) (seeds 6412) :=
  moveClause r 6412 (sparseMask 0x18c0f9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2006 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed6415 (r : Model) : Yes (asgn r) (seeds 6415) :=
  moveClause r 6415 (sparseMask 0x570fa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2007 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

theorem seed6416 (r : Model) : Yes (asgn r) (seeds 6416) :=
  moveClause r 6416 (sparseMask 0x820fa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2007 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.1

theorem seed6417 (r : Model) : Yes (asgn r) (seeds 6417) :=
  moveClause r 6417 (sparseMask 0x1a40fa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2007 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed6418 (r : Model) : Yes (asgn r) (seeds 6418) :=
  moveClause r 6418 (sparseMask 0x610fa3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2008 r) rfl
  let h1 := neg h (eq50 r) rfl
  h0.1 h1

theorem seed6419 (r : Model) : Yes (asgn r) (seeds 6419) :=
  moveClause r 6419 (sparseMask 0x860fa3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2008 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.1

theorem seed6420 (r : Model) : Yes (asgn r) (seeds 6420) :=
  moveClause r 6420 (sparseMask 0x1a80fa3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2008 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed6423 (r : Model) : Yes (asgn r) (seeds 6423) :=
  moveClause r 6423 (sparseMask 0x610fa5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2009 r) rfl
  let h1 := neg h (eq50 r) rfl
  h0.1 h1

theorem seed6424 (r : Model) : Yes (asgn r) (seeds 6424) :=
  moveClause r 6424 (sparseMask 0x860fa5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2009 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.1

theorem seed6425 (r : Model) : Yes (asgn r) (seeds 6425) :=
  moveClause r 6425 (sparseMask 0x1be0fa5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2009 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed6429 (r : Model) : Yes (asgn r) (seeds 6429) :=
  moveClause r 6429 (sparseMask 0x5006b0207) (by decide +kernel) fun h =>
  let h0 := neg h (eq261 r) rfl
  let h1 := neg h (eq4 r) rfl
  let h2 := neg h (eq55 r) rfl
  r.q.triangle 2 1 0 h0 h1 h2

theorem seed6431 (r : Model) : Yes (asgn r) (seeds 6431) :=
  moveClause r 6431 (sparseMask 0x80fa7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2010 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed6432 (r : Model) : Yes (asgn r) (seeds 6432) :=
  moveClause r 6432 (sparseMask 0x720fa7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2010 r) rfl
  let h1 := pos h (eq58 r) rfl
  h1 h0.2.2

theorem seed6433 (r : Model) : Yes (asgn r) (seeds 6433) :=
  moveClause r 6433 (sparseMask 0xe0fa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2011 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed6434 (r : Model) : Yes (asgn r) (seeds 6434) :=
  moveClause r 6434 (sparseMask 0x760fa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2011 r) rfl
  let h1 := pos h (eq60 r) rfl
  h1 h0.2.2

theorem seed6435 (r : Model) : Yes (asgn r) (seeds 6435) :=
  moveClause r 6435 (sparseMask 0x140fab) (by decide +kernel) fun h =>
  let h0 := neg h (eq2012 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.2.1

theorem seed6436 (r : Model) : Yes (asgn r) (seeds 6436) :=
  moveClause r 6436 (sparseMask 0x7a0fab) (by decide +kernel) fun h =>
  let h0 := neg h (eq2012 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2.2

theorem seed6437 (r : Model) : Yes (asgn r) (seeds 6437) :=
  moveClause r 6437 (sparseMask 0x1b0fad) (by decide +kernel) fun h =>
  let h0 := neg h (eq2013 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed6438 (r : Model) : Yes (asgn r) (seeds 6438) :=
  moveClause r 6438 (sparseMask 0x1a0fad) (by decide +kernel) fun h =>
  let h0 := neg h (eq2013 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed6439 (r : Model) : Yes (asgn r) (seeds 6439) :=
  moveClause r 6439 (sparseMask 0x7e0fad) (by decide +kernel) fun h =>
  let h0 := neg h (eq2013 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.2

theorem seed6440 (r : Model) : Yes (asgn r) (seeds 6440) :=
  moveClause r 6440 (sparseMask 0x210faf) (by decide +kernel) fun h =>
  let h0 := neg h (eq2014 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.1 h1

theorem seed6441 (r : Model) : Yes (asgn r) (seeds 6441) :=
  moveClause r 6441 (sparseMask 0x200faf) (by decide +kernel) fun h =>
  let h0 := neg h (eq2014 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed6442 (r : Model) : Yes (asgn r) (seeds 6442) :=
  moveClause r 6442 (sparseMask 0x820faf) (by decide +kernel) fun h =>
  let h0 := neg h (eq2014 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.2

theorem seed6443 (r : Model) : Yes (asgn r) (seeds 6443) :=
  moveClause r 6443 (sparseMask 0x270fb1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2015 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed6444 (r : Model) : Yes (asgn r) (seeds 6444) :=
  moveClause r 6444 (sparseMask 0x260fb1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2015 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.2.1

theorem seed6445 (r : Model) : Yes (asgn r) (seeds 6445) :=
  moveClause r 6445 (sparseMask 0x860fb1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2015 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.2

theorem seed6447 (r : Model) : Yes (asgn r) (seeds 6447) :=
  moveClause r 6447 (sparseMask 0x20702250337) (by decide +kernel) fun h =>
  let h0 := neg h (eq261 r) rfl
  let h1 := neg h (eq276 r) rfl
  let h2 := neg h (eq413 r) rfl
  r.q.triangle 2 1 3 h0 h1 h2

theorem seed6449 (r : Model) : Yes (asgn r) (seeds 6449) :=
  moveClause r 6449 (sparseMask 0x90fb3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2016 r) rfl
  let h1 := neg h (eq6 r) rfl
  h0.1 h1

theorem seed6450 (r : Model) : Yes (asgn r) (seeds 6450) :=
  moveClause r 6450 (sparseMask 0x720fb3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2016 r) rfl
  let h1 := pos h (eq58 r) rfl
  h1 h0.2.1

theorem seed6451 (r : Model) : Yes (asgn r) (seeds 6451) :=
  moveClause r 6451 (sparseMask 0xc60fb3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2016 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.2

theorem seed6452 (r : Model) : Yes (asgn r) (seeds 6452) :=
  moveClause r 6452 (sparseMask 0xf0fb5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2017 r) rfl
  let h1 := neg h (eq9 r) rfl
  h0.1 h1

theorem seed6453 (r : Model) : Yes (asgn r) (seeds 6453) :=
  moveClause r 6453 (sparseMask 0x760fb5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2017 r) rfl
  let h1 := pos h (eq60 r) rfl
  h1 h0.2.1

theorem seed6454 (r : Model) : Yes (asgn r) (seeds 6454) :=
  moveClause r 6454 (sparseMask 0xca0fb5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2017 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.2

theorem seed6455 (r : Model) : Yes (asgn r) (seeds 6455) :=
  moveClause r 6455 (sparseMask 0x150fb7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2018 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.1 h1

theorem seed6456 (r : Model) : Yes (asgn r) (seeds 6456) :=
  moveClause r 6456 (sparseMask 0x7a0fb7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2018 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2.1

theorem seed6457 (r : Model) : Yes (asgn r) (seeds 6457) :=
  moveClause r 6457 (sparseMask 0xce0fb7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2018 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2.2

theorem seed6458 (r : Model) : Yes (asgn r) (seeds 6458) :=
  moveClause r 6458 (sparseMask 0x1b0fb9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2019 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.1 h1

theorem seed6459 (r : Model) : Yes (asgn r) (seeds 6459) :=
  moveClause r 6459 (sparseMask 0x7e0fb9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2019 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2.1

theorem seed6460 (r : Model) : Yes (asgn r) (seeds 6460) :=
  moveClause r 6460 (sparseMask 0xd20fb9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2019 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.2

theorem seed6461 (r : Model) : Yes (asgn r) (seeds 6461) :=
  moveClause r 6461 (sparseMask 0x210fbb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2020 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.1 h1

theorem seed6462 (r : Model) : Yes (asgn r) (seeds 6462) :=
  moveClause r 6462 (sparseMask 0x820fbb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2020 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2.1

theorem seed6463 (r : Model) : Yes (asgn r) (seeds 6463) :=
  moveClause r 6463 (sparseMask 0xd60fbb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2020 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.2

theorem seed6464 (r : Model) : Yes (asgn r) (seeds 6464) :=
  moveClause r 6464 (sparseMask 0x22008100d50fbc) (by decide +kernel) fun h =>
  let h0 := pos h (eq2020 r) rfl
  let h1 := pos h (eq18 r) rfl
  let h2 := neg h (eq66 r) rfl
  let h3 := neg h (eq108 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed6465 (r : Model) : Yes (asgn r) (seeds 6465) :=
  moveClause r 6465 (sparseMask 0x270fbd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2021 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed6466 (r : Model) : Yes (asgn r) (seeds 6466) :=
  moveClause r 6466 (sparseMask 0x860fbd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2021 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2.1

theorem seed6467 (r : Model) : Yes (asgn r) (seeds 6467) :=
  moveClause r 6467 (sparseMask 0xda0fbd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2021 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.2

theorem seed6469 (r : Model) : Yes (asgn r) (seeds 6469) :=
  moveClause r 6469 (sparseMask 0x20702470359) (by decide +kernel) fun h =>
  let h0 := neg h (eq261 r) rfl
  let h1 := neg h (eq293 r) rfl
  let h2 := neg h (eq430 r) rfl
  r.q.triangle 2 1 4 h0 h1 h2

theorem seed6471 (r : Model) : Yes (asgn r) (seeds 6471) :=
  moveClause r 6471 (sparseMask 0x90fbf) (by decide +kernel) fun h =>
  let h0 := neg h (eq2022 r) rfl
  let h1 := neg h (eq6 r) rfl
  h0.1 h1

theorem seed6472 (r : Model) : Yes (asgn r) (seeds 6472) :=
  moveClause r 6472 (sparseMask 0x720fbf) (by decide +kernel) fun h =>
  let h0 := neg h (eq2022 r) rfl
  let h1 := pos h (eq58 r) rfl
  h1 h0.2.1

theorem seed6473 (r : Model) : Yes (asgn r) (seeds 6473) :=
  moveClause r 6473 (sparseMask 0xa007100ff0fc0) (by decide +kernel) fun h =>
  let h0 := pos h (eq2022 r) rfl
  let h1 := pos h (eq6 r) rfl
  let h2 := neg h (eq58 r) rfl
  let h3 := neg h (eq129 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed6474 (r : Model) : Yes (asgn r) (seeds 6474) :=
  moveClause r 6474 (sparseMask 0xf0fc1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2023 r) rfl
  let h1 := neg h (eq9 r) rfl
  h0.1 h1

theorem seed6475 (r : Model) : Yes (asgn r) (seeds 6475) :=
  moveClause r 6475 (sparseMask 0x760fc1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2023 r) rfl
  let h1 := pos h (eq60 r) rfl
  h1 h0.2.1

theorem seed6476 (r : Model) : Yes (asgn r) (seeds 6476) :=
  moveClause r 6476 (sparseMask 0x1040fc1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2023 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.2

theorem seed6477 (r : Model) : Yes (asgn r) (seeds 6477) :=
  moveClause r 6477 (sparseMask 0x150fc3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2024 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.1 h1

theorem seed6478 (r : Model) : Yes (asgn r) (seeds 6478) :=
  moveClause r 6478 (sparseMask 0x7a0fc3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2024 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2.1

theorem seed6479 (r : Model) : Yes (asgn r) (seeds 6479) :=
  moveClause r 6479 (sparseMask 0x1080fc3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2024 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.2

end ElevenFiveSAT
