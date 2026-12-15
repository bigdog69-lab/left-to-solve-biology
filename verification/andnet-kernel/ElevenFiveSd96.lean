import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed17280 (r : Model) : Yes (asgn r) (seeds 17280) :=
  moveClause r 17280 (sparseMask 0x11f23c123c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4822 r) rfl
  let h1 := neg h (eq4820 r) rfl
  let h2 := neg h (eq145 r) rfl
  (r.wit 2 (by decide)).1 7 5 h0 h1 (swap r 5 7 h2)

theorem seed17281 (r : Model) : Yes (asgn r) (seeds 17281) :=
  moveClause r 17281 (sparseMask 0x14b23c323c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4822 r) rfl
  let h1 := neg h (eq4821 r) rfl
  let h2 := neg h (eq167 r) rfl
  (r.wit 2 (by decide)).1 7 6 h0 h1 (swap r 6 7 h2)

theorem seed17282 (r : Model) : Yes (asgn r) (seeds 17282) :=
  moveClause r 17282 (sparseMask 0x30523c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4823 r) rfl
  let h1 := neg h (eq388 r) rfl
  (r.wit 2 (by decide)).2.2.2.1 8 h0 ⟨(swap r 2 8 h1.2),h1.1⟩

theorem seed17283 (r : Model) : Yes (asgn r) (seeds 17283) :=
  moveClause r 17283 (sparseMask 0x9723c8) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := pos h (eq4823 r) rfl
  h1 ((r.wit 2 (by decide)).2.2.1 8 h0)

theorem seed17284 (r : Model) : Yes (asgn r) (seeds 17284) :=
  moveClause r 17284 (sparseMask 0xc4e2459) (by decide +kernel) fun h =>
  let h0 := neg h (eq4896 r) rfl
  let h1 := pos h (eq1576 r) rfl
  h1 h0.1

theorem seed17285 (r : Model) : Yes (asgn r) (seeds 17285) :=
  moveClause r 17285 (sparseMask 0x23b82459) (by decide +kernel) fun h =>
  let h0 := neg h (eq4896 r) rfl
  let h1 := pos h (eq4815 r) rfl
  h1 h0.2

theorem seed17286 (r : Model) : Yes (asgn r) (seeds 17286) :=
  moveClause r 17286 (sparseMask 0xc4d23b7245a) (by decide +kernel) fun h =>
  let h0 := pos h (eq4896 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq4815 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17287 (r : Model) : Yes (asgn r) (seeds 17287) :=
  moveClause r 17287 (sparseMask 0xa42245b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4897 r) rfl
  let h1 := pos h (eq1314 r) rfl
  h1 h0.1

theorem seed17288 (r : Model) : Yes (asgn r) (seeds 17288) :=
  moveClause r 17288 (sparseMask 0x23ba245b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4897 r) rfl
  let h1 := pos h (eq4816 r) rfl
  h1 h0.2

theorem seed17289 (r : Model) : Yes (asgn r) (seeds 17289) :=
  moveClause r 17289 (sparseMask 0xa4123b9245c) (by decide +kernel) fun h =>
  let h0 := pos h (eq4897 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq4816 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17290 (r : Model) : Yes (asgn r) (seeds 17290) :=
  moveClause r 17290 (sparseMask 0x23bc245d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4898 r) rfl
  let h1 := pos h (eq4817 r) rfl
  h1 h0.2

theorem seed17291 (r : Model) : Yes (asgn r) (seeds 17291) :=
  moveClause r 17291 (sparseMask 0xb0c245f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4899 r) rfl
  let h1 := pos h (eq1415 r) rfl
  h1 h0.1

theorem seed17292 (r : Model) : Yes (asgn r) (seeds 17292) :=
  moveClause r 17292 (sparseMask 0x23be245f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4899 r) rfl
  let h1 := pos h (eq4818 r) rfl
  h1 h0.2

theorem seed17293 (r : Model) : Yes (asgn r) (seeds 17293) :=
  moveClause r 17293 (sparseMask 0xb0b23bd2460) (by decide +kernel) fun h =>
  let h0 := pos h (eq4899 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq4818 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17294 (r : Model) : Yes (asgn r) (seeds 17294) :=
  moveClause r 17294 (sparseMask 0xb6c2461) (by decide +kernel) fun h =>
  let h0 := neg h (eq4900 r) rfl
  let h1 := pos h (eq1463 r) rfl
  h1 h0.1

theorem seed17295 (r : Model) : Yes (asgn r) (seeds 17295) :=
  moveClause r 17295 (sparseMask 0x23c02461) (by decide +kernel) fun h =>
  let h0 := neg h (eq4900 r) rfl
  let h1 := pos h (eq4819 r) rfl
  h1 h0.2

theorem seed17296 (r : Model) : Yes (asgn r) (seeds 17296) :=
  moveClause r 17296 (sparseMask 0xb6b23bf2462) (by decide +kernel) fun h =>
  let h0 := pos h (eq4900 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq4819 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17297 (r : Model) : Yes (asgn r) (seeds 17297) :=
  moveClause r 17297 (sparseMask 0x8662463) (by decide +kernel) fun h =>
  let h0 := neg h (eq4901 r) rfl
  let h1 := pos h (eq1076 r) rfl
  h1 h0.1

theorem seed17298 (r : Model) : Yes (asgn r) (seeds 17298) :=
  moveClause r 17298 (sparseMask 0x23c22463) (by decide +kernel) fun h =>
  let h0 := neg h (eq4901 r) rfl
  let h1 := pos h (eq4820 r) rfl
  h1 h0.2

theorem seed17299 (r : Model) : Yes (asgn r) (seeds 17299) :=
  moveClause r 17299 (sparseMask 0x86523c12464) (by decide +kernel) fun h =>
  let h0 := pos h (eq4901 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq4820 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17300 (r : Model) : Yes (asgn r) (seeds 17300) :=
  moveClause r 17300 (sparseMask 0x86a2465) (by decide +kernel) fun h =>
  let h0 := neg h (eq4902 r) rfl
  let h1 := pos h (eq1078 r) rfl
  h1 h0.1

theorem seed17301 (r : Model) : Yes (asgn r) (seeds 17301) :=
  moveClause r 17301 (sparseMask 0x23c42465) (by decide +kernel) fun h =>
  let h0 := neg h (eq4902 r) rfl
  let h1 := pos h (eq4821 r) rfl
  h1 h0.2

theorem seed17302 (r : Model) : Yes (asgn r) (seeds 17302) :=
  moveClause r 17302 (sparseMask 0x86923c32466) (by decide +kernel) fun h =>
  let h0 := pos h (eq4902 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq4821 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17303 (r : Model) : Yes (asgn r) (seeds 17303) :=
  moveClause r 17303 (sparseMask 0x86e2467) (by decide +kernel) fun h =>
  let h0 := neg h (eq4903 r) rfl
  let h1 := pos h (eq1080 r) rfl
  h1 h0.1

theorem seed17304 (r : Model) : Yes (asgn r) (seeds 17304) :=
  moveClause r 17304 (sparseMask 0x23c62467) (by decide +kernel) fun h =>
  let h0 := neg h (eq4903 r) rfl
  let h1 := pos h (eq4822 r) rfl
  h1 h0.2

theorem seed17305 (r : Model) : Yes (asgn r) (seeds 17305) :=
  moveClause r 17305 (sparseMask 0x86d23c52468) (by decide +kernel) fun h =>
  let h0 := pos h (eq4903 r) rfl
  let h1 := neg h (eq1080 r) rfl
  let h2 := neg h (eq4822 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17306 (r : Model) : Yes (asgn r) (seeds 17306) :=
  moveClause r 17306 (sparseMask 0x8742469) (by decide +kernel) fun h =>
  let h0 := neg h (eq4904 r) rfl
  let h1 := pos h (eq1083 r) rfl
  h1 h0.1

theorem seed17307 (r : Model) : Yes (asgn r) (seeds 17307) :=
  moveClause r 17307 (sparseMask 0x23ca2469) (by decide +kernel) fun h =>
  let h0 := neg h (eq4904 r) rfl
  let h1 := pos h (eq4824 r) rfl
  h1 h0.2

theorem seed17308 (r : Model) : Yes (asgn r) (seeds 17308) :=
  moveClause r 17308 (sparseMask 0x87323c9246a) (by decide +kernel) fun h =>
  let h0 := pos h (eq4904 r) rfl
  let h1 := neg h (eq1083 r) rfl
  let h2 := neg h (eq4824 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17309 (r : Model) : Yes (asgn r) (seeds 17309) :=
  moveClause r 17309 (sparseMask 0x87a246b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4905 r) rfl
  let h1 := pos h (eq1086 r) rfl
  h1 h0.1

theorem seed17310 (r : Model) : Yes (asgn r) (seeds 17310) :=
  moveClause r 17310 (sparseMask 0x23cc246b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4905 r) rfl
  let h1 := pos h (eq4825 r) rfl
  h1 h0.2

theorem seed17311 (r : Model) : Yes (asgn r) (seeds 17311) :=
  moveClause r 17311 (sparseMask 0x87923cb246c) (by decide +kernel) fun h =>
  let h0 := pos h (eq4905 r) rfl
  let h1 := neg h (eq1086 r) rfl
  let h2 := neg h (eq4825 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17312 (r : Model) : Yes (asgn r) (seeds 17312) :=
  moveClause r 17312 (sparseMask 0x23c8245a245c245e24602462246424662468246a246c) (by decide +kernel) fun h =>
  let h0 := pos h (eq4823 r) rfl
  let h1 := pos h (eq4896 r) rfl
  let h2 := pos h (eq4897 r) rfl
  let h3 := pos h (eq4898 r) rfl
  let h4 := pos h (eq4899 r) rfl
  let h5 := pos h (eq4900 r) rfl
  let h6 := pos h (eq4901 r) rfl
  let h7 := pos h (eq4902 r) rfl
  let h8 := pos h (eq4903 r) rfl
  let h9 := pos h (eq4904 r) rfl
  let h10 := pos h (eq4905 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 2 (by decide)).2.2.2.2 8 (by decide) h0
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1 ⟨⟨b.2,b.1⟩,t⟩
    · exact h2 ⟨⟨b.2,b.1⟩,t⟩
    · exact h3 ⟨⟨b.2,b.1⟩,t⟩
    · exact h4 ⟨⟨b.2,b.1⟩,t⟩
    · exact h5 ⟨⟨b.2,b.1⟩,t⟩
    · exact h6 ⟨⟨b.2,b.1⟩,t⟩
    · exact h7 ⟨⟨b.2,b.1⟩,t⟩
    · exact h8 ⟨⟨b.2,b.1⟩,t⟩
    · exact r.q.gir 8 b.1
    · exact h9 ⟨⟨b.2,(swap r 9 8 b.1)⟩,t⟩
    · exact h10 ⟨⟨b.2,(swap r 10 8 b.1)⟩,t⟩

theorem seed17313 (r : Model) : Yes (asgn r) (seeds 17313) :=
  moveClause r 17313 (sparseMask 0x4d23b723c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4823 r) rfl
  let h1 := neg h (eq4815 r) rfl
  let h2 := neg h (eq40 r) rfl
  (r.wit 2 (by decide)).1 8 0 h0 h1 (swap r 0 8 h2)

theorem seed17314 (r : Model) : Yes (asgn r) (seeds 17314) :=
  moveClause r 17314 (sparseMask 0x1b23b923c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4823 r) rfl
  let h1 := neg h (eq4816 r) rfl
  let h2 := neg h (eq15 r) rfl
  (r.wit 2 (by decide)).1 8 1 h0 h1 (swap r 1 8 h2)

theorem seed17315 (r : Model) : Yes (asgn r) (seeds 17315) :=
  moveClause r 17315 (sparseMask 0xb723bd23c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4823 r) rfl
  let h1 := neg h (eq4818 r) rfl
  let h2 := neg h (eq93 r) rfl
  (r.wit 2 (by decide)).1 8 3 h0 h1 (swap r 3 8 h2)

theorem seed17316 (r : Model) : Yes (asgn r) (seeds 17316) :=
  moveClause r 17316 (sparseMask 0xf123bf23c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4823 r) rfl
  let h1 := neg h (eq4819 r) rfl
  let h2 := neg h (eq122 r) rfl
  (r.wit 2 (by decide)).1 8 4 h0 h1 (swap r 4 8 h2)

theorem seed17317 (r : Model) : Yes (asgn r) (seeds 17317) :=
  moveClause r 17317 (sparseMask 0x12323c123c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4823 r) rfl
  let h1 := neg h (eq4820 r) rfl
  let h2 := neg h (eq147 r) rfl
  (r.wit 2 (by decide)).1 8 5 h0 h1 (swap r 5 8 h2)

theorem seed17318 (r : Model) : Yes (asgn r) (seeds 17318) :=
  moveClause r 17318 (sparseMask 0x14f23c323c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4823 r) rfl
  let h1 := neg h (eq4821 r) rfl
  let h2 := neg h (eq169 r) rfl
  (r.wit 2 (by decide)).1 8 6 h0 h1 (swap r 6 8 h2)

theorem seed17319 (r : Model) : Yes (asgn r) (seeds 17319) :=
  moveClause r 17319 (sparseMask 0x17523c523c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4823 r) rfl
  let h1 := neg h (eq4822 r) rfl
  let h2 := neg h (eq188 r) rfl
  (r.wit 2 (by decide)).1 8 7 h0 h1 (swap r 7 8 h2)

theorem seed17320 (r : Model) : Yes (asgn r) (seeds 17320) :=
  moveClause r 17320 (sparseMask 0x30b23c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4824 r) rfl
  let h1 := neg h (eq391 r) rfl
  (r.wit 2 (by decide)).2.2.2.1 9 h0 ⟨(swap r 2 9 h1.2),h1.1⟩

theorem seed17321 (r : Model) : Yes (asgn r) (seeds 17321) :=
  moveClause r 17321 (sparseMask 0x9b23ca) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := pos h (eq4824 r) rfl
  h1 ((r.wit 2 (by decide)).2.2.1 9 h0)

theorem seed17322 (r : Model) : Yes (asgn r) (seeds 17322) :=
  moveClause r 17322 (sparseMask 0xc8e246d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4906 r) rfl
  let h1 := pos h (eq1608 r) rfl
  h1 h0.1

theorem seed17323 (r : Model) : Yes (asgn r) (seeds 17323) :=
  moveClause r 17323 (sparseMask 0x23b8246d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4906 r) rfl
  let h1 := pos h (eq4815 r) rfl
  h1 h0.2

theorem seed17324 (r : Model) : Yes (asgn r) (seeds 17324) :=
  moveClause r 17324 (sparseMask 0xc8d23b7246e) (by decide +kernel) fun h =>
  let h0 := pos h (eq4906 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq4815 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17325 (r : Model) : Yes (asgn r) (seeds 17325) :=
  moveClause r 17325 (sparseMask 0xa4a246f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4907 r) rfl
  let h1 := pos h (eq1318 r) rfl
  h1 h0.1

theorem seed17326 (r : Model) : Yes (asgn r) (seeds 17326) :=
  moveClause r 17326 (sparseMask 0x23ba246f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4907 r) rfl
  let h1 := pos h (eq4816 r) rfl
  h1 h0.2

theorem seed17327 (r : Model) : Yes (asgn r) (seeds 17327) :=
  moveClause r 17327 (sparseMask 0xa4923b92470) (by decide +kernel) fun h =>
  let h0 := pos h (eq4907 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq4816 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17328 (r : Model) : Yes (asgn r) (seeds 17328) :=
  moveClause r 17328 (sparseMask 0x23bc2471) (by decide +kernel) fun h =>
  let h0 := neg h (eq4908 r) rfl
  let h1 := pos h (eq4817 r) rfl
  h1 h0.2

theorem seed17329 (r : Model) : Yes (asgn r) (seeds 17329) :=
  moveClause r 17329 (sparseMask 0xb122473) (by decide +kernel) fun h =>
  let h0 := neg h (eq4909 r) rfl
  let h1 := pos h (eq1418 r) rfl
  h1 h0.1

theorem seed17330 (r : Model) : Yes (asgn r) (seeds 17330) :=
  moveClause r 17330 (sparseMask 0x23be2473) (by decide +kernel) fun h =>
  let h0 := neg h (eq4909 r) rfl
  let h1 := pos h (eq4818 r) rfl
  h1 h0.2

theorem seed17331 (r : Model) : Yes (asgn r) (seeds 17331) :=
  moveClause r 17331 (sparseMask 0xb1123bd2474) (by decide +kernel) fun h =>
  let h0 := pos h (eq4909 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq4818 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17332 (r : Model) : Yes (asgn r) (seeds 17332) :=
  moveClause r 17332 (sparseMask 0xb722475) (by decide +kernel) fun h =>
  let h0 := neg h (eq4910 r) rfl
  let h1 := pos h (eq1466 r) rfl
  h1 h0.1

theorem seed17333 (r : Model) : Yes (asgn r) (seeds 17333) :=
  moveClause r 17333 (sparseMask 0x23c02475) (by decide +kernel) fun h =>
  let h0 := neg h (eq4910 r) rfl
  let h1 := pos h (eq4819 r) rfl
  h1 h0.2

theorem seed17334 (r : Model) : Yes (asgn r) (seeds 17334) :=
  moveClause r 17334 (sparseMask 0xb7123bf2476) (by decide +kernel) fun h =>
  let h0 := pos h (eq4910 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq4819 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17335 (r : Model) : Yes (asgn r) (seeds 17335) :=
  moveClause r 17335 (sparseMask 0x8fe2477) (by decide +kernel) fun h =>
  let h0 := neg h (eq4911 r) rfl
  let h1 := pos h (eq1152 r) rfl
  h1 h0.1

theorem seed17336 (r : Model) : Yes (asgn r) (seeds 17336) :=
  moveClause r 17336 (sparseMask 0x23c22477) (by decide +kernel) fun h =>
  let h0 := neg h (eq4911 r) rfl
  let h1 := pos h (eq4820 r) rfl
  h1 h0.2

theorem seed17337 (r : Model) : Yes (asgn r) (seeds 17337) :=
  moveClause r 17337 (sparseMask 0x8fd23c12478) (by decide +kernel) fun h =>
  let h0 := pos h (eq4911 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq4820 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17338 (r : Model) : Yes (asgn r) (seeds 17338) :=
  moveClause r 17338 (sparseMask 0x9022479) (by decide +kernel) fun h =>
  let h0 := neg h (eq4912 r) rfl
  let h1 := pos h (eq1154 r) rfl
  h1 h0.1

theorem seed17339 (r : Model) : Yes (asgn r) (seeds 17339) :=
  moveClause r 17339 (sparseMask 0x23c42479) (by decide +kernel) fun h =>
  let h0 := neg h (eq4912 r) rfl
  let h1 := pos h (eq4821 r) rfl
  h1 h0.2

theorem seed17340 (r : Model) : Yes (asgn r) (seeds 17340) :=
  moveClause r 17340 (sparseMask 0x90123c3247a) (by decide +kernel) fun h =>
  let h0 := pos h (eq4912 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq4821 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17341 (r : Model) : Yes (asgn r) (seeds 17341) :=
  moveClause r 17341 (sparseMask 0x906247b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4913 r) rfl
  let h1 := pos h (eq1156 r) rfl
  h1 h0.1

theorem seed17342 (r : Model) : Yes (asgn r) (seeds 17342) :=
  moveClause r 17342 (sparseMask 0x23c6247b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4913 r) rfl
  let h1 := pos h (eq4822 r) rfl
  h1 h0.2

theorem seed17343 (r : Model) : Yes (asgn r) (seeds 17343) :=
  moveClause r 17343 (sparseMask 0x90523c5247c) (by decide +kernel) fun h =>
  let h0 := pos h (eq4913 r) rfl
  let h1 := neg h (eq1156 r) rfl
  let h2 := neg h (eq4822 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17344 (r : Model) : Yes (asgn r) (seeds 17344) :=
  moveClause r 17344 (sparseMask 0x90a247d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4914 r) rfl
  let h1 := pos h (eq1158 r) rfl
  h1 h0.1

theorem seed17345 (r : Model) : Yes (asgn r) (seeds 17345) :=
  moveClause r 17345 (sparseMask 0x23c8247d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4914 r) rfl
  let h1 := pos h (eq4823 r) rfl
  h1 h0.2

theorem seed17346 (r : Model) : Yes (asgn r) (seeds 17346) :=
  moveClause r 17346 (sparseMask 0x90923c7247e) (by decide +kernel) fun h =>
  let h0 := pos h (eq4914 r) rfl
  let h1 := neg h (eq1158 r) rfl
  let h2 := neg h (eq4823 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17347 (r : Model) : Yes (asgn r) (seeds 17347) :=
  moveClause r 17347 (sparseMask 0x910247f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4915 r) rfl
  let h1 := pos h (eq1161 r) rfl
  h1 h0.1

theorem seed17348 (r : Model) : Yes (asgn r) (seeds 17348) :=
  moveClause r 17348 (sparseMask 0x23cc247f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4915 r) rfl
  let h1 := pos h (eq4825 r) rfl
  h1 h0.2

theorem seed17349 (r : Model) : Yes (asgn r) (seeds 17349) :=
  moveClause r 17349 (sparseMask 0x90f23cb2480) (by decide +kernel) fun h =>
  let h0 := pos h (eq4915 r) rfl
  let h1 := neg h (eq1161 r) rfl
  let h2 := neg h (eq4825 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17350 (r : Model) : Yes (asgn r) (seeds 17350) :=
  moveClause r 17350 (sparseMask 0x23ca246e24702472247424762478247a247c247e2480) (by decide +kernel) fun h =>
  let h0 := pos h (eq4824 r) rfl
  let h1 := pos h (eq4906 r) rfl
  let h2 := pos h (eq4907 r) rfl
  let h3 := pos h (eq4908 r) rfl
  let h4 := pos h (eq4909 r) rfl
  let h5 := pos h (eq4910 r) rfl
  let h6 := pos h (eq4911 r) rfl
  let h7 := pos h (eq4912 r) rfl
  let h8 := pos h (eq4913 r) rfl
  let h9 := pos h (eq4914 r) rfl
  let h10 := pos h (eq4915 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 2 (by decide)).2.2.2.2 9 (by decide) h0
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1 ⟨⟨b.2,b.1⟩,t⟩
    · exact h2 ⟨⟨b.2,b.1⟩,t⟩
    · exact h3 ⟨⟨b.2,b.1⟩,t⟩
    · exact h4 ⟨⟨b.2,b.1⟩,t⟩
    · exact h5 ⟨⟨b.2,b.1⟩,t⟩
    · exact h6 ⟨⟨b.2,b.1⟩,t⟩
    · exact h7 ⟨⟨b.2,b.1⟩,t⟩
    · exact h8 ⟨⟨b.2,b.1⟩,t⟩
    · exact h9 ⟨⟨b.2,b.1⟩,t⟩
    · exact r.q.gir 9 b.1
    · exact h10 ⟨⟨b.2,(swap r 10 9 b.1)⟩,t⟩

theorem seed17351 (r : Model) : Yes (asgn r) (seeds 17351) :=
  moveClause r 17351 (sparseMask 0x5723b723c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4824 r) rfl
  let h1 := neg h (eq4815 r) rfl
  let h2 := neg h (eq45 r) rfl
  (r.wit 2 (by decide)).1 9 0 h0 h1 (swap r 0 9 h2)

theorem seed17352 (r : Model) : Yes (asgn r) (seeds 17352) :=
  moveClause r 17352 (sparseMask 0x2123b923c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4824 r) rfl
  let h1 := neg h (eq4816 r) rfl
  let h2 := neg h (eq18 r) rfl
  (r.wit 2 (by decide)).1 9 1 h0 h1 (swap r 1 9 h2)

theorem seed17353 (r : Model) : Yes (asgn r) (seeds 17353) :=
  moveClause r 17353 (sparseMask 0xbb23bd23c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4824 r) rfl
  let h1 := neg h (eq4818 r) rfl
  let h2 := neg h (eq95 r) rfl
  (r.wit 2 (by decide)).1 9 3 h0 h1 (swap r 3 9 h2)

theorem seed17354 (r : Model) : Yes (asgn r) (seeds 17354) :=
  moveClause r 17354 (sparseMask 0xf523bf23c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4824 r) rfl
  let h1 := neg h (eq4819 r) rfl
  let h2 := neg h (eq124 r) rfl
  (r.wit 2 (by decide)).1 9 4 h0 h1 (swap r 4 9 h2)

theorem seed17355 (r : Model) : Yes (asgn r) (seeds 17355) :=
  moveClause r 17355 (sparseMask 0x12723c123c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4824 r) rfl
  let h1 := neg h (eq4820 r) rfl
  let h2 := neg h (eq149 r) rfl
  (r.wit 2 (by decide)).1 9 5 h0 h1 (swap r 5 9 h2)

theorem seed17356 (r : Model) : Yes (asgn r) (seeds 17356) :=
  moveClause r 17356 (sparseMask 0x15323c323c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4824 r) rfl
  let h1 := neg h (eq4821 r) rfl
  let h2 := neg h (eq171 r) rfl
  (r.wit 2 (by decide)).1 9 6 h0 h1 (swap r 6 9 h2)

theorem seed17357 (r : Model) : Yes (asgn r) (seeds 17357) :=
  moveClause r 17357 (sparseMask 0x17923c523c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4824 r) rfl
  let h1 := neg h (eq4822 r) rfl
  let h2 := neg h (eq190 r) rfl
  (r.wit 2 (by decide)).1 9 7 h0 h1 (swap r 7 9 h2)

theorem seed17358 (r : Model) : Yes (asgn r) (seeds 17358) :=
  moveClause r 17358 (sparseMask 0x19923c723c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4824 r) rfl
  let h1 := neg h (eq4823 r) rfl
  let h2 := neg h (eq206 r) rfl
  (r.wit 2 (by decide)).1 9 8 h0 h1 (swap r 8 9 h2)

theorem seed17359 (r : Model) : Yes (asgn r) (seeds 17359) :=
  moveClause r 17359 (sparseMask 0x31123cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4825 r) rfl
  let h1 := neg h (eq394 r) rfl
  (r.wit 2 (by decide)).2.2.2.1 10 h0 ⟨(swap r 2 10 h1.2),h1.1⟩

theorem seed17360 (r : Model) : Yes (asgn r) (seeds 17360) :=
  moveClause r 17360 (sparseMask 0x9f23cc) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := pos h (eq4825 r) rfl
  h1 ((r.wit 2 (by decide)).2.2.1 10 h0)

theorem seed17361 (r : Model) : Yes (asgn r) (seeds 17361) :=
  moveClause r 17361 (sparseMask 0xccc2481) (by decide +kernel) fun h =>
  let h0 := neg h (eq4916 r) rfl
  let h1 := pos h (eq1639 r) rfl
  h1 h0.1

theorem seed17362 (r : Model) : Yes (asgn r) (seeds 17362) :=
  moveClause r 17362 (sparseMask 0x23b82481) (by decide +kernel) fun h =>
  let h0 := neg h (eq4916 r) rfl
  let h1 := pos h (eq4815 r) rfl
  h1 h0.2

theorem seed17363 (r : Model) : Yes (asgn r) (seeds 17363) :=
  moveClause r 17363 (sparseMask 0xccb23b72482) (by decide +kernel) fun h =>
  let h0 := pos h (eq4916 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq4815 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17364 (r : Model) : Yes (asgn r) (seeds 17364) :=
  moveClause r 17364 (sparseMask 0xa4e2483) (by decide +kernel) fun h =>
  let h0 := neg h (eq4917 r) rfl
  let h1 := pos h (eq1320 r) rfl
  h1 h0.1

theorem seed17365 (r : Model) : Yes (asgn r) (seeds 17365) :=
  moveClause r 17365 (sparseMask 0x23ba2483) (by decide +kernel) fun h =>
  let h0 := neg h (eq4917 r) rfl
  let h1 := pos h (eq4816 r) rfl
  h1 h0.2

theorem seed17366 (r : Model) : Yes (asgn r) (seeds 17366) :=
  moveClause r 17366 (sparseMask 0xa4d23b92484) (by decide +kernel) fun h =>
  let h0 := pos h (eq4917 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq4816 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17367 (r : Model) : Yes (asgn r) (seeds 17367) :=
  moveClause r 17367 (sparseMask 0x23bc2485) (by decide +kernel) fun h =>
  let h0 := neg h (eq4918 r) rfl
  let h1 := pos h (eq4817 r) rfl
  h1 h0.2

theorem seed17368 (r : Model) : Yes (asgn r) (seeds 17368) :=
  moveClause r 17368 (sparseMask 0xb162487) (by decide +kernel) fun h =>
  let h0 := neg h (eq4919 r) rfl
  let h1 := pos h (eq1420 r) rfl
  h1 h0.1

theorem seed17369 (r : Model) : Yes (asgn r) (seeds 17369) :=
  moveClause r 17369 (sparseMask 0x23be2487) (by decide +kernel) fun h =>
  let h0 := neg h (eq4919 r) rfl
  let h1 := pos h (eq4818 r) rfl
  h1 h0.2

theorem seed17370 (r : Model) : Yes (asgn r) (seeds 17370) :=
  moveClause r 17370 (sparseMask 0xb1523bd2488) (by decide +kernel) fun h =>
  let h0 := pos h (eq4919 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq4818 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17371 (r : Model) : Yes (asgn r) (seeds 17371) :=
  moveClause r 17371 (sparseMask 0xb762489) (by decide +kernel) fun h =>
  let h0 := neg h (eq4920 r) rfl
  let h1 := pos h (eq1468 r) rfl
  h1 h0.1

theorem seed17372 (r : Model) : Yes (asgn r) (seeds 17372) :=
  moveClause r 17372 (sparseMask 0x23c02489) (by decide +kernel) fun h =>
  let h0 := neg h (eq4920 r) rfl
  let h1 := pos h (eq4819 r) rfl
  h1 h0.2

theorem seed17373 (r : Model) : Yes (asgn r) (seeds 17373) :=
  moveClause r 17373 (sparseMask 0xb7523bf248a) (by decide +kernel) fun h =>
  let h0 := pos h (eq4920 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq4819 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17374 (r : Model) : Yes (asgn r) (seeds 17374) :=
  moveClause r 17374 (sparseMask 0x972248b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4921 r) rfl
  let h1 := pos h (eq1210 r) rfl
  h1 h0.1

theorem seed17375 (r : Model) : Yes (asgn r) (seeds 17375) :=
  moveClause r 17375 (sparseMask 0x23c2248b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4921 r) rfl
  let h1 := pos h (eq4820 r) rfl
  h1 h0.2

theorem seed17376 (r : Model) : Yes (asgn r) (seeds 17376) :=
  moveClause r 17376 (sparseMask 0x97123c1248c) (by decide +kernel) fun h =>
  let h0 := pos h (eq4921 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq4820 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17377 (r : Model) : Yes (asgn r) (seeds 17377) :=
  moveClause r 17377 (sparseMask 0x976248d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4922 r) rfl
  let h1 := pos h (eq1212 r) rfl
  h1 h0.1

theorem seed17378 (r : Model) : Yes (asgn r) (seeds 17378) :=
  moveClause r 17378 (sparseMask 0x23c4248d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4922 r) rfl
  let h1 := pos h (eq4821 r) rfl
  h1 h0.2

theorem seed17379 (r : Model) : Yes (asgn r) (seeds 17379) :=
  moveClause r 17379 (sparseMask 0x97523c3248e) (by decide +kernel) fun h =>
  let h0 := pos h (eq4922 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq4821 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17380 (r : Model) : Yes (asgn r) (seeds 17380) :=
  moveClause r 17380 (sparseMask 0x97a248f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4923 r) rfl
  let h1 := pos h (eq1214 r) rfl
  h1 h0.1

theorem seed17381 (r : Model) : Yes (asgn r) (seeds 17381) :=
  moveClause r 17381 (sparseMask 0x23c6248f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4923 r) rfl
  let h1 := pos h (eq4822 r) rfl
  h1 h0.2

theorem seed17382 (r : Model) : Yes (asgn r) (seeds 17382) :=
  moveClause r 17382 (sparseMask 0x97923c52490) (by decide +kernel) fun h =>
  let h0 := pos h (eq4923 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq4822 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17383 (r : Model) : Yes (asgn r) (seeds 17383) :=
  moveClause r 17383 (sparseMask 0x97e2491) (by decide +kernel) fun h =>
  let h0 := neg h (eq4924 r) rfl
  let h1 := pos h (eq1216 r) rfl
  h1 h0.1

theorem seed17384 (r : Model) : Yes (asgn r) (seeds 17384) :=
  moveClause r 17384 (sparseMask 0x23c82491) (by decide +kernel) fun h =>
  let h0 := neg h (eq4924 r) rfl
  let h1 := pos h (eq4823 r) rfl
  h1 h0.2

theorem seed17385 (r : Model) : Yes (asgn r) (seeds 17385) :=
  moveClause r 17385 (sparseMask 0x97d23c72492) (by decide +kernel) fun h =>
  let h0 := pos h (eq4924 r) rfl
  let h1 := neg h (eq1216 r) rfl
  let h2 := neg h (eq4823 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17386 (r : Model) : Yes (asgn r) (seeds 17386) :=
  moveClause r 17386 (sparseMask 0x9822493) (by decide +kernel) fun h =>
  let h0 := neg h (eq4925 r) rfl
  let h1 := pos h (eq1218 r) rfl
  h1 h0.1

theorem seed17387 (r : Model) : Yes (asgn r) (seeds 17387) :=
  moveClause r 17387 (sparseMask 0x23ca2493) (by decide +kernel) fun h =>
  let h0 := neg h (eq4925 r) rfl
  let h1 := pos h (eq4824 r) rfl
  h1 h0.2

theorem seed17388 (r : Model) : Yes (asgn r) (seeds 17388) :=
  moveClause r 17388 (sparseMask 0x98123c92494) (by decide +kernel) fun h =>
  let h0 := pos h (eq4925 r) rfl
  let h1 := neg h (eq1218 r) rfl
  let h2 := neg h (eq4824 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17389 (r : Model) : Yes (asgn r) (seeds 17389) :=
  moveClause r 17389 (sparseMask 0x23cc2482248424862488248a248c248e249024922494) (by decide +kernel) fun h =>
  let h0 := pos h (eq4825 r) rfl
  let h1 := pos h (eq4916 r) rfl
  let h2 := pos h (eq4917 r) rfl
  let h3 := pos h (eq4918 r) rfl
  let h4 := pos h (eq4919 r) rfl
  let h5 := pos h (eq4920 r) rfl
  let h6 := pos h (eq4921 r) rfl
  let h7 := pos h (eq4922 r) rfl
  let h8 := pos h (eq4923 r) rfl
  let h9 := pos h (eq4924 r) rfl
  let h10 := pos h (eq4925 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 2 (by decide)).2.2.2.2 10 (by decide) h0
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1 ⟨⟨b.2,b.1⟩,t⟩
    · exact h2 ⟨⟨b.2,b.1⟩,t⟩
    · exact h3 ⟨⟨b.2,b.1⟩,t⟩
    · exact h4 ⟨⟨b.2,b.1⟩,t⟩
    · exact h5 ⟨⟨b.2,b.1⟩,t⟩
    · exact h6 ⟨⟨b.2,b.1⟩,t⟩
    · exact h7 ⟨⟨b.2,b.1⟩,t⟩
    · exact h8 ⟨⟨b.2,b.1⟩,t⟩
    · exact h9 ⟨⟨b.2,b.1⟩,t⟩
    · exact h10 ⟨⟨b.2,b.1⟩,t⟩
    · exact r.q.gir 10 b.1

theorem seed17390 (r : Model) : Yes (asgn r) (seeds 17390) :=
  moveClause r 17390 (sparseMask 0x6123b723cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4825 r) rfl
  let h1 := neg h (eq4815 r) rfl
  let h2 := neg h (eq50 r) rfl
  (r.wit 2 (by decide)).1 10 0 h0 h1 (swap r 0 10 h2)

theorem seed17391 (r : Model) : Yes (asgn r) (seeds 17391) :=
  moveClause r 17391 (sparseMask 0x2723b923cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4825 r) rfl
  let h1 := neg h (eq4816 r) rfl
  let h2 := neg h (eq21 r) rfl
  (r.wit 2 (by decide)).1 10 1 h0 h1 (swap r 1 10 h2)

theorem seed17392 (r : Model) : Yes (asgn r) (seeds 17392) :=
  moveClause r 17392 (sparseMask 0xbf23bd23cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4825 r) rfl
  let h1 := neg h (eq4818 r) rfl
  let h2 := neg h (eq97 r) rfl
  (r.wit 2 (by decide)).1 10 3 h0 h1 (swap r 3 10 h2)

theorem seed17393 (r : Model) : Yes (asgn r) (seeds 17393) :=
  moveClause r 17393 (sparseMask 0xf923bf23cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4825 r) rfl
  let h1 := neg h (eq4819 r) rfl
  let h2 := neg h (eq126 r) rfl
  (r.wit 2 (by decide)).1 10 4 h0 h1 (swap r 4 10 h2)

theorem seed17394 (r : Model) : Yes (asgn r) (seeds 17394) :=
  moveClause r 17394 (sparseMask 0x12b23c123cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4825 r) rfl
  let h1 := neg h (eq4820 r) rfl
  let h2 := neg h (eq151 r) rfl
  (r.wit 2 (by decide)).1 10 5 h0 h1 (swap r 5 10 h2)

theorem seed17395 (r : Model) : Yes (asgn r) (seeds 17395) :=
  moveClause r 17395 (sparseMask 0x15723c323cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4825 r) rfl
  let h1 := neg h (eq4821 r) rfl
  let h2 := neg h (eq173 r) rfl
  (r.wit 2 (by decide)).1 10 6 h0 h1 (swap r 6 10 h2)

theorem seed17396 (r : Model) : Yes (asgn r) (seeds 17396) :=
  moveClause r 17396 (sparseMask 0x17d23c523cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4825 r) rfl
  let h1 := neg h (eq4822 r) rfl
  let h2 := neg h (eq192 r) rfl
  (r.wit 2 (by decide)).1 10 7 h0 h1 (swap r 7 10 h2)

theorem seed17397 (r : Model) : Yes (asgn r) (seeds 17397) :=
  moveClause r 17397 (sparseMask 0x19d23c723cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4825 r) rfl
  let h1 := neg h (eq4823 r) rfl
  let h2 := neg h (eq208 r) rfl
  (r.wit 2 (by decide)).1 10 8 h0 h1 (swap r 8 10 h2)

theorem seed17398 (r : Model) : Yes (asgn r) (seeds 17398) :=
  moveClause r 17398 (sparseMask 0x1b723c923cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4825 r) rfl
  let h1 := neg h (eq4824 r) rfl
  let h2 := neg h (eq221 r) rfl
  (r.wit 2 (by decide)).1 10 9 h0 h1 (swap r 9 10 h2)

theorem seed17399 (r : Model) : Yes (asgn r) (seeds 17399) :=
  moveClause r 17399 (sparseMask 0xa60226033404620480049a04b204c804dc04ec) (by decide +kernel) fun h =>
  let h0 := pos h (eq84 r) rfl
  let h1 := pos h (eq276 r) rfl
  let h2 := pos h (eq411 r) rfl
  let h3 := pos h (eq562 r) rfl
  let h4 := pos h (eq577 r) rfl
  let h5 := pos h (eq590 r) rfl
  let h6 := pos h (eq602 r) rfl
  let h7 := pos h (eq613 r) rfl
  let h8 := pos h (eq623 r) rfl
  let h9 := pos h (eq631 r) rfl
  by
    obtain ⟨x,h⟩ := r.q.incoming 3
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h0 h
    · exact h1 h
    · exact h2 h
    · exact r.q.gir 3 (r.q.sub 3 3 h)
    · exact h3 h
    · exact h4 h
    · exact h5 h
    · exact h6 h
    · exact h7 h
    · exact h8 h
    · exact h9 h

theorem seed17400 (r : Model) : Yes (asgn r) (seeds 17400) :=
  moveClause r 17400 (sparseMask 0xaa022a033804000406040c04120418041e045e) (by decide +kernel) fun h =>
  let h0 := pos h (eq86 r) rfl
  let h1 := pos h (eq278 r) rfl
  let h2 := pos h (eq413 r) rfl
  let h3 := pos h (eq560 r) rfl
  let h4 := pos h (eq513 r) rfl
  let h5 := pos h (eq516 r) rfl
  let h6 := pos h (eq519 r) rfl
  let h7 := pos h (eq522 r) rfl
  let h8 := pos h (eq525 r) rfl
  let h9 := pos h (eq528 r) rfl
  by
    obtain ⟨x,h⟩ := r.q.sinkOut 3 (by decide)
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h0 h
    · exact h1 h
    · exact h2 h
    · exact r.q.gir 3 (r.q.sub 3 3 h)
    · exact h3 h
    · exact h4 h
    · exact h5 h
    · exact h6 h
    · exact h7 h
    · exact h8 h
    · exact h9 h

theorem seed17401 (r : Model) : Yes (asgn r) (seeds 17401) :=
  moveClause r 17401 (sparseMask 0x249b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4929 r) rfl
  (r.wit 3 (by decide)).2.1 h0

theorem seed17402 (r : Model) : Yes (asgn r) (seeds 17402) :=
  moveClause r 17402 (sparseMask 0xac12495) (by decide +kernel) fun h =>
  let h0 := neg h (eq4926 r) rfl
  let h1 := neg h (eq1378 r) rfl
  (r.wit 3 (by decide)).2.2.2.1 0 h0 ⟨h1.2,h1.1⟩

theorem seed17403 (r : Model) : Yes (asgn r) (seeds 17403) :=
  moveClause r 17403 (sparseMask 0xa5024ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq4937 r) rfl
  let h1 := pos h (eq1321 r) rfl
  h1 h0.1

theorem seed17404 (r : Model) : Yes (asgn r) (seeds 17404) :=
  moveClause r 17404 (sparseMask 0x249824ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq4937 r) rfl
  let h1 := pos h (eq4927 r) rfl
  h1 h0.2

theorem seed17405 (r : Model) : Yes (asgn r) (seeds 17405) :=
  moveClause r 17405 (sparseMask 0xa4f249724ac) (by decide +kernel) fun h =>
  let h0 := pos h (eq4937 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq4927 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17406 (r : Model) : Yes (asgn r) (seeds 17406) :=
  moveClause r 17406 (sparseMask 0x9d224ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq4938 r) rfl
  let h1 := pos h (eq1258 r) rfl
  h1 h0.1

theorem seed17407 (r : Model) : Yes (asgn r) (seeds 17407) :=
  moveClause r 17407 (sparseMask 0x249a24ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq4938 r) rfl
  let h1 := pos h (eq4928 r) rfl
  h1 h0.2

theorem seed17408 (r : Model) : Yes (asgn r) (seeds 17408) :=
  moveClause r 17408 (sparseMask 0x9d1249924ae) (by decide +kernel) fun h =>
  let h0 := pos h (eq4938 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq4928 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17409 (r : Model) : Yes (asgn r) (seeds 17409) :=
  moveClause r 17409 (sparseMask 0x249c24af) (by decide +kernel) fun h =>
  let h0 := neg h (eq4939 r) rfl
  let h1 := pos h (eq4929 r) rfl
  h1 h0.2

theorem seed17410 (r : Model) : Yes (asgn r) (seeds 17410) :=
  moveClause r 17410 (sparseMask 0x9fe24b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4940 r) rfl
  let h1 := pos h (eq1280 r) rfl
  h1 h0.1

theorem seed17411 (r : Model) : Yes (asgn r) (seeds 17411) :=
  moveClause r 17411 (sparseMask 0x249e24b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4940 r) rfl
  let h1 := pos h (eq4930 r) rfl
  h1 h0.2

theorem seed17412 (r : Model) : Yes (asgn r) (seeds 17412) :=
  moveClause r 17412 (sparseMask 0x9fd249d24b2) (by decide +kernel) fun h =>
  let h0 := pos h (eq4940 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq4930 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17413 (r : Model) : Yes (asgn r) (seeds 17413) :=
  moveClause r 17413 (sparseMask 0x3424b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4941 r) rfl
  let h1 := pos h (eq27 r) rfl
  h1 h0.1

theorem seed17414 (r : Model) : Yes (asgn r) (seeds 17414) :=
  moveClause r 17414 (sparseMask 0x24a024b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4941 r) rfl
  let h1 := pos h (eq4931 r) rfl
  h1 h0.2

theorem seed17415 (r : Model) : Yes (asgn r) (seeds 17415) :=
  moveClause r 17415 (sparseMask 0x33249f24b4) (by decide +kernel) fun h =>
  let h0 := pos h (eq4941 r) rfl
  let h1 := neg h (eq27 r) rfl
  let h2 := neg h (eq4931 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17416 (r : Model) : Yes (asgn r) (seeds 17416) :=
  moveClause r 17416 (sparseMask 0x3e24b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4942 r) rfl
  let h1 := pos h (eq32 r) rfl
  h1 h0.1

theorem seed17417 (r : Model) : Yes (asgn r) (seeds 17417) :=
  moveClause r 17417 (sparseMask 0x24a224b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4942 r) rfl
  let h1 := pos h (eq4932 r) rfl
  h1 h0.2

theorem seed17418 (r : Model) : Yes (asgn r) (seeds 17418) :=
  moveClause r 17418 (sparseMask 0x3d24a124b6) (by decide +kernel) fun h =>
  let h0 := pos h (eq4942 r) rfl
  let h1 := neg h (eq32 r) rfl
  let h2 := neg h (eq4932 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17419 (r : Model) : Yes (asgn r) (seeds 17419) :=
  moveClause r 17419 (sparseMask 0x4824b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4943 r) rfl
  let h1 := pos h (eq37 r) rfl
  h1 h0.1

theorem seed17420 (r : Model) : Yes (asgn r) (seeds 17420) :=
  moveClause r 17420 (sparseMask 0x24a424b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4943 r) rfl
  let h1 := pos h (eq4933 r) rfl
  h1 h0.2

theorem seed17421 (r : Model) : Yes (asgn r) (seeds 17421) :=
  moveClause r 17421 (sparseMask 0x4724a324b8) (by decide +kernel) fun h =>
  let h0 := pos h (eq4943 r) rfl
  let h1 := neg h (eq37 r) rfl
  let h2 := neg h (eq4933 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17422 (r : Model) : Yes (asgn r) (seeds 17422) :=
  moveClause r 17422 (sparseMask 0x5224b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4944 r) rfl
  let h1 := pos h (eq42 r) rfl
  h1 h0.1

theorem seed17423 (r : Model) : Yes (asgn r) (seeds 17423) :=
  moveClause r 17423 (sparseMask 0x24a624b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4944 r) rfl
  let h1 := pos h (eq4934 r) rfl
  h1 h0.2

theorem seed17424 (r : Model) : Yes (asgn r) (seeds 17424) :=
  moveClause r 17424 (sparseMask 0x5124a524ba) (by decide +kernel) fun h =>
  let h0 := pos h (eq4944 r) rfl
  let h1 := neg h (eq42 r) rfl
  let h2 := neg h (eq4934 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17425 (r : Model) : Yes (asgn r) (seeds 17425) :=
  moveClause r 17425 (sparseMask 0x5c24bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4945 r) rfl
  let h1 := pos h (eq47 r) rfl
  h1 h0.1

theorem seed17426 (r : Model) : Yes (asgn r) (seeds 17426) :=
  moveClause r 17426 (sparseMask 0x24a824bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4945 r) rfl
  let h1 := pos h (eq4935 r) rfl
  h1 h0.2

theorem seed17427 (r : Model) : Yes (asgn r) (seeds 17427) :=
  moveClause r 17427 (sparseMask 0x5b24a724bc) (by decide +kernel) fun h =>
  let h0 := pos h (eq4945 r) rfl
  let h1 := neg h (eq47 r) rfl
  let h2 := neg h (eq4935 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17428 (r : Model) : Yes (asgn r) (seeds 17428) :=
  moveClause r 17428 (sparseMask 0x6624bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4946 r) rfl
  let h1 := pos h (eq52 r) rfl
  h1 h0.1

theorem seed17429 (r : Model) : Yes (asgn r) (seeds 17429) :=
  moveClause r 17429 (sparseMask 0x24aa24bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4946 r) rfl
  let h1 := pos h (eq4936 r) rfl
  h1 h0.2

theorem seed17430 (r : Model) : Yes (asgn r) (seeds 17430) :=
  moveClause r 17430 (sparseMask 0x6524a924be) (by decide +kernel) fun h =>
  let h0 := pos h (eq4946 r) rfl
  let h1 := neg h (eq52 r) rfl
  let h2 := neg h (eq4936 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17431 (r : Model) : Yes (asgn r) (seeds 17431) :=
  moveClause r 17431 (sparseMask 0x249624ac24ae24b024b224b424b624b824ba24bc24be) (by decide +kernel) fun h =>
  let h0 := pos h (eq4926 r) rfl
  let h1 := pos h (eq4937 r) rfl
  let h2 := pos h (eq4938 r) rfl
  let h3 := pos h (eq4939 r) rfl
  let h4 := pos h (eq4940 r) rfl
  let h5 := pos h (eq4941 r) rfl
  let h6 := pos h (eq4942 r) rfl
  let h7 := pos h (eq4943 r) rfl
  let h8 := pos h (eq4944 r) rfl
  let h9 := pos h (eq4945 r) rfl
  let h10 := pos h (eq4946 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 3 (by decide)).2.2.2.2 0 (by decide) h0
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact r.q.gir 0 b.1
    · exact h1 ⟨⟨b.2,(swap r 1 0 b.1)⟩,t⟩
    · exact h2 ⟨⟨b.2,(swap r 2 0 b.1)⟩,t⟩
    · exact h3 ⟨⟨b.2,(swap r 3 0 b.1)⟩,t⟩
    · exact h4 ⟨⟨b.2,(swap r 4 0 b.1)⟩,t⟩
    · exact h5 ⟨⟨b.2,(swap r 5 0 b.1)⟩,t⟩
    · exact h6 ⟨⟨b.2,(swap r 6 0 b.1)⟩,t⟩
    · exact h7 ⟨⟨b.2,(swap r 7 0 b.1)⟩,t⟩
    · exact h8 ⟨⟨b.2,(swap r 8 0 b.1)⟩,t⟩
    · exact h9 ⟨⟨b.2,(swap r 9 0 b.1)⟩,t⟩
    · exact h10 ⟨⟨b.2,(swap r 10 0 b.1)⟩,t⟩

theorem seed17432 (r : Model) : Yes (asgn r) (seeds 17432) :=
  moveClause r 17432 (sparseMask 0x9f92497) (by decide +kernel) fun h =>
  let h0 := neg h (eq4927 r) rfl
  let h1 := neg h (eq1278 r) rfl
  (r.wit 3 (by decide)).2.2.2.1 1 h0 ⟨h1.2,h1.1⟩

theorem seed17433 (r : Model) : Yes (asgn r) (seeds 17433) :=
  moveClause r 17433 (sparseMask 0x9e224bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4947 r) rfl
  let h1 := pos h (eq1266 r) rfl
  h1 h0.1

theorem seed17434 (r : Model) : Yes (asgn r) (seeds 17434) :=
  moveClause r 17434 (sparseMask 0x249624bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4947 r) rfl
  let h1 := pos h (eq4926 r) rfl
  h1 h0.2

theorem seed17435 (r : Model) : Yes (asgn r) (seeds 17435) :=
  moveClause r 17435 (sparseMask 0x9e1249524c0) (by decide +kernel) fun h =>
  let h0 := pos h (eq4947 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq4926 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17436 (r : Model) : Yes (asgn r) (seeds 17436) :=
  moveClause r 17436 (sparseMask 0xa6024c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4948 r) rfl
  let h1 := pos h (eq1329 r) rfl
  h1 h0.1

theorem seed17437 (r : Model) : Yes (asgn r) (seeds 17437) :=
  moveClause r 17437 (sparseMask 0x249a24c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4948 r) rfl
  let h1 := pos h (eq4928 r) rfl
  h1 h0.2

theorem seed17438 (r : Model) : Yes (asgn r) (seeds 17438) :=
  moveClause r 17438 (sparseMask 0xa5f249924c2) (by decide +kernel) fun h =>
  let h0 := pos h (eq4948 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq4928 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17439 (r : Model) : Yes (asgn r) (seeds 17439) :=
  moveClause r 17439 (sparseMask 0x249c24c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4949 r) rfl
  let h1 := pos h (eq4929 r) rfl
  h1 h0.2

theorem seed17440 (r : Model) : Yes (asgn r) (seeds 17440) :=
  moveClause r 17440 (sparseMask 0xb2624c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4950 r) rfl
  let h1 := pos h (eq1428 r) rfl
  h1 h0.1

theorem seed17441 (r : Model) : Yes (asgn r) (seeds 17441) :=
  moveClause r 17441 (sparseMask 0x249e24c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4950 r) rfl
  let h1 := pos h (eq4930 r) rfl
  h1 h0.2

theorem seed17442 (r : Model) : Yes (asgn r) (seeds 17442) :=
  moveClause r 17442 (sparseMask 0xb25249d24c6) (by decide +kernel) fun h =>
  let h0 := pos h (eq4950 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq4930 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17443 (r : Model) : Yes (asgn r) (seeds 17443) :=
  moveClause r 17443 (sparseMask 0x1e024c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4951 r) rfl
  let h1 := pos h (eq241 r) rfl
  h1 h0.1

theorem seed17444 (r : Model) : Yes (asgn r) (seeds 17444) :=
  moveClause r 17444 (sparseMask 0x24a024c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4951 r) rfl
  let h1 := pos h (eq4931 r) rfl
  h1 h0.2

theorem seed17445 (r : Model) : Yes (asgn r) (seeds 17445) :=
  moveClause r 17445 (sparseMask 0x1df249f24c8) (by decide +kernel) fun h =>
  let h0 := pos h (eq4951 r) rfl
  let h1 := neg h (eq241 r) rfl
  let h2 := neg h (eq4931 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17446 (r : Model) : Yes (asgn r) (seeds 17446) :=
  moveClause r 17446 (sparseMask 0x1e624c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4952 r) rfl
  let h1 := pos h (eq244 r) rfl
  h1 h0.1

theorem seed17447 (r : Model) : Yes (asgn r) (seeds 17447) :=
  moveClause r 17447 (sparseMask 0x24a224c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4952 r) rfl
  let h1 := pos h (eq4932 r) rfl
  h1 h0.2

theorem seed17448 (r : Model) : Yes (asgn r) (seeds 17448) :=
  moveClause r 17448 (sparseMask 0x1e524a124ca) (by decide +kernel) fun h =>
  let h0 := pos h (eq4952 r) rfl
  let h1 := neg h (eq244 r) rfl
  let h2 := neg h (eq4932 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17449 (r : Model) : Yes (asgn r) (seeds 17449) :=
  moveClause r 17449 (sparseMask 0x1ec24cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4953 r) rfl
  let h1 := pos h (eq247 r) rfl
  h1 h0.1

theorem seed17450 (r : Model) : Yes (asgn r) (seeds 17450) :=
  moveClause r 17450 (sparseMask 0x24a424cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4953 r) rfl
  let h1 := pos h (eq4933 r) rfl
  h1 h0.2

theorem seed17451 (r : Model) : Yes (asgn r) (seeds 17451) :=
  moveClause r 17451 (sparseMask 0x1eb24a324cc) (by decide +kernel) fun h =>
  let h0 := pos h (eq4953 r) rfl
  let h1 := neg h (eq247 r) rfl
  let h2 := neg h (eq4933 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17452 (r : Model) : Yes (asgn r) (seeds 17452) :=
  moveClause r 17452 (sparseMask 0x1f224cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4954 r) rfl
  let h1 := pos h (eq250 r) rfl
  h1 h0.1

theorem seed17453 (r : Model) : Yes (asgn r) (seeds 17453) :=
  moveClause r 17453 (sparseMask 0x24a624cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4954 r) rfl
  let h1 := pos h (eq4934 r) rfl
  h1 h0.2

theorem seed17454 (r : Model) : Yes (asgn r) (seeds 17454) :=
  moveClause r 17454 (sparseMask 0x1f124a524ce) (by decide +kernel) fun h =>
  let h0 := pos h (eq4954 r) rfl
  let h1 := neg h (eq250 r) rfl
  let h2 := neg h (eq4934 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17455 (r : Model) : Yes (asgn r) (seeds 17455) :=
  moveClause r 17455 (sparseMask 0x1f824cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4955 r) rfl
  let h1 := pos h (eq253 r) rfl
  h1 h0.1

theorem seed17456 (r : Model) : Yes (asgn r) (seeds 17456) :=
  moveClause r 17456 (sparseMask 0x24a824cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4955 r) rfl
  let h1 := pos h (eq4935 r) rfl
  h1 h0.2

theorem seed17457 (r : Model) : Yes (asgn r) (seeds 17457) :=
  moveClause r 17457 (sparseMask 0x1f724a724d0) (by decide +kernel) fun h =>
  let h0 := pos h (eq4955 r) rfl
  let h1 := neg h (eq253 r) rfl
  let h2 := neg h (eq4935 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17458 (r : Model) : Yes (asgn r) (seeds 17458) :=
  moveClause r 17458 (sparseMask 0x1fe24d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4956 r) rfl
  let h1 := pos h (eq256 r) rfl
  h1 h0.1

theorem seed17459 (r : Model) : Yes (asgn r) (seeds 17459) :=
  moveClause r 17459 (sparseMask 0x24aa24d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4956 r) rfl
  let h1 := pos h (eq4936 r) rfl
  h1 h0.2

end ElevenFiveSAT
