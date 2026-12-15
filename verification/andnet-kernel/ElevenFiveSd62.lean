import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed11160 (r : Model) : Yes (asgn r) (seeds 11160) :=
  moveClause r 11160 (sparseMask 0x201b3d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3651 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed11161 (r : Model) : Yes (asgn r) (seeds 11161) :=
  moveClause r 11161 (sparseMask 0x17a1b3d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3651 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed11162 (r : Model) : Yes (asgn r) (seeds 11162) :=
  moveClause r 11162 (sparseMask 0x1571b3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3652 r) rfl
  let h1 := neg h (eq173 r) rfl
  h0.1 h1

theorem seed11163 (r : Model) : Yes (asgn r) (seeds 11163) :=
  moveClause r 11163 (sparseMask 0x17e1b3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3652 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed11165 (r : Model) : Yes (asgn r) (seeds 11165) :=
  moveClause r 11165 (sparseMask 0x370042015d) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq29 r) rfl
  let h2 := pos h (eq34 r) rfl
  h2 (r.q.trans 7 6 1 h0 h1)

theorem seed11166 (r : Model) : Yes (asgn r) (seeds 11166) :=
  moveClause r 11166 (sparseMask 0x100015015d) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq12 r) rfl
  let h2 := pos h (eq9 r) rfl
  h2 (swap r 6 1 (r.q.mono 7 6 1 h0 (swap r 1 7 h1)))

theorem seed11167 (r : Model) : Yes (asgn r) (seeds 11167) :=
  moveClause r 11167 (sparseMask 0x15d01e3029b) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq335 r) rfl
  let h2 := neg h (eq243 r) rfl
  r.q.route 7 6 1 h0 h1 h2

theorem seed11169 (r : Model) : Yes (asgn r) (seeds 11169) :=
  moveClause r 11169 (sparseMask 0x2e1b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq3653 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed11170 (r : Model) : Yes (asgn r) (seeds 11170) :=
  moveClause r 11170 (sparseMask 0x1761b43) (by decide +kernel) fun h =>
  let h0 := neg h (eq3654 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11171 (r : Model) : Yes (asgn r) (seeds 11171) :=
  moveClause r 11171 (sparseMask 0x561b45) (by decide +kernel) fun h =>
  let h0 := neg h (eq3655 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed11172 (r : Model) : Yes (asgn r) (seeds 11172) :=
  moveClause r 11172 (sparseMask 0x17a1b45) (by decide +kernel) fun h =>
  let h0 := neg h (eq3655 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed11173 (r : Model) : Yes (asgn r) (seeds 11173) :=
  moveClause r 11173 (sparseMask 0x601b47) (by decide +kernel) fun h =>
  let h0 := neg h (eq3656 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed11174 (r : Model) : Yes (asgn r) (seeds 11174) :=
  moveClause r 11174 (sparseMask 0x17e1b47) (by decide +kernel) fun h =>
  let h0 := neg h (eq3656 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed11176 (r : Model) : Yes (asgn r) (seeds 11176) :=
  moveClause r 11176 (sparseMask 0x8f0094015d) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq73 r) rfl
  let h2 := pos h (eq75 r) rfl
  h2 (r.q.trans 7 6 2 h0 h1)

theorem seed11177 (r : Model) : Yes (asgn r) (seeds 11177) :=
  moveClause r 11177 (sparseMask 0x760079015d) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq62 r) rfl
  let h2 := pos h (eq60 r) rfl
  h2 (swap r 6 2 (r.q.mono 7 6 2 h0 (swap r 2 7 h1)))

theorem seed11178 (r : Model) : Yes (asgn r) (seeds 11178) :=
  moveClause r 11178 (sparseMask 0x15d02f703a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq470 r) rfl
  let h2 := neg h (eq381 r) rfl
  r.q.route 7 6 2 h0 h1 h2

theorem seed11180 (r : Model) : Yes (asgn r) (seeds 11180) :=
  moveClause r 11180 (sparseMask 0x8c1b49) (by decide +kernel) fun h =>
  let h0 := neg h (eq3657 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed11181 (r : Model) : Yes (asgn r) (seeds 11181) :=
  moveClause r 11181 (sparseMask 0x1761b4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3658 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11182 (r : Model) : Yes (asgn r) (seeds 11182) :=
  moveClause r 11182 (sparseMask 0x17a1b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3659 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed11183 (r : Model) : Yes (asgn r) (seeds 11183) :=
  moveClause r 11183 (sparseMask 0xa01b4f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3660 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.1

theorem seed11185 (r : Model) : Yes (asgn r) (seeds 11185) :=
  moveClause r 11185 (sparseMask 0xc900ce015d) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := pos h (eq104 r) rfl
  h2 (r.q.trans 7 6 3 h0 h1)

theorem seed11186 (r : Model) : Yes (asgn r) (seeds 11186) :=
  moveClause r 11186 (sparseMask 0xb000b3015d) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq91 r) rfl
  let h2 := pos h (eq89 r) rfl
  h2 (swap r 6 3 (r.q.mono 7 6 3 h0 (swap r 3 7 h1)))

theorem seed11187 (r : Model) : Yes (asgn r) (seeds 11187) :=
  moveClause r 11187 (sparseMask 0x15d040504b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq602 r) rfl
  let h2 := neg h (eq516 r) rfl
  r.q.route 7 6 3 h0 h1 h2

theorem seed11189 (r : Model) : Yes (asgn r) (seeds 11189) :=
  moveClause r 11189 (sparseMask 0xc61b51) (by decide +kernel) fun h =>
  let h0 := neg h (eq3661 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.1

theorem seed11190 (r : Model) : Yes (asgn r) (seeds 11190) :=
  moveClause r 11190 (sparseMask 0x1761b53) (by decide +kernel) fun h =>
  let h0 := neg h (eq3662 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11191 (r : Model) : Yes (asgn r) (seeds 11191) :=
  moveClause r 11191 (sparseMask 0x17a1b55) (by decide +kernel) fun h =>
  let h0 := neg h (eq3663 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed11192 (r : Model) : Yes (asgn r) (seeds 11192) :=
  moveClause r 11192 (sparseMask 0x17e1b57) (by decide +kernel) fun h =>
  let h0 := neg h (eq3664 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed11194 (r : Model) : Yes (asgn r) (seeds 11194) :=
  moveClause r 11194 (sparseMask 0x1030108015d) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq131 r) rfl
  let h2 := pos h (eq133 r) rfl
  h2 (r.q.trans 7 6 4 h0 h1)

theorem seed11195 (r : Model) : Yes (asgn r) (seeds 11195) :=
  moveClause r 11195 (sparseMask 0xea00ed015d) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq120 r) rfl
  let h2 := pos h (eq118 r) rfl
  h2 (swap r 6 4 (r.q.mono 7 6 4 h0 (swap r 4 7 h1)))

theorem seed11196 (r : Model) : Yes (asgn r) (seeds 11196) :=
  moveClause r 11196 (sparseMask 0x15d050d05b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq731 r) rfl
  let h2 := neg h (eq648 r) rfl
  r.q.route 7 6 4 h0 h1 h2

theorem seed11198 (r : Model) : Yes (asgn r) (seeds 11198) :=
  moveClause r 11198 (sparseMask 0x1001b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq3665 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2.1

theorem seed11199 (r : Model) : Yes (asgn r) (seeds 11199) :=
  moveClause r 11199 (sparseMask 0x1201b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq3665 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed11200 (r : Model) : Yes (asgn r) (seeds 11200) :=
  moveClause r 11200 (sparseMask 0x1761b5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3666 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11201 (r : Model) : Yes (asgn r) (seeds 11201) :=
  moveClause r 11201 (sparseMask 0x1101b5d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3667 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.1

theorem seed11202 (r : Model) : Yes (asgn r) (seeds 11202) :=
  moveClause r 11202 (sparseMask 0x17a1b5d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3667 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed11203 (r : Model) : Yes (asgn r) (seeds 11203) :=
  moveClause r 11203 (sparseMask 0x17e1b5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3668 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed11205 (r : Model) : Yes (asgn r) (seeds 11205) :=
  moveClause r 11205 (sparseMask 0x1310136015d) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq154 r) rfl
  let h2 := pos h (eq156 r) rfl
  h2 (r.q.trans 7 6 5 h0 h1)

theorem seed11206 (r : Model) : Yes (asgn r) (seeds 11206) :=
  moveClause r 11206 (sparseMask 0x11c011f015d) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq145 r) rfl
  let h2 := pos h (eq143 r) rfl
  h2 (swap r 6 5 (r.q.mono 7 6 5 h0 (swap r 5 7 h1)))

theorem seed11207 (r : Model) : Yes (asgn r) (seeds 11207) :=
  moveClause r 11207 (sparseMask 0x15d0607069d) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq848 r) rfl
  let h2 := neg h (eq773 r) rfl
  r.q.route 7 6 5 h0 h1 h2

theorem seed11209 (r : Model) : Yes (asgn r) (seeds 11209) :=
  moveClause r 11209 (sparseMask 0x13a1b61) (by decide +kernel) fun h =>
  let h0 := neg h (eq3669 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2.1

theorem seed11210 (r : Model) : Yes (asgn r) (seeds 11210) :=
  moveClause r 11210 (sparseMask 0x1761b61) (by decide +kernel) fun h =>
  let h0 := neg h (eq3669 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11211 (r : Model) : Yes (asgn r) (seeds 11211) :=
  moveClause r 11211 (sparseMask 0x13e1b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq3670 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.1

theorem seed11212 (r : Model) : Yes (asgn r) (seeds 11212) :=
  moveClause r 11212 (sparseMask 0x17a1b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq3670 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed11213 (r : Model) : Yes (asgn r) (seeds 11213) :=
  moveClause r 11213 (sparseMask 0x1421b65) (by decide +kernel) fun h =>
  let h0 := neg h (eq3671 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.1

theorem seed11214 (r : Model) : Yes (asgn r) (seeds 11214) :=
  moveClause r 11214 (sparseMask 0x17e1b65) (by decide +kernel) fun h =>
  let h0 := neg h (eq3671 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed11216 (r : Model) : Yes (asgn r) (seeds 11216) :=
  moveClause r 11216 (sparseMask 0x150015d0175) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq188 r) rfl
  let h2 := pos h (eq169 r) rfl
  h2 ((r.q.mono 7 6 8 h0 h1))

theorem seed11217 (r : Model) : Yes (asgn r) (seeds 11217) :=
  moveClause r 11217 (sparseMask 0x15d078307b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq990 r) rfl
  let h2 := neg h (eq963 r) rfl
  r.q.route 7 6 8 h0 h1 h2

theorem seed11219 (r : Model) : Yes (asgn r) (seeds 11219) :=
  moveClause r 11219 (sparseMask 0x17a1b67) (by decide +kernel) fun h =>
  let h0 := neg h (eq3672 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.1

theorem seed11220 (r : Model) : Yes (asgn r) (seeds 11220) :=
  moveClause r 11220 (sparseMask 0x1a41b67) (by decide +kernel) fun h =>
  let h0 := neg h (eq3672 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed11221 (r : Model) : Yes (asgn r) (seeds 11221) :=
  moveClause r 11221 (sparseMask 0x17e1b69) (by decide +kernel) fun h =>
  let h0 := neg h (eq3673 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.1

theorem seed11222 (r : Model) : Yes (asgn r) (seeds 11222) :=
  moveClause r 11222 (sparseMask 0x1a81b69) (by decide +kernel) fun h =>
  let h0 := neg h (eq3673 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed11224 (r : Model) : Yes (asgn r) (seeds 11224) :=
  moveClause r 11224 (sparseMask 0x154015d0179) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq190 r) rfl
  let h2 := pos h (eq171 r) rfl
  h2 ((r.q.mono 7 6 9 h0 h1))

theorem seed11225 (r : Model) : Yes (asgn r) (seeds 11225) :=
  moveClause r 11225 (sparseMask 0x15d079307bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq993 r) rfl
  let h2 := neg h (eq971 r) rfl
  r.q.route 7 6 9 h0 h1 h2

theorem seed11227 (r : Model) : Yes (asgn r) (seeds 11227) :=
  moveClause r 11227 (sparseMask 0x1be1b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3674 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed11229 (r : Model) : Yes (asgn r) (seeds 11229) :=
  moveClause r 11229 (sparseMask 0x158015d017d) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq192 r) rfl
  let h2 := pos h (eq173 r) rfl
  h2 ((r.q.mono 7 6 10 h0 h1))

theorem seed11230 (r : Model) : Yes (asgn r) (seeds 11230) :=
  moveClause r 11230 (sparseMask 0x15d079f07c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq996 r) rfl
  let h2 := neg h (eq977 r) rfl
  r.q.route 7 6 10 h0 h1 h2

theorem seed11232 (r : Model) : Yes (asgn r) (seeds 11232) :=
  moveClause r 11232 (sparseMask 0x45019107b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq990 r) rfl
  let h1 := neg h (eq202 r) rfl
  let h2 := neg h (eq36 r) rfl
  r.q.triangle 7 8 0 h0 h1 h2

theorem seed11234 (r : Model) : Yes (asgn r) (seeds 11234) :=
  moveClause r 11234 (sparseMask 0x81b6d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3675 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed11235 (r : Model) : Yes (asgn r) (seeds 11235) :=
  moveClause r 11235 (sparseMask 0xe1b6f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3676 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed11236 (r : Model) : Yes (asgn r) (seeds 11236) :=
  moveClause r 11236 (sparseMask 0x201b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq3677 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed11237 (r : Model) : Yes (asgn r) (seeds 11237) :=
  moveClause r 11237 (sparseMask 0x17a1b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq3677 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed11238 (r : Model) : Yes (asgn r) (seeds 11238) :=
  moveClause r 11238 (sparseMask 0x19d1b73) (by decide +kernel) fun h =>
  let h0 := neg h (eq3678 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed11239 (r : Model) : Yes (asgn r) (seeds 11239) :=
  moveClause r 11239 (sparseMask 0x17e1b73) (by decide +kernel) fun h =>
  let h0 := neg h (eq3678 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed11241 (r : Model) : Yes (asgn r) (seeds 11241) :=
  moveClause r 11241 (sparseMask 0x2e1b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq3679 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed11242 (r : Model) : Yes (asgn r) (seeds 11242) :=
  moveClause r 11242 (sparseMask 0x381b77) (by decide +kernel) fun h =>
  let h0 := neg h (eq3680 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed11243 (r : Model) : Yes (asgn r) (seeds 11243) :=
  moveClause r 11243 (sparseMask 0x1991b79) (by decide +kernel) fun h =>
  let h0 := neg h (eq3681 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed11244 (r : Model) : Yes (asgn r) (seeds 11244) :=
  moveClause r 11244 (sparseMask 0x561b79) (by decide +kernel) fun h =>
  let h0 := neg h (eq3681 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed11245 (r : Model) : Yes (asgn r) (seeds 11245) :=
  moveClause r 11245 (sparseMask 0x19d1b7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3682 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed11246 (r : Model) : Yes (asgn r) (seeds 11246) :=
  moveClause r 11246 (sparseMask 0x601b7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3682 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed11247 (r : Model) : Yes (asgn r) (seeds 11247) :=
  moveClause r 11247 (sparseMask 0x17e1b7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3682 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed11249 (r : Model) : Yes (asgn r) (seeds 11249) :=
  moveClause r 11249 (sparseMask 0x40b04c707b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq990 r) rfl
  let h1 := neg h (eq613 r) rfl
  let h2 := neg h (eq519 r) rfl
  r.q.triangle 7 8 3 h0 h1 h2

theorem seed11251 (r : Model) : Yes (asgn r) (seeds 11251) :=
  moveClause r 11251 (sparseMask 0xc61b7d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3687 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.1

theorem seed11252 (r : Model) : Yes (asgn r) (seeds 11252) :=
  moveClause r 11252 (sparseMask 0x14c1b7f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3688 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed11253 (r : Model) : Yes (asgn r) (seeds 11253) :=
  moveClause r 11253 (sparseMask 0xd61b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq3689 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.1

theorem seed11254 (r : Model) : Yes (asgn r) (seeds 11254) :=
  moveClause r 11254 (sparseMask 0xda1b83) (by decide +kernel) fun h =>
  let h0 := neg h (eq3690 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.1

theorem seed11257 (r : Model) : Yes (asgn r) (seeds 11257) :=
  moveClause r 11257 (sparseMask 0x1201b85) (by decide +kernel) fun h =>
  let h0 := neg h (eq3691 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed11258 (r : Model) : Yes (asgn r) (seeds 11258) :=
  moveClause r 11258 (sparseMask 0x14c1b87) (by decide +kernel) fun h =>
  let h0 := neg h (eq3692 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed11259 (r : Model) : Yes (asgn r) (seeds 11259) :=
  moveClause r 11259 (sparseMask 0x1101b89) (by decide +kernel) fun h =>
  let h0 := neg h (eq3693 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.1

theorem seed11260 (r : Model) : Yes (asgn r) (seeds 11260) :=
  moveClause r 11260 (sparseMask 0x17a1b89) (by decide +kernel) fun h =>
  let h0 := neg h (eq3693 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed11261 (r : Model) : Yes (asgn r) (seeds 11261) :=
  moveClause r 11261 (sparseMask 0x19d1b8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3694 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed11262 (r : Model) : Yes (asgn r) (seeds 11262) :=
  moveClause r 11262 (sparseMask 0x1141b8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3694 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.1

theorem seed11263 (r : Model) : Yes (asgn r) (seeds 11263) :=
  moveClause r 11263 (sparseMask 0x17e1b8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3694 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed11266 (r : Model) : Yes (asgn r) (seeds 11266) :=
  moveClause r 11266 (sparseMask 0x1321b8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3695 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.1

theorem seed11267 (r : Model) : Yes (asgn r) (seeds 11267) :=
  moveClause r 11267 (sparseMask 0x13e1b8f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3696 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.1

theorem seed11268 (r : Model) : Yes (asgn r) (seeds 11268) :=
  moveClause r 11268 (sparseMask 0x17e1b91) (by decide +kernel) fun h =>
  let h0 := neg h (eq3697 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed11271 (r : Model) : Yes (asgn r) (seeds 11271) :=
  moveClause r 11271 (sparseMask 0x1661b93) (by decide +kernel) fun h =>
  let h0 := neg h (eq3698 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.1

theorem seed11272 (r : Model) : Yes (asgn r) (seeds 11272) :=
  moveClause r 11272 (sparseMask 0x17a1b93) (by decide +kernel) fun h =>
  let h0 := neg h (eq3698 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed11273 (r : Model) : Yes (asgn r) (seeds 11273) :=
  moveClause r 11273 (sparseMask 0x16a1b95) (by decide +kernel) fun h =>
  let h0 := neg h (eq3699 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.1

theorem seed11274 (r : Model) : Yes (asgn r) (seeds 11274) :=
  moveClause r 11274 (sparseMask 0x17e1b95) (by decide +kernel) fun h =>
  let h0 := neg h (eq3699 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed11276 (r : Model) : Yes (asgn r) (seeds 11276) :=
  moveClause r 11276 (sparseMask 0x7b9084d0871) (by decide +kernel) fun h =>
  let h0 := neg h (eq990 r) rfl
  let h1 := neg h (eq1082 r) rfl
  let h2 := neg h (eq1064 r) rfl
  r.q.triangle 7 8 9 h0 h1 h2

theorem seed11278 (r : Model) : Yes (asgn r) (seeds 11278) :=
  moveClause r 11278 (sparseMask 0x19d1b97) (by decide +kernel) fun h =>
  let h0 := neg h (eq3700 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed11279 (r : Model) : Yes (asgn r) (seeds 11279) :=
  moveClause r 11279 (sparseMask 0x17e1b97) (by decide +kernel) fun h =>
  let h0 := neg h (eq3700 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.1

theorem seed11285 (r : Model) : Yes (asgn r) (seeds 11285) :=
  moveClause r 11285 (sparseMask 0x4501ad07bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq993 r) rfl
  let h1 := neg h (eq216 r) rfl
  let h2 := neg h (eq36 r) rfl
  r.q.triangle 7 9 0 h0 h1 h2

theorem seed11287 (r : Model) : Yes (asgn r) (seeds 11287) :=
  moveClause r 11287 (sparseMask 0x81b99) (by decide +kernel) fun h =>
  let h0 := neg h (eq3701 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed11288 (r : Model) : Yes (asgn r) (seeds 11288) :=
  moveClause r 11288 (sparseMask 0xe1b9b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3702 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed11289 (r : Model) : Yes (asgn r) (seeds 11289) :=
  moveClause r 11289 (sparseMask 0x1a1b9d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3703 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed11290 (r : Model) : Yes (asgn r) (seeds 11290) :=
  moveClause r 11290 (sparseMask 0x1b71b9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3704 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed11291 (r : Model) : Yes (asgn r) (seeds 11291) :=
  moveClause r 11291 (sparseMask 0x261b9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3704 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.2.1

theorem seed11292 (r : Model) : Yes (asgn r) (seeds 11292) :=
  moveClause r 11292 (sparseMask 0x17e1b9f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3704 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed11295 (r : Model) : Yes (asgn r) (seeds 11295) :=
  moveClause r 11295 (sparseMask 0x2e1ba1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3705 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed11296 (r : Model) : Yes (asgn r) (seeds 11296) :=
  moveClause r 11296 (sparseMask 0x381ba3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3706 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed11297 (r : Model) : Yes (asgn r) (seeds 11297) :=
  moveClause r 11297 (sparseMask 0x1761ba5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3707 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11298 (r : Model) : Yes (asgn r) (seeds 11298) :=
  moveClause r 11298 (sparseMask 0x601ba7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3708 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed11301 (r : Model) : Yes (asgn r) (seeds 11301) :=
  moveClause r 11301 (sparseMask 0x8c1ba9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3709 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed11302 (r : Model) : Yes (asgn r) (seeds 11302) :=
  moveClause r 11302 (sparseMask 0x901bab) (by decide +kernel) fun h =>
  let h0 := neg h (eq3710 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed11303 (r : Model) : Yes (asgn r) (seeds 11303) :=
  moveClause r 11303 (sparseMask 0x1991bad) (by decide +kernel) fun h =>
  let h0 := neg h (eq3711 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed11304 (r : Model) : Yes (asgn r) (seeds 11304) :=
  moveClause r 11304 (sparseMask 0x1761bad) (by decide +kernel) fun h =>
  let h0 := neg h (eq3711 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11305 (r : Model) : Yes (asgn r) (seeds 11305) :=
  moveClause r 11305 (sparseMask 0xa01baf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3712 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.1

theorem seed11306 (r : Model) : Yes (asgn r) (seeds 11306) :=
  moveClause r 11306 (sparseMask 0x17e1baf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3712 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed11308 (r : Model) : Yes (asgn r) (seeds 11308) :=
  moveClause r 11308 (sparseMask 0x40b04db07bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq993 r) rfl
  let h1 := neg h (eq623 r) rfl
  let h2 := neg h (eq519 r) rfl
  r.q.triangle 7 9 3 h0 h1 h2

theorem seed11310 (r : Model) : Yes (asgn r) (seeds 11310) :=
  moveClause r 11310 (sparseMask 0xc61bb1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3713 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.1

theorem seed11311 (r : Model) : Yes (asgn r) (seeds 11311) :=
  moveClause r 11311 (sparseMask 0x1201bb1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3713 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed11312 (r : Model) : Yes (asgn r) (seeds 11312) :=
  moveClause r 11312 (sparseMask 0xca1bb3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3714 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.1

theorem seed11313 (r : Model) : Yes (asgn r) (seeds 11313) :=
  moveClause r 11313 (sparseMask 0x14c1bb3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3714 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed11314 (r : Model) : Yes (asgn r) (seeds 11314) :=
  moveClause r 11314 (sparseMask 0x1991bb5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3715 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed11315 (r : Model) : Yes (asgn r) (seeds 11315) :=
  moveClause r 11315 (sparseMask 0x1761bb5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3715 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11316 (r : Model) : Yes (asgn r) (seeds 11316) :=
  moveClause r 11316 (sparseMask 0xda1bb7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3716 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.1

theorem seed11317 (r : Model) : Yes (asgn r) (seeds 11317) :=
  moveClause r 11317 (sparseMask 0x17e1bb7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3716 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed11319 (r : Model) : Yes (asgn r) (seeds 11319) :=
  moveClause r 11319 (sparseMask 0x51305dd07bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq993 r) rfl
  let h1 := neg h (eq752 r) rfl
  let h2 := neg h (eq651 r) rfl
  r.q.triangle 7 9 4 h0 h1 h2

theorem seed11321 (r : Model) : Yes (asgn r) (seeds 11321) :=
  moveClause r 11321 (sparseMask 0x1201bb9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3717 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed11322 (r : Model) : Yes (asgn r) (seeds 11322) :=
  moveClause r 11322 (sparseMask 0x1531bbb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3718 r) rfl
  let h1 := neg h (eq171 r) rfl
  h0.1 h1

theorem seed11323 (r : Model) : Yes (asgn r) (seeds 11323) :=
  moveClause r 11323 (sparseMask 0x1041bbb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3718 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.1

theorem seed11324 (r : Model) : Yes (asgn r) (seeds 11324) :=
  moveClause r 11324 (sparseMask 0x14c1bbb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3718 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed11325 (r : Model) : Yes (asgn r) (seeds 11325) :=
  moveClause r 11325 (sparseMask 0x1991bbd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3719 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed11326 (r : Model) : Yes (asgn r) (seeds 11326) :=
  moveClause r 11326 (sparseMask 0x10c1bbd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3719 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.1

theorem seed11327 (r : Model) : Yes (asgn r) (seeds 11327) :=
  moveClause r 11327 (sparseMask 0x1761bbd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3719 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11328 (r : Model) : Yes (asgn r) (seeds 11328) :=
  moveClause r 11328 (sparseMask 0x1141bbf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3720 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.1

theorem seed11329 (r : Model) : Yes (asgn r) (seeds 11329) :=
  moveClause r 11329 (sparseMask 0x17e1bbf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3720 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed11332 (r : Model) : Yes (asgn r) (seeds 11332) :=
  moveClause r 11332 (sparseMask 0x6eb079307bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq993 r) rfl
  let h1 := neg h (eq971 r) rfl
  let h2 := neg h (eq887 r) rfl
  r.q.triangle 7 9 6 h0 h1 h2

theorem seed11334 (r : Model) : Yes (asgn r) (seeds 11334) :=
  moveClause r 11334 (sparseMask 0x1761bc1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3724 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11335 (r : Model) : Yes (asgn r) (seeds 11335) :=
  moveClause r 11335 (sparseMask 0x17e1bc3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3725 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed11337 (r : Model) : Yes (asgn r) (seeds 11337) :=
  moveClause r 11337 (sparseMask 0x7bf083f08f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq993 r) rfl
  let h1 := neg h (eq1146 r) rfl
  let h2 := neg h (eq1057 r) rfl
  r.q.triangle 7 9 8 h0 h1 h2

theorem seed11339 (r : Model) : Yes (asgn r) (seeds 11339) :=
  moveClause r 11339 (sparseMask 0x1b71bc5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3726 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

end ElevenFiveSAT
