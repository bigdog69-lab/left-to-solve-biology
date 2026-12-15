import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed180 (r : Model) : Yes (asgn r) (seeds 180) :=
  moveClause r 180 (sparseMask 0xdf00e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq113 r) rfl
  let h1 := neg h (eq115 r) rfl
  r.q.asymm 0 4 h0 h1

theorem seed181 (r : Model) : Yes (asgn r) (seeds 181) :=
  moveClause r 181 (sparseMask 0x800e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq117 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.1

theorem seed182 (r : Model) : Yes (asgn r) (seeds 182) :=
  moveClause r 182 (sparseMask 0x700e500e8) (by decide +kernel) fun h =>
  let h0 := pos h (eq117 r) rfl
  let h1 := neg h (eq5 r) rfl
  let h2 := neg h (eq116 r) rfl
  h0 ⟨h1,h2⟩

theorem seed183 (r : Model) : Yes (asgn r) (seeds 183) :=
  moveClause r 183 (sparseMask 0xe00eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq119 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.1

theorem seed184 (r : Model) : Yes (asgn r) (seeds 184) :=
  moveClause r 184 (sparseMask 0xea00eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq119 r) rfl
  let h1 := pos h (eq118 r) rfl
  h1 h0.2

theorem seed185 (r : Model) : Yes (asgn r) (seeds 185) :=
  moveClause r 185 (sparseMask 0xd00e900ec) (by decide +kernel) fun h =>
  let h0 := pos h (eq119 r) rfl
  let h1 := neg h (eq8 r) rfl
  let h2 := neg h (eq118 r) rfl
  h0 ⟨h1,h2⟩

theorem seed186 (r : Model) : Yes (asgn r) (seeds 186) :=
  moveClause r 186 (sparseMask 0x1400ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq121 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.1

theorem seed187 (r : Model) : Yes (asgn r) (seeds 187) :=
  moveClause r 187 (sparseMask 0xee00ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq121 r) rfl
  let h1 := pos h (eq120 r) rfl
  h1 h0.2

theorem seed188 (r : Model) : Yes (asgn r) (seeds 188) :=
  moveClause r 188 (sparseMask 0x1300ed00f0) (by decide +kernel) fun h =>
  let h0 := pos h (eq121 r) rfl
  let h1 := neg h (eq11 r) rfl
  let h2 := neg h (eq120 r) rfl
  h0 ⟨h1,h2⟩

theorem seed189 (r : Model) : Yes (asgn r) (seeds 189) :=
  moveClause r 189 (sparseMask 0x1a00f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq123 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.1

theorem seed190 (r : Model) : Yes (asgn r) (seeds 190) :=
  moveClause r 190 (sparseMask 0xf200f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq123 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2

theorem seed191 (r : Model) : Yes (asgn r) (seeds 191) :=
  moveClause r 191 (sparseMask 0x1900f100f4) (by decide +kernel) fun h =>
  let h0 := pos h (eq123 r) rfl
  let h1 := neg h (eq14 r) rfl
  let h2 := neg h (eq122 r) rfl
  h0 ⟨h1,h2⟩

theorem seed192 (r : Model) : Yes (asgn r) (seeds 192) :=
  moveClause r 192 (sparseMask 0x2000f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq125 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.1

theorem seed193 (r : Model) : Yes (asgn r) (seeds 193) :=
  moveClause r 193 (sparseMask 0xf600f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq125 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2

theorem seed194 (r : Model) : Yes (asgn r) (seeds 194) :=
  moveClause r 194 (sparseMask 0x1f00f500f8) (by decide +kernel) fun h =>
  let h0 := pos h (eq125 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq124 r) rfl
  h0 ⟨h1,h2⟩

theorem seed195 (r : Model) : Yes (asgn r) (seeds 195) :=
  moveClause r 195 (sparseMask 0x2600fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq127 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.1

theorem seed196 (r : Model) : Yes (asgn r) (seeds 196) :=
  moveClause r 196 (sparseMask 0xfa00fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq127 r) rfl
  let h1 := pos h (eq126 r) rfl
  h1 h0.2

theorem seed197 (r : Model) : Yes (asgn r) (seeds 197) :=
  moveClause r 197 (sparseMask 0x2500f900fc) (by decide +kernel) fun h =>
  let h0 := pos h (eq127 r) rfl
  let h1 := neg h (eq20 r) rfl
  let h2 := neg h (eq126 r) rfl
  h0 ⟨h1,h2⟩

theorem seed198 (r : Model) : Yes (asgn r) (seeds 198) :=
  moveClause r 198 (sparseMask 0xfb00fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq128 r) rfl
  let h1 := neg h (eq127 r) rfl
  h0.1 h1

theorem seed199 (r : Model) : Yes (asgn r) (seeds 199) :=
  moveClause r 199 (sparseMask 0xf700fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq128 r) rfl
  let h1 := neg h (eq125 r) rfl
  h0.2.1 h1

theorem seed200 (r : Model) : Yes (asgn r) (seeds 200) :=
  moveClause r 200 (sparseMask 0xf300fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq128 r) rfl
  let h1 := neg h (eq123 r) rfl
  h0.2.2.1 h1

theorem seed201 (r : Model) : Yes (asgn r) (seeds 201) :=
  moveClause r 201 (sparseMask 0xef00fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq128 r) rfl
  let h1 := neg h (eq121 r) rfl
  h0.2.2.2.1 h1

theorem seed202 (r : Model) : Yes (asgn r) (seeds 202) :=
  moveClause r 202 (sparseMask 0xeb00fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq128 r) rfl
  let h1 := neg h (eq119 r) rfl
  h0.2.2.2.2.1 h1

theorem seed203 (r : Model) : Yes (asgn r) (seeds 203) :=
  moveClause r 203 (sparseMask 0xe700fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq128 r) rfl
  let h1 := neg h (eq117 r) rfl
  h0.2.2.2.2.2 h1

theorem seed204 (r : Model) : Yes (asgn r) (seeds 204) :=
  moveClause r 204 (sparseMask 0xe800ec00f000f400f800fc00fe) (by decide +kernel) fun h =>
  let h0 := pos h (eq128 r) rfl
  let h1 := pos h (eq127 r) rfl
  let h2 := pos h (eq125 r) rfl
  let h3 := pos h (eq123 r) rfl
  let h4 := pos h (eq121 r) rfl
  let h5 := pos h (eq119 r) rfl
  let h6 := pos h (eq117 r) rfl
  h0 ⟨h1,h2,h3,h4,h5,h6⟩

theorem seed205 (r : Model) : Yes (asgn r) (seeds 205) :=
  moveClause r 205 (sparseMask 0xdf00fe) (by decide +kernel) fun h =>
  let h0 := neg h (eq113 r) rfl
  let h1 := pos h (eq128 r) rfl
  h1 ⟨(fun x : q127 r => r.q.forward 0 4 10 h0 x.1 (swap r 4 10 x.2)),(fun x : q125 r => r.q.forward 0 4 9 h0 x.1 (swap r 4 9 x.2)),(fun x : q123 r => r.q.forward 0 4 8 h0 x.1 (swap r 4 8 x.2)),(fun x : q121 r => r.q.forward 0 4 7 h0 x.1 (swap r 4 7 x.2)),(fun x : q119 r => r.q.forward 0 4 6 h0 x.1 (swap r 4 6 x.2)),(fun x : q117 r => r.q.forward 0 4 5 h0 x.1 (swap r 4 5 x.2))⟩

theorem seed206 (r : Model) : Yes (asgn r) (seeds 206) :=
  moveClause r 206 (sparseMask 0x340101) (by decide +kernel) fun h =>
  let h0 := neg h (eq130 r) rfl
  let h1 := pos h (eq27 r) rfl
  h1 h0.1

theorem seed207 (r : Model) : Yes (asgn r) (seeds 207) :=
  moveClause r 207 (sparseMask 0x1000101) (by decide +kernel) fun h =>
  let h0 := neg h (eq130 r) rfl
  let h1 := pos h (eq129 r) rfl
  h1 h0.2

theorem seed208 (r : Model) : Yes (asgn r) (seeds 208) :=
  moveClause r 208 (sparseMask 0x3300ff0102) (by decide +kernel) fun h =>
  let h0 := pos h (eq130 r) rfl
  let h1 := neg h (eq27 r) rfl
  let h2 := neg h (eq129 r) rfl
  h0 ⟨h1,h2⟩

theorem seed209 (r : Model) : Yes (asgn r) (seeds 209) :=
  moveClause r 209 (sparseMask 0x3e0105) (by decide +kernel) fun h =>
  let h0 := neg h (eq132 r) rfl
  let h1 := pos h (eq32 r) rfl
  h1 h0.1

theorem seed210 (r : Model) : Yes (asgn r) (seeds 210) :=
  moveClause r 210 (sparseMask 0x1040105) (by decide +kernel) fun h =>
  let h0 := neg h (eq132 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2

theorem seed211 (r : Model) : Yes (asgn r) (seeds 211) :=
  moveClause r 211 (sparseMask 0x3d01030106) (by decide +kernel) fun h =>
  let h0 := pos h (eq132 r) rfl
  let h1 := neg h (eq32 r) rfl
  let h2 := neg h (eq131 r) rfl
  h0 ⟨h1,h2⟩

theorem seed212 (r : Model) : Yes (asgn r) (seeds 212) :=
  moveClause r 212 (sparseMask 0x480109) (by decide +kernel) fun h =>
  let h0 := neg h (eq134 r) rfl
  let h1 := pos h (eq37 r) rfl
  h1 h0.1

theorem seed213 (r : Model) : Yes (asgn r) (seeds 213) :=
  moveClause r 213 (sparseMask 0x1080109) (by decide +kernel) fun h =>
  let h0 := neg h (eq134 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2

theorem seed214 (r : Model) : Yes (asgn r) (seeds 214) :=
  moveClause r 214 (sparseMask 0x470107010a) (by decide +kernel) fun h =>
  let h0 := pos h (eq134 r) rfl
  let h1 := neg h (eq37 r) rfl
  let h2 := neg h (eq133 r) rfl
  h0 ⟨h1,h2⟩

theorem seed215 (r : Model) : Yes (asgn r) (seeds 215) :=
  moveClause r 215 (sparseMask 0x52010d) (by decide +kernel) fun h =>
  let h0 := neg h (eq136 r) rfl
  let h1 := pos h (eq42 r) rfl
  h1 h0.1

theorem seed216 (r : Model) : Yes (asgn r) (seeds 216) :=
  moveClause r 216 (sparseMask 0x10c010d) (by decide +kernel) fun h =>
  let h0 := neg h (eq136 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2

theorem seed217 (r : Model) : Yes (asgn r) (seeds 217) :=
  moveClause r 217 (sparseMask 0x51010b010e) (by decide +kernel) fun h =>
  let h0 := pos h (eq136 r) rfl
  let h1 := neg h (eq42 r) rfl
  let h2 := neg h (eq135 r) rfl
  h0 ⟨h1,h2⟩

theorem seed218 (r : Model) : Yes (asgn r) (seeds 218) :=
  moveClause r 218 (sparseMask 0x5c0111) (by decide +kernel) fun h =>
  let h0 := neg h (eq138 r) rfl
  let h1 := pos h (eq47 r) rfl
  h1 h0.1

theorem seed219 (r : Model) : Yes (asgn r) (seeds 219) :=
  moveClause r 219 (sparseMask 0x1100111) (by decide +kernel) fun h =>
  let h0 := neg h (eq138 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2

theorem seed220 (r : Model) : Yes (asgn r) (seeds 220) :=
  moveClause r 220 (sparseMask 0x5b010f0112) (by decide +kernel) fun h =>
  let h0 := pos h (eq138 r) rfl
  let h1 := neg h (eq47 r) rfl
  let h2 := neg h (eq137 r) rfl
  h0 ⟨h1,h2⟩

theorem seed221 (r : Model) : Yes (asgn r) (seeds 221) :=
  moveClause r 221 (sparseMask 0x660115) (by decide +kernel) fun h =>
  let h0 := neg h (eq140 r) rfl
  let h1 := pos h (eq52 r) rfl
  h1 h0.1

theorem seed222 (r : Model) : Yes (asgn r) (seeds 222) :=
  moveClause r 222 (sparseMask 0x1140115) (by decide +kernel) fun h =>
  let h0 := neg h (eq140 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2

theorem seed223 (r : Model) : Yes (asgn r) (seeds 223) :=
  moveClause r 223 (sparseMask 0x6501130116) (by decide +kernel) fun h =>
  let h0 := pos h (eq140 r) rfl
  let h1 := neg h (eq52 r) rfl
  let h2 := neg h (eq139 r) rfl
  h0 ⟨h1,h2⟩

theorem seed224 (r : Model) : Yes (asgn r) (seeds 224) :=
  moveClause r 224 (sparseMask 0x1150117) (by decide +kernel) fun h =>
  let h0 := neg h (eq141 r) rfl
  let h1 := neg h (eq140 r) rfl
  h0.1 h1

theorem seed225 (r : Model) : Yes (asgn r) (seeds 225) :=
  moveClause r 225 (sparseMask 0x1110117) (by decide +kernel) fun h =>
  let h0 := neg h (eq141 r) rfl
  let h1 := neg h (eq138 r) rfl
  h0.2.1 h1

theorem seed226 (r : Model) : Yes (asgn r) (seeds 226) :=
  moveClause r 226 (sparseMask 0x10d0117) (by decide +kernel) fun h =>
  let h0 := neg h (eq141 r) rfl
  let h1 := neg h (eq136 r) rfl
  h0.2.2.1 h1

theorem seed227 (r : Model) : Yes (asgn r) (seeds 227) :=
  moveClause r 227 (sparseMask 0x1090117) (by decide +kernel) fun h =>
  let h0 := neg h (eq141 r) rfl
  let h1 := neg h (eq134 r) rfl
  h0.2.2.2.1 h1

theorem seed228 (r : Model) : Yes (asgn r) (seeds 228) :=
  moveClause r 228 (sparseMask 0x1050117) (by decide +kernel) fun h =>
  let h0 := neg h (eq141 r) rfl
  let h1 := neg h (eq132 r) rfl
  h0.2.2.2.2.1 h1

theorem seed229 (r : Model) : Yes (asgn r) (seeds 229) :=
  moveClause r 229 (sparseMask 0x1010117) (by decide +kernel) fun h =>
  let h0 := neg h (eq141 r) rfl
  let h1 := neg h (eq130 r) rfl
  h0.2.2.2.2.2 h1

theorem seed230 (r : Model) : Yes (asgn r) (seeds 230) :=
  moveClause r 230 (sparseMask 0x1020106010a010e011201160118) (by decide +kernel) fun h =>
  let h0 := pos h (eq141 r) rfl
  let h1 := pos h (eq140 r) rfl
  let h2 := pos h (eq138 r) rfl
  let h3 := pos h (eq136 r) rfl
  let h4 := pos h (eq134 r) rfl
  let h5 := pos h (eq132 r) rfl
  let h6 := pos h (eq130 r) rfl
  h0 ⟨h1,h2,h3,h4,h5,h6⟩

theorem seed231 (r : Model) : Yes (asgn r) (seeds 231) :=
  moveClause r 231 (sparseMask 0xdf0118) (by decide +kernel) fun h =>
  let h0 := neg h (eq113 r) rfl
  let h1 := pos h (eq141 r) rfl
  h1 ⟨(fun x : q140 r => r.q.back 0 4 10 h0 x.2 ⟨(swap r 0 10 x.1.2),x.1.1⟩),(fun x : q138 r => r.q.back 0 4 9 h0 x.2 ⟨(swap r 0 9 x.1.2),x.1.1⟩),(fun x : q136 r => r.q.back 0 4 8 h0 x.2 ⟨(swap r 0 8 x.1.2),x.1.1⟩),(fun x : q134 r => r.q.back 0 4 7 h0 x.2 ⟨(swap r 0 7 x.1.2),x.1.1⟩),(fun x : q132 r => r.q.back 0 4 6 h0 x.2 ⟨(swap r 0 6 x.1.2),x.1.1⟩),(fun x : q130 r => r.q.back 0 4 5 h0 x.2 ⟨(swap r 0 5 x.1.2),x.1.1⟩)⟩

theorem seed232 (r : Model) : Yes (asgn r) (seeds 232) :=
  moveClause r 232 0x1800000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq26 r) rfl
  let h1 := pos h (eq25 r) rfl
  h1 ((r.q.sub 0 5 h0))

theorem seed233 (r : Model) : Yes (asgn r) (seeds 233) :=
  moveClause r 233 (sparseMask 0x310119) (by decide +kernel) fun h =>
  let h0 := neg h (eq26 r) rfl
  let h1 := neg h (eq142 r) rfl
  r.q.asymm 0 5 h0 h1

theorem seed234 (r : Model) : Yes (asgn r) (seeds 234) :=
  moveClause r 234 (sparseMask 0xe011d) (by decide +kernel) fun h =>
  let h0 := neg h (eq144 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.1

theorem seed235 (r : Model) : Yes (asgn r) (seeds 235) :=
  moveClause r 235 (sparseMask 0x11c011d) (by decide +kernel) fun h =>
  let h0 := neg h (eq144 r) rfl
  let h1 := pos h (eq143 r) rfl
  h1 h0.2

theorem seed236 (r : Model) : Yes (asgn r) (seeds 236) :=
  moveClause r 236 (sparseMask 0xd011b011e) (by decide +kernel) fun h =>
  let h0 := pos h (eq144 r) rfl
  let h1 := neg h (eq8 r) rfl
  let h2 := neg h (eq143 r) rfl
  h0 ⟨h1,h2⟩

theorem seed237 (r : Model) : Yes (asgn r) (seeds 237) :=
  moveClause r 237 (sparseMask 0x140121) (by decide +kernel) fun h =>
  let h0 := neg h (eq146 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.1

theorem seed238 (r : Model) : Yes (asgn r) (seeds 238) :=
  moveClause r 238 (sparseMask 0x1200121) (by decide +kernel) fun h =>
  let h0 := neg h (eq146 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2

theorem seed239 (r : Model) : Yes (asgn r) (seeds 239) :=
  moveClause r 239 (sparseMask 0x13011f0122) (by decide +kernel) fun h =>
  let h0 := pos h (eq146 r) rfl
  let h1 := neg h (eq11 r) rfl
  let h2 := neg h (eq145 r) rfl
  h0 ⟨h1,h2⟩

theorem seed240 (r : Model) : Yes (asgn r) (seeds 240) :=
  moveClause r 240 (sparseMask 0x1a0125) (by decide +kernel) fun h =>
  let h0 := neg h (eq148 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.1

theorem seed241 (r : Model) : Yes (asgn r) (seeds 241) :=
  moveClause r 241 (sparseMask 0x1240125) (by decide +kernel) fun h =>
  let h0 := neg h (eq148 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2

theorem seed242 (r : Model) : Yes (asgn r) (seeds 242) :=
  moveClause r 242 (sparseMask 0x1901230126) (by decide +kernel) fun h =>
  let h0 := pos h (eq148 r) rfl
  let h1 := neg h (eq14 r) rfl
  let h2 := neg h (eq147 r) rfl
  h0 ⟨h1,h2⟩

theorem seed243 (r : Model) : Yes (asgn r) (seeds 243) :=
  moveClause r 243 (sparseMask 0x200129) (by decide +kernel) fun h =>
  let h0 := neg h (eq150 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.1

theorem seed244 (r : Model) : Yes (asgn r) (seeds 244) :=
  moveClause r 244 (sparseMask 0x1280129) (by decide +kernel) fun h =>
  let h0 := neg h (eq150 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2

theorem seed245 (r : Model) : Yes (asgn r) (seeds 245) :=
  moveClause r 245 (sparseMask 0x1f0127012a) (by decide +kernel) fun h =>
  let h0 := pos h (eq150 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq149 r) rfl
  h0 ⟨h1,h2⟩

theorem seed246 (r : Model) : Yes (asgn r) (seeds 246) :=
  moveClause r 246 (sparseMask 0x26012d) (by decide +kernel) fun h =>
  let h0 := neg h (eq152 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.1

theorem seed247 (r : Model) : Yes (asgn r) (seeds 247) :=
  moveClause r 247 (sparseMask 0x12c012d) (by decide +kernel) fun h =>
  let h0 := neg h (eq152 r) rfl
  let h1 := pos h (eq151 r) rfl
  h1 h0.2

theorem seed248 (r : Model) : Yes (asgn r) (seeds 248) :=
  moveClause r 248 (sparseMask 0x25012b012e) (by decide +kernel) fun h =>
  let h0 := pos h (eq152 r) rfl
  let h1 := neg h (eq20 r) rfl
  let h2 := neg h (eq151 r) rfl
  h0 ⟨h1,h2⟩

theorem seed249 (r : Model) : Yes (asgn r) (seeds 249) :=
  moveClause r 249 (sparseMask 0x12d012f) (by decide +kernel) fun h =>
  let h0 := neg h (eq153 r) rfl
  let h1 := neg h (eq152 r) rfl
  h0.1 h1

theorem seed250 (r : Model) : Yes (asgn r) (seeds 250) :=
  moveClause r 250 (sparseMask 0x129012f) (by decide +kernel) fun h =>
  let h0 := neg h (eq153 r) rfl
  let h1 := neg h (eq150 r) rfl
  h0.2.1 h1

theorem seed251 (r : Model) : Yes (asgn r) (seeds 251) :=
  moveClause r 251 (sparseMask 0x125012f) (by decide +kernel) fun h =>
  let h0 := neg h (eq153 r) rfl
  let h1 := neg h (eq148 r) rfl
  h0.2.2.1 h1

theorem seed252 (r : Model) : Yes (asgn r) (seeds 252) :=
  moveClause r 252 (sparseMask 0x121012f) (by decide +kernel) fun h =>
  let h0 := neg h (eq153 r) rfl
  let h1 := neg h (eq146 r) rfl
  h0.2.2.2.1 h1

theorem seed253 (r : Model) : Yes (asgn r) (seeds 253) :=
  moveClause r 253 (sparseMask 0x11d012f) (by decide +kernel) fun h =>
  let h0 := neg h (eq153 r) rfl
  let h1 := neg h (eq144 r) rfl
  h0.2.2.2.2 h1

theorem seed254 (r : Model) : Yes (asgn r) (seeds 254) :=
  moveClause r 254 (sparseMask 0x11e01220126012a012e0130) (by decide +kernel) fun h =>
  let h0 := pos h (eq153 r) rfl
  let h1 := pos h (eq152 r) rfl
  let h2 := pos h (eq150 r) rfl
  let h3 := pos h (eq148 r) rfl
  let h4 := pos h (eq146 r) rfl
  let h5 := pos h (eq144 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed255 (r : Model) : Yes (asgn r) (seeds 255) :=
  moveClause r 255 (sparseMask 0x310130) (by decide +kernel) fun h =>
  let h0 := neg h (eq26 r) rfl
  let h1 := pos h (eq153 r) rfl
  h1 ⟨(fun x : q152 r => r.q.forward 0 5 10 h0 x.1 (swap r 5 10 x.2)),(fun x : q150 r => r.q.forward 0 5 9 h0 x.1 (swap r 5 9 x.2)),(fun x : q148 r => r.q.forward 0 5 8 h0 x.1 (swap r 5 8 x.2)),(fun x : q146 r => r.q.forward 0 5 7 h0 x.1 (swap r 5 7 x.2)),(fun x : q144 r => r.q.forward 0 5 6 h0 x.1 (swap r 5 6 x.2))⟩

theorem seed256 (r : Model) : Yes (asgn r) (seeds 256) :=
  moveClause r 256 (sparseMask 0x3e0133) (by decide +kernel) fun h =>
  let h0 := neg h (eq155 r) rfl
  let h1 := pos h (eq32 r) rfl
  h1 h0.1

theorem seed257 (r : Model) : Yes (asgn r) (seeds 257) :=
  moveClause r 257 (sparseMask 0x1320133) (by decide +kernel) fun h =>
  let h0 := neg h (eq155 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2

theorem seed258 (r : Model) : Yes (asgn r) (seeds 258) :=
  moveClause r 258 (sparseMask 0x3d01310134) (by decide +kernel) fun h =>
  let h0 := pos h (eq155 r) rfl
  let h1 := neg h (eq32 r) rfl
  let h2 := neg h (eq154 r) rfl
  h0 ⟨h1,h2⟩

theorem seed259 (r : Model) : Yes (asgn r) (seeds 259) :=
  moveClause r 259 (sparseMask 0x480137) (by decide +kernel) fun h =>
  let h0 := neg h (eq157 r) rfl
  let h1 := pos h (eq37 r) rfl
  h1 h0.1

theorem seed260 (r : Model) : Yes (asgn r) (seeds 260) :=
  moveClause r 260 (sparseMask 0x1360137) (by decide +kernel) fun h =>
  let h0 := neg h (eq157 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2

theorem seed261 (r : Model) : Yes (asgn r) (seeds 261) :=
  moveClause r 261 (sparseMask 0x4701350138) (by decide +kernel) fun h =>
  let h0 := pos h (eq157 r) rfl
  let h1 := neg h (eq37 r) rfl
  let h2 := neg h (eq156 r) rfl
  h0 ⟨h1,h2⟩

theorem seed262 (r : Model) : Yes (asgn r) (seeds 262) :=
  moveClause r 262 (sparseMask 0x52013b) (by decide +kernel) fun h =>
  let h0 := neg h (eq159 r) rfl
  let h1 := pos h (eq42 r) rfl
  h1 h0.1

theorem seed263 (r : Model) : Yes (asgn r) (seeds 263) :=
  moveClause r 263 (sparseMask 0x13a013b) (by decide +kernel) fun h =>
  let h0 := neg h (eq159 r) rfl
  let h1 := pos h (eq158 r) rfl
  h1 h0.2

theorem seed264 (r : Model) : Yes (asgn r) (seeds 264) :=
  moveClause r 264 (sparseMask 0x510139013c) (by decide +kernel) fun h =>
  let h0 := pos h (eq159 r) rfl
  let h1 := neg h (eq42 r) rfl
  let h2 := neg h (eq158 r) rfl
  h0 ⟨h1,h2⟩

theorem seed265 (r : Model) : Yes (asgn r) (seeds 265) :=
  moveClause r 265 (sparseMask 0x5c013f) (by decide +kernel) fun h =>
  let h0 := neg h (eq161 r) rfl
  let h1 := pos h (eq47 r) rfl
  h1 h0.1

theorem seed266 (r : Model) : Yes (asgn r) (seeds 266) :=
  moveClause r 266 (sparseMask 0x13e013f) (by decide +kernel) fun h =>
  let h0 := neg h (eq161 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2

theorem seed267 (r : Model) : Yes (asgn r) (seeds 267) :=
  moveClause r 267 (sparseMask 0x5b013d0140) (by decide +kernel) fun h =>
  let h0 := pos h (eq161 r) rfl
  let h1 := neg h (eq47 r) rfl
  let h2 := neg h (eq160 r) rfl
  h0 ⟨h1,h2⟩

theorem seed268 (r : Model) : Yes (asgn r) (seeds 268) :=
  moveClause r 268 (sparseMask 0x660143) (by decide +kernel) fun h =>
  let h0 := neg h (eq163 r) rfl
  let h1 := pos h (eq52 r) rfl
  h1 h0.1

theorem seed269 (r : Model) : Yes (asgn r) (seeds 269) :=
  moveClause r 269 (sparseMask 0x1420143) (by decide +kernel) fun h =>
  let h0 := neg h (eq163 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2

theorem seed270 (r : Model) : Yes (asgn r) (seeds 270) :=
  moveClause r 270 (sparseMask 0x6501410144) (by decide +kernel) fun h =>
  let h0 := pos h (eq163 r) rfl
  let h1 := neg h (eq52 r) rfl
  let h2 := neg h (eq162 r) rfl
  h0 ⟨h1,h2⟩

theorem seed271 (r : Model) : Yes (asgn r) (seeds 271) :=
  moveClause r 271 (sparseMask 0x1430145) (by decide +kernel) fun h =>
  let h0 := neg h (eq164 r) rfl
  let h1 := neg h (eq163 r) rfl
  h0.1 h1

theorem seed272 (r : Model) : Yes (asgn r) (seeds 272) :=
  moveClause r 272 (sparseMask 0x13f0145) (by decide +kernel) fun h =>
  let h0 := neg h (eq164 r) rfl
  let h1 := neg h (eq161 r) rfl
  h0.2.1 h1

theorem seed273 (r : Model) : Yes (asgn r) (seeds 273) :=
  moveClause r 273 (sparseMask 0x13b0145) (by decide +kernel) fun h =>
  let h0 := neg h (eq164 r) rfl
  let h1 := neg h (eq159 r) rfl
  h0.2.2.1 h1

theorem seed274 (r : Model) : Yes (asgn r) (seeds 274) :=
  moveClause r 274 (sparseMask 0x1370145) (by decide +kernel) fun h =>
  let h0 := neg h (eq164 r) rfl
  let h1 := neg h (eq157 r) rfl
  h0.2.2.2.1 h1

theorem seed275 (r : Model) : Yes (asgn r) (seeds 275) :=
  moveClause r 275 (sparseMask 0x1330145) (by decide +kernel) fun h =>
  let h0 := neg h (eq164 r) rfl
  let h1 := neg h (eq155 r) rfl
  h0.2.2.2.2 h1

theorem seed276 (r : Model) : Yes (asgn r) (seeds 276) :=
  moveClause r 276 (sparseMask 0x1340138013c014001440146) (by decide +kernel) fun h =>
  let h0 := pos h (eq164 r) rfl
  let h1 := pos h (eq163 r) rfl
  let h2 := pos h (eq161 r) rfl
  let h3 := pos h (eq159 r) rfl
  let h4 := pos h (eq157 r) rfl
  let h5 := pos h (eq155 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed277 (r : Model) : Yes (asgn r) (seeds 277) :=
  moveClause r 277 (sparseMask 0x310146) (by decide +kernel) fun h =>
  let h0 := neg h (eq26 r) rfl
  let h1 := pos h (eq164 r) rfl
  h1 ⟨(fun x : q163 r => r.q.back 0 5 10 h0 x.2 ⟨(swap r 0 10 x.1.2),x.1.1⟩),(fun x : q161 r => r.q.back 0 5 9 h0 x.2 ⟨(swap r 0 9 x.1.2),x.1.1⟩),(fun x : q159 r => r.q.back 0 5 8 h0 x.2 ⟨(swap r 0 8 x.1.2),x.1.1⟩),(fun x : q157 r => r.q.back 0 5 7 h0 x.2 ⟨(swap r 0 7 x.1.2),x.1.1⟩),(fun x : q155 r => r.q.back 0 5 6 h0 x.2 ⟨(swap r 0 6 x.1.2),x.1.1⟩)⟩

theorem seed278 (r : Model) : Yes (asgn r) (seeds 278) :=
  moveClause r 278 0x600000000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq31 r) rfl
  let h1 := pos h (eq30 r) rfl
  h1 ((r.q.sub 0 6 h0))

theorem seed279 (r : Model) : Yes (asgn r) (seeds 279) :=
  moveClause r 279 (sparseMask 0x3b0147) (by decide +kernel) fun h =>
  let h0 := neg h (eq31 r) rfl
  let h1 := neg h (eq165 r) rfl
  r.q.asymm 0 6 h0 h1

theorem seed280 (r : Model) : Yes (asgn r) (seeds 280) :=
  moveClause r 280 (sparseMask 0x80149) (by decide +kernel) fun h =>
  let h0 := neg h (eq166 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.1

theorem seed281 (r : Model) : Yes (asgn r) (seeds 281) :=
  moveClause r 281 (sparseMask 0x14014d) (by decide +kernel) fun h =>
  let h0 := neg h (eq168 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.1

theorem seed282 (r : Model) : Yes (asgn r) (seeds 282) :=
  moveClause r 282 (sparseMask 0x14c014d) (by decide +kernel) fun h =>
  let h0 := neg h (eq168 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2

theorem seed283 (r : Model) : Yes (asgn r) (seeds 283) :=
  moveClause r 283 (sparseMask 0x13014b014e) (by decide +kernel) fun h =>
  let h0 := pos h (eq168 r) rfl
  let h1 := neg h (eq11 r) rfl
  let h2 := neg h (eq167 r) rfl
  h0 ⟨h1,h2⟩

theorem seed284 (r : Model) : Yes (asgn r) (seeds 284) :=
  moveClause r 284 (sparseMask 0x1a0151) (by decide +kernel) fun h =>
  let h0 := neg h (eq170 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.1

theorem seed285 (r : Model) : Yes (asgn r) (seeds 285) :=
  moveClause r 285 (sparseMask 0x1500151) (by decide +kernel) fun h =>
  let h0 := neg h (eq170 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2

theorem seed286 (r : Model) : Yes (asgn r) (seeds 286) :=
  moveClause r 286 (sparseMask 0x19014f0152) (by decide +kernel) fun h =>
  let h0 := pos h (eq170 r) rfl
  let h1 := neg h (eq14 r) rfl
  let h2 := neg h (eq169 r) rfl
  h0 ⟨h1,h2⟩

theorem seed287 (r : Model) : Yes (asgn r) (seeds 287) :=
  moveClause r 287 (sparseMask 0x200155) (by decide +kernel) fun h =>
  let h0 := neg h (eq172 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.1

theorem seed288 (r : Model) : Yes (asgn r) (seeds 288) :=
  moveClause r 288 (sparseMask 0x1540155) (by decide +kernel) fun h =>
  let h0 := neg h (eq172 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2

theorem seed289 (r : Model) : Yes (asgn r) (seeds 289) :=
  moveClause r 289 (sparseMask 0x1f01530156) (by decide +kernel) fun h =>
  let h0 := pos h (eq172 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq171 r) rfl
  h0 ⟨h1,h2⟩

theorem seed290 (r : Model) : Yes (asgn r) (seeds 290) :=
  moveClause r 290 (sparseMask 0x260159) (by decide +kernel) fun h =>
  let h0 := neg h (eq174 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.1

theorem seed291 (r : Model) : Yes (asgn r) (seeds 291) :=
  moveClause r 291 (sparseMask 0x1580159) (by decide +kernel) fun h =>
  let h0 := neg h (eq174 r) rfl
  let h1 := pos h (eq173 r) rfl
  h1 h0.2

theorem seed292 (r : Model) : Yes (asgn r) (seeds 292) :=
  moveClause r 292 (sparseMask 0x250157015a) (by decide +kernel) fun h =>
  let h0 := pos h (eq174 r) rfl
  let h1 := neg h (eq20 r) rfl
  let h2 := neg h (eq173 r) rfl
  h0 ⟨h1,h2⟩

theorem seed293 (r : Model) : Yes (asgn r) (seeds 293) :=
  moveClause r 293 (sparseMask 0x159015b) (by decide +kernel) fun h =>
  let h0 := neg h (eq175 r) rfl
  let h1 := neg h (eq174 r) rfl
  h0.1 h1

theorem seed294 (r : Model) : Yes (asgn r) (seeds 294) :=
  moveClause r 294 (sparseMask 0x155015b) (by decide +kernel) fun h =>
  let h0 := neg h (eq175 r) rfl
  let h1 := neg h (eq172 r) rfl
  h0.2.1 h1

theorem seed295 (r : Model) : Yes (asgn r) (seeds 295) :=
  moveClause r 295 (sparseMask 0x151015b) (by decide +kernel) fun h =>
  let h0 := neg h (eq175 r) rfl
  let h1 := neg h (eq170 r) rfl
  h0.2.2.1 h1

theorem seed296 (r : Model) : Yes (asgn r) (seeds 296) :=
  moveClause r 296 (sparseMask 0x14d015b) (by decide +kernel) fun h =>
  let h0 := neg h (eq175 r) rfl
  let h1 := neg h (eq168 r) rfl
  h0.2.2.2.1 h1

theorem seed297 (r : Model) : Yes (asgn r) (seeds 297) :=
  moveClause r 297 (sparseMask 0x14a014e01520156015a015c) (by decide +kernel) fun h =>
  let h0 := pos h (eq175 r) rfl
  let h1 := pos h (eq174 r) rfl
  let h2 := pos h (eq172 r) rfl
  let h3 := pos h (eq170 r) rfl
  let h4 := pos h (eq168 r) rfl
  let h5 := pos h (eq166 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed298 (r : Model) : Yes (asgn r) (seeds 298) :=
  moveClause r 298 (sparseMask 0x3b015c) (by decide +kernel) fun h =>
  let h0 := neg h (eq31 r) rfl
  let h1 := pos h (eq175 r) rfl
  h1 ⟨(fun x : q174 r => r.q.forward 0 6 10 h0 x.1 (swap r 6 10 x.2)),(fun x : q172 r => r.q.forward 0 6 9 h0 x.1 (swap r 6 9 x.2)),(fun x : q170 r => r.q.forward 0 6 8 h0 x.1 (swap r 6 8 x.2)),(fun x : q168 r => r.q.forward 0 6 7 h0 x.1 (swap r 6 7 x.2)),(fun x : q166 r => r.q.forward 0 6 5 h0 x.1 x.2)⟩

theorem seed299 (r : Model) : Yes (asgn r) (seeds 299) :=
  moveClause r 299 (sparseMask 0x48015f) (by decide +kernel) fun h =>
  let h0 := neg h (eq177 r) rfl
  let h1 := pos h (eq37 r) rfl
  h1 h0.1

theorem seed300 (r : Model) : Yes (asgn r) (seeds 300) :=
  moveClause r 300 (sparseMask 0x15e015f) (by decide +kernel) fun h =>
  let h0 := neg h (eq177 r) rfl
  let h1 := pos h (eq176 r) rfl
  h1 h0.2

theorem seed301 (r : Model) : Yes (asgn r) (seeds 301) :=
  moveClause r 301 (sparseMask 0x47015d0160) (by decide +kernel) fun h =>
  let h0 := pos h (eq177 r) rfl
  let h1 := neg h (eq37 r) rfl
  let h2 := neg h (eq176 r) rfl
  h0 ⟨h1,h2⟩

theorem seed302 (r : Model) : Yes (asgn r) (seeds 302) :=
  moveClause r 302 (sparseMask 0x520163) (by decide +kernel) fun h =>
  let h0 := neg h (eq179 r) rfl
  let h1 := pos h (eq42 r) rfl
  h1 h0.1

theorem seed303 (r : Model) : Yes (asgn r) (seeds 303) :=
  moveClause r 303 (sparseMask 0x1620163) (by decide +kernel) fun h =>
  let h0 := neg h (eq179 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2

theorem seed304 (r : Model) : Yes (asgn r) (seeds 304) :=
  moveClause r 304 (sparseMask 0x5101610164) (by decide +kernel) fun h =>
  let h0 := pos h (eq179 r) rfl
  let h1 := neg h (eq42 r) rfl
  let h2 := neg h (eq178 r) rfl
  h0 ⟨h1,h2⟩

theorem seed305 (r : Model) : Yes (asgn r) (seeds 305) :=
  moveClause r 305 (sparseMask 0x5c0167) (by decide +kernel) fun h =>
  let h0 := neg h (eq181 r) rfl
  let h1 := pos h (eq47 r) rfl
  h1 h0.1

theorem seed306 (r : Model) : Yes (asgn r) (seeds 306) :=
  moveClause r 306 (sparseMask 0x1660167) (by decide +kernel) fun h =>
  let h0 := neg h (eq181 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2

theorem seed307 (r : Model) : Yes (asgn r) (seeds 307) :=
  moveClause r 307 (sparseMask 0x5b01650168) (by decide +kernel) fun h =>
  let h0 := pos h (eq181 r) rfl
  let h1 := neg h (eq47 r) rfl
  let h2 := neg h (eq180 r) rfl
  h0 ⟨h1,h2⟩

theorem seed308 (r : Model) : Yes (asgn r) (seeds 308) :=
  moveClause r 308 (sparseMask 0x66016b) (by decide +kernel) fun h =>
  let h0 := neg h (eq183 r) rfl
  let h1 := pos h (eq52 r) rfl
  h1 h0.1

theorem seed309 (r : Model) : Yes (asgn r) (seeds 309) :=
  moveClause r 309 (sparseMask 0x16a016b) (by decide +kernel) fun h =>
  let h0 := neg h (eq183 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2

theorem seed310 (r : Model) : Yes (asgn r) (seeds 310) :=
  moveClause r 310 (sparseMask 0x650169016c) (by decide +kernel) fun h =>
  let h0 := pos h (eq183 r) rfl
  let h1 := neg h (eq52 r) rfl
  let h2 := neg h (eq182 r) rfl
  h0 ⟨h1,h2⟩

theorem seed311 (r : Model) : Yes (asgn r) (seeds 311) :=
  moveClause r 311 (sparseMask 0x16b016d) (by decide +kernel) fun h =>
  let h0 := neg h (eq184 r) rfl
  let h1 := neg h (eq183 r) rfl
  h0.1 h1

theorem seed312 (r : Model) : Yes (asgn r) (seeds 312) :=
  moveClause r 312 (sparseMask 0x167016d) (by decide +kernel) fun h =>
  let h0 := neg h (eq184 r) rfl
  let h1 := neg h (eq181 r) rfl
  h0.2.1 h1

theorem seed313 (r : Model) : Yes (asgn r) (seeds 313) :=
  moveClause r 313 (sparseMask 0x163016d) (by decide +kernel) fun h =>
  let h0 := neg h (eq184 r) rfl
  let h1 := neg h (eq179 r) rfl
  h0.2.2.1 h1

theorem seed314 (r : Model) : Yes (asgn r) (seeds 314) :=
  moveClause r 314 (sparseMask 0x15f016d) (by decide +kernel) fun h =>
  let h0 := neg h (eq184 r) rfl
  let h1 := neg h (eq177 r) rfl
  h0.2.2.2 h1

theorem seed315 (r : Model) : Yes (asgn r) (seeds 315) :=
  moveClause r 315 (sparseMask 0x16001640168016c016e) (by decide +kernel) fun h =>
  let h0 := pos h (eq184 r) rfl
  let h1 := pos h (eq183 r) rfl
  let h2 := pos h (eq181 r) rfl
  let h3 := pos h (eq179 r) rfl
  let h4 := pos h (eq177 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed316 (r : Model) : Yes (asgn r) (seeds 316) :=
  moveClause r 316 (sparseMask 0x3b016e) (by decide +kernel) fun h =>
  let h0 := neg h (eq31 r) rfl
  let h1 := pos h (eq184 r) rfl
  h1 ⟨(fun x : q183 r => r.q.back 0 6 10 h0 x.2 ⟨(swap r 0 10 x.1.2),x.1.1⟩),(fun x : q181 r => r.q.back 0 6 9 h0 x.2 ⟨(swap r 0 9 x.1.2),x.1.1⟩),(fun x : q179 r => r.q.back 0 6 8 h0 x.2 ⟨(swap r 0 8 x.1.2),x.1.1⟩),(fun x : q177 r => r.q.back 0 6 7 h0 x.2 ⟨(swap r 0 7 x.1.2),x.1.1⟩)⟩

theorem seed317 (r : Model) : Yes (asgn r) (seeds 317) :=
  moveClause r 317 0x180000000000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq36 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 ((r.q.sub 0 7 h0))

theorem seed318 (r : Model) : Yes (asgn r) (seeds 318) :=
  moveClause r 318 (sparseMask 0x45016f) (by decide +kernel) fun h =>
  let h0 := neg h (eq36 r) rfl
  let h1 := neg h (eq185 r) rfl
  r.q.asymm 0 7 h0 h1

theorem seed319 (r : Model) : Yes (asgn r) (seeds 319) :=
  moveClause r 319 (sparseMask 0x80171) (by decide +kernel) fun h =>
  let h0 := neg h (eq186 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.1

theorem seed320 (r : Model) : Yes (asgn r) (seeds 320) :=
  moveClause r 320 (sparseMask 0xe0173) (by decide +kernel) fun h =>
  let h0 := neg h (eq187 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.1

theorem seed321 (r : Model) : Yes (asgn r) (seeds 321) :=
  moveClause r 321 (sparseMask 0x1a0177) (by decide +kernel) fun h =>
  let h0 := neg h (eq189 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.1

theorem seed322 (r : Model) : Yes (asgn r) (seeds 322) :=
  moveClause r 322 (sparseMask 0x1760177) (by decide +kernel) fun h =>
  let h0 := neg h (eq189 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2

theorem seed323 (r : Model) : Yes (asgn r) (seeds 323) :=
  moveClause r 323 (sparseMask 0x1901750178) (by decide +kernel) fun h =>
  let h0 := pos h (eq189 r) rfl
  let h1 := neg h (eq14 r) rfl
  let h2 := neg h (eq188 r) rfl
  h0 ⟨h1,h2⟩

theorem seed324 (r : Model) : Yes (asgn r) (seeds 324) :=
  moveClause r 324 (sparseMask 0x20017b) (by decide +kernel) fun h =>
  let h0 := neg h (eq191 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.1

theorem seed325 (r : Model) : Yes (asgn r) (seeds 325) :=
  moveClause r 325 (sparseMask 0x17a017b) (by decide +kernel) fun h =>
  let h0 := neg h (eq191 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2

theorem seed326 (r : Model) : Yes (asgn r) (seeds 326) :=
  moveClause r 326 (sparseMask 0x1f0179017c) (by decide +kernel) fun h =>
  let h0 := pos h (eq191 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq190 r) rfl
  h0 ⟨h1,h2⟩

theorem seed327 (r : Model) : Yes (asgn r) (seeds 327) :=
  moveClause r 327 (sparseMask 0x26017f) (by decide +kernel) fun h =>
  let h0 := neg h (eq193 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.1

theorem seed328 (r : Model) : Yes (asgn r) (seeds 328) :=
  moveClause r 328 (sparseMask 0x17e017f) (by decide +kernel) fun h =>
  let h0 := neg h (eq193 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2

theorem seed329 (r : Model) : Yes (asgn r) (seeds 329) :=
  moveClause r 329 (sparseMask 0x25017d0180) (by decide +kernel) fun h =>
  let h0 := pos h (eq193 r) rfl
  let h1 := neg h (eq20 r) rfl
  let h2 := neg h (eq192 r) rfl
  h0 ⟨h1,h2⟩

theorem seed330 (r : Model) : Yes (asgn r) (seeds 330) :=
  moveClause r 330 (sparseMask 0x17f0181) (by decide +kernel) fun h =>
  let h0 := neg h (eq194 r) rfl
  let h1 := neg h (eq193 r) rfl
  h0.1 h1

theorem seed331 (r : Model) : Yes (asgn r) (seeds 331) :=
  moveClause r 331 (sparseMask 0x17b0181) (by decide +kernel) fun h =>
  let h0 := neg h (eq194 r) rfl
  let h1 := neg h (eq191 r) rfl
  h0.2.1 h1

theorem seed332 (r : Model) : Yes (asgn r) (seeds 332) :=
  moveClause r 332 (sparseMask 0x1770181) (by decide +kernel) fun h =>
  let h0 := neg h (eq194 r) rfl
  let h1 := neg h (eq189 r) rfl
  h0.2.2.1 h1

theorem seed333 (r : Model) : Yes (asgn r) (seeds 333) :=
  moveClause r 333 (sparseMask 0x17201740178017c01800182) (by decide +kernel) fun h =>
  let h0 := pos h (eq194 r) rfl
  let h1 := pos h (eq193 r) rfl
  let h2 := pos h (eq191 r) rfl
  let h3 := pos h (eq189 r) rfl
  let h4 := pos h (eq187 r) rfl
  let h5 := pos h (eq186 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed334 (r : Model) : Yes (asgn r) (seeds 334) :=
  moveClause r 334 (sparseMask 0x450182) (by decide +kernel) fun h =>
  let h0 := neg h (eq36 r) rfl
  let h1 := pos h (eq194 r) rfl
  h1 ⟨(fun x : q193 r => r.q.forward 0 7 10 h0 x.1 (swap r 7 10 x.2)),(fun x : q191 r => r.q.forward 0 7 9 h0 x.1 (swap r 7 9 x.2)),(fun x : q189 r => r.q.forward 0 7 8 h0 x.1 (swap r 7 8 x.2)),(fun x : q187 r => r.q.forward 0 7 6 h0 x.1 x.2),(fun x : q186 r => r.q.forward 0 7 5 h0 x.1 x.2)⟩

theorem seed335 (r : Model) : Yes (asgn r) (seeds 335) :=
  moveClause r 335 (sparseMask 0x520185) (by decide +kernel) fun h =>
  let h0 := neg h (eq196 r) rfl
  let h1 := pos h (eq42 r) rfl
  h1 h0.1

theorem seed336 (r : Model) : Yes (asgn r) (seeds 336) :=
  moveClause r 336 (sparseMask 0x1840185) (by decide +kernel) fun h =>
  let h0 := neg h (eq196 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2

theorem seed337 (r : Model) : Yes (asgn r) (seeds 337) :=
  moveClause r 337 (sparseMask 0x5101830186) (by decide +kernel) fun h =>
  let h0 := pos h (eq196 r) rfl
  let h1 := neg h (eq42 r) rfl
  let h2 := neg h (eq195 r) rfl
  h0 ⟨h1,h2⟩

theorem seed338 (r : Model) : Yes (asgn r) (seeds 338) :=
  moveClause r 338 (sparseMask 0x5c0189) (by decide +kernel) fun h =>
  let h0 := neg h (eq198 r) rfl
  let h1 := pos h (eq47 r) rfl
  h1 h0.1

theorem seed339 (r : Model) : Yes (asgn r) (seeds 339) :=
  moveClause r 339 (sparseMask 0x1880189) (by decide +kernel) fun h =>
  let h0 := neg h (eq198 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2

theorem seed340 (r : Model) : Yes (asgn r) (seeds 340) :=
  moveClause r 340 (sparseMask 0x5b0187018a) (by decide +kernel) fun h =>
  let h0 := pos h (eq198 r) rfl
  let h1 := neg h (eq47 r) rfl
  let h2 := neg h (eq197 r) rfl
  h0 ⟨h1,h2⟩

theorem seed341 (r : Model) : Yes (asgn r) (seeds 341) :=
  moveClause r 341 (sparseMask 0x66018d) (by decide +kernel) fun h =>
  let h0 := neg h (eq200 r) rfl
  let h1 := pos h (eq52 r) rfl
  h1 h0.1

theorem seed342 (r : Model) : Yes (asgn r) (seeds 342) :=
  moveClause r 342 (sparseMask 0x18c018d) (by decide +kernel) fun h =>
  let h0 := neg h (eq200 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2

theorem seed343 (r : Model) : Yes (asgn r) (seeds 343) :=
  moveClause r 343 (sparseMask 0x65018b018e) (by decide +kernel) fun h =>
  let h0 := pos h (eq200 r) rfl
  let h1 := neg h (eq52 r) rfl
  let h2 := neg h (eq199 r) rfl
  h0 ⟨h1,h2⟩

theorem seed344 (r : Model) : Yes (asgn r) (seeds 344) :=
  moveClause r 344 (sparseMask 0x18d018f) (by decide +kernel) fun h =>
  let h0 := neg h (eq201 r) rfl
  let h1 := neg h (eq200 r) rfl
  h0.1 h1

theorem seed345 (r : Model) : Yes (asgn r) (seeds 345) :=
  moveClause r 345 (sparseMask 0x189018f) (by decide +kernel) fun h =>
  let h0 := neg h (eq201 r) rfl
  let h1 := neg h (eq198 r) rfl
  h0.2.1 h1

theorem seed346 (r : Model) : Yes (asgn r) (seeds 346) :=
  moveClause r 346 (sparseMask 0x185018f) (by decide +kernel) fun h =>
  let h0 := neg h (eq201 r) rfl
  let h1 := neg h (eq196 r) rfl
  h0.2.2 h1

theorem seed347 (r : Model) : Yes (asgn r) (seeds 347) :=
  moveClause r 347 (sparseMask 0x186018a018e0190) (by decide +kernel) fun h =>
  let h0 := pos h (eq201 r) rfl
  let h1 := pos h (eq200 r) rfl
  let h2 := pos h (eq198 r) rfl
  let h3 := pos h (eq196 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed348 (r : Model) : Yes (asgn r) (seeds 348) :=
  moveClause r 348 (sparseMask 0x450190) (by decide +kernel) fun h =>
  let h0 := neg h (eq36 r) rfl
  let h1 := pos h (eq201 r) rfl
  h1 ⟨(fun x : q200 r => r.q.back 0 7 10 h0 x.2 ⟨(swap r 0 10 x.1.2),x.1.1⟩),(fun x : q198 r => r.q.back 0 7 9 h0 x.2 ⟨(swap r 0 9 x.1.2),x.1.1⟩),(fun x : q196 r => r.q.back 0 7 8 h0 x.2 ⟨(swap r 0 8 x.1.2),x.1.1⟩)⟩

theorem seed349 (r : Model) : Yes (asgn r) (seeds 349) :=
  moveClause r 349 0x60000000000000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq41 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 ((r.q.sub 0 8 h0))

theorem seed350 (r : Model) : Yes (asgn r) (seeds 350) :=
  moveClause r 350 (sparseMask 0x4f0191) (by decide +kernel) fun h =>
  let h0 := neg h (eq41 r) rfl
  let h1 := neg h (eq202 r) rfl
  r.q.asymm 0 8 h0 h1

theorem seed351 (r : Model) : Yes (asgn r) (seeds 351) :=
  moveClause r 351 (sparseMask 0x80193) (by decide +kernel) fun h =>
  let h0 := neg h (eq203 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.1

theorem seed352 (r : Model) : Yes (asgn r) (seeds 352) :=
  moveClause r 352 (sparseMask 0xe0195) (by decide +kernel) fun h =>
  let h0 := neg h (eq204 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.1

theorem seed353 (r : Model) : Yes (asgn r) (seeds 353) :=
  moveClause r 353 (sparseMask 0x140197) (by decide +kernel) fun h =>
  let h0 := neg h (eq205 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.1

theorem seed354 (r : Model) : Yes (asgn r) (seeds 354) :=
  moveClause r 354 (sparseMask 0x20019b) (by decide +kernel) fun h =>
  let h0 := neg h (eq207 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.1

theorem seed355 (r : Model) : Yes (asgn r) (seeds 355) :=
  moveClause r 355 (sparseMask 0x19a019b) (by decide +kernel) fun h =>
  let h0 := neg h (eq207 r) rfl
  let h1 := pos h (eq206 r) rfl
  h1 h0.2

theorem seed356 (r : Model) : Yes (asgn r) (seeds 356) :=
  moveClause r 356 (sparseMask 0x1f0199019c) (by decide +kernel) fun h =>
  let h0 := pos h (eq207 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq206 r) rfl
  h0 ⟨h1,h2⟩

theorem seed357 (r : Model) : Yes (asgn r) (seeds 357) :=
  moveClause r 357 (sparseMask 0x26019f) (by decide +kernel) fun h =>
  let h0 := neg h (eq209 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.1

theorem seed358 (r : Model) : Yes (asgn r) (seeds 358) :=
  moveClause r 358 (sparseMask 0x19e019f) (by decide +kernel) fun h =>
  let h0 := neg h (eq209 r) rfl
  let h1 := pos h (eq208 r) rfl
  h1 h0.2

theorem seed359 (r : Model) : Yes (asgn r) (seeds 359) :=
  moveClause r 359 (sparseMask 0x25019d01a0) (by decide +kernel) fun h =>
  let h0 := pos h (eq209 r) rfl
  let h1 := neg h (eq20 r) rfl
  let h2 := neg h (eq208 r) rfl
  h0 ⟨h1,h2⟩

end ElevenFiveSAT
