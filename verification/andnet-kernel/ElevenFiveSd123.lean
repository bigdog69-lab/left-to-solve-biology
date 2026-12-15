import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed22140 (r : Model) : Yes (asgn r) (seeds 22140) :=
  moveClause r 22140 (sparseMask 0xc7309d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6522 r) rfl
  let h1 := neg h (eq101 r) rfl
  h0.2.2.2.2 h1

theorem seed22141 (r : Model) : Yes (asgn r) (seeds 22141) :=
  moveClause r 22141 (sparseMask 0xc800cc00d000d800dc309e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6522 r) rfl
  let h1 := pos h (eq111 r) rfl
  let h2 := pos h (eq109 r) rfl
  let h3 := pos h (eq105 r) rfl
  let h4 := pos h (eq103 r) rfl
  let h5 := pos h (eq101 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22142 (r : Model) : Yes (asgn r) (seeds 22142) :=
  moveClause r 22142 (sparseMask 0x1e201e801ee01f4020030a0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6523 r) rfl
  let h1 := pos h (eq257 r) rfl
  let h2 := pos h (eq251 r) rfl
  let h3 := pos h (eq248 r) rfl
  let h4 := pos h (eq245 r) rfl
  let h5 := pos h (eq242 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22143 (r : Model) : Yes (asgn r) (seeds 22143) :=
  moveClause r 22143 (sparseMask 0x2f602fc03020308031430a2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6524 r) rfl
  let h1 := pos h (eq395 r) rfl
  let h2 := pos h (eq389 r) rfl
  let h3 := pos h (eq386 r) rfl
  let h4 := pos h (eq383 r) rfl
  let h5 := pos h (eq380 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22144 (r : Model) : Yes (asgn r) (seeds 22144) :=
  moveClause r 22144 (sparseMask 0x404040a04100416042230a4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6525 r) rfl
  let h1 := pos h (eq530 r) rfl
  let h2 := pos h (eq524 r) rfl
  let h3 := pos h (eq521 r) rfl
  let h4 := pos h (eq518 r) rfl
  let h5 := pos h (eq515 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22145 (r : Model) : Yes (asgn r) (seeds 22145) :=
  moveClause r 22145 (sparseMask 0x360040004a0054006830a6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6526 r) rfl
  let h1 := pos h (eq53 r) rfl
  let h2 := pos h (eq43 r) rfl
  let h3 := pos h (eq38 r) rfl
  let h4 := pos h (eq33 r) rfl
  let h5 := pos h (eq28 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22146 (r : Model) : Yes (asgn r) (seeds 22146) :=
  moveClause r 22146 (sparseMask 0x8e00920096009a00a230a8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6527 r) rfl
  let h1 := pos h (eq82 r) rfl
  let h2 := pos h (eq78 r) rfl
  let h3 := pos h (eq76 r) rfl
  let h4 := pos h (eq74 r) rfl
  let h5 := pos h (eq72 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22147 (r : Model) : Yes (asgn r) (seeds 22147) :=
  moveClause r 22147 (sparseMask 0xc800cc00d000d400dc30aa) (by decide +kernel) fun h =>
  let h0 := pos h (eq6528 r) rfl
  let h1 := pos h (eq111 r) rfl
  let h2 := pos h (eq107 r) rfl
  let h3 := pos h (eq105 r) rfl
  let h4 := pos h (eq103 r) rfl
  let h5 := pos h (eq101 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22148 (r : Model) : Yes (asgn r) (seeds 22148) :=
  moveClause r 22148 (sparseMask 0x1e201e801ee01f401fa30ac) (by decide +kernel) fun h =>
  let h0 := pos h (eq6529 r) rfl
  let h1 := pos h (eq254 r) rfl
  let h2 := pos h (eq251 r) rfl
  let h3 := pos h (eq248 r) rfl
  let h4 := pos h (eq245 r) rfl
  let h5 := pos h (eq242 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22149 (r : Model) : Yes (asgn r) (seeds 22149) :=
  moveClause r 22149 (sparseMask 0x2f602fc03020308030e30ae) (by decide +kernel) fun h =>
  let h0 := pos h (eq6530 r) rfl
  let h1 := pos h (eq392 r) rfl
  let h2 := pos h (eq389 r) rfl
  let h3 := pos h (eq386 r) rfl
  let h4 := pos h (eq383 r) rfl
  let h5 := pos h (eq380 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22150 (r : Model) : Yes (asgn r) (seeds 22150) :=
  moveClause r 22150 (sparseMask 0x404040a04100416041c30b0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6531 r) rfl
  let h1 := pos h (eq527 r) rfl
  let h2 := pos h (eq524 r) rfl
  let h3 := pos h (eq521 r) rfl
  let h4 := pos h (eq518 r) rfl
  let h5 := pos h (eq515 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22151 (r : Model) : Yes (asgn r) (seeds 22151) :=
  moveClause r 22151 (sparseMask 0x360040004a0054005e30b2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6532 r) rfl
  let h1 := pos h (eq48 r) rfl
  let h2 := pos h (eq43 r) rfl
  let h3 := pos h (eq38 r) rfl
  let h4 := pos h (eq33 r) rfl
  let h5 := pos h (eq28 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22152 (r : Model) : Yes (asgn r) (seeds 22152) :=
  moveClause r 22152 (sparseMask 0x9d30b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6533 r) rfl
  let h1 := neg h (eq80 r) rfl
  h0.1 h1

theorem seed22153 (r : Model) : Yes (asgn r) (seeds 22153) :=
  moveClause r 22153 (sparseMask 0x9930b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6533 r) rfl
  let h1 := neg h (eq78 r) rfl
  h0.2.1 h1

theorem seed22154 (r : Model) : Yes (asgn r) (seeds 22154) :=
  moveClause r 22154 (sparseMask 0x8e00920096009a009e30b4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6533 r) rfl
  let h1 := pos h (eq80 r) rfl
  let h2 := pos h (eq78 r) rfl
  let h3 := pos h (eq76 r) rfl
  let h4 := pos h (eq74 r) rfl
  let h5 := pos h (eq72 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22155 (r : Model) : Yes (asgn r) (seeds 22155) :=
  moveClause r 22155 (sparseMask 0xc730b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6534 r) rfl
  let h1 := neg h (eq101 r) rfl
  h0.2.2.2.2 h1

theorem seed22156 (r : Model) : Yes (asgn r) (seeds 22156) :=
  moveClause r 22156 (sparseMask 0xc800cc00d000d400d830b6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6534 r) rfl
  let h1 := pos h (eq109 r) rfl
  let h2 := pos h (eq107 r) rfl
  let h3 := pos h (eq105 r) rfl
  let h4 := pos h (eq103 r) rfl
  let h5 := pos h (eq101 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22157 (r : Model) : Yes (asgn r) (seeds 22157) :=
  moveClause r 22157 (sparseMask 0x5120518051e0524052a30b8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6535 r) rfl
  let h1 := pos h (eq662 r) rfl
  let h2 := pos h (eq659 r) rfl
  let h3 := pos h (eq656 r) rfl
  let h4 := pos h (eq653 r) rfl
  let h5 := pos h (eq650 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22158 (r : Model) : Yes (asgn r) (seeds 22158) :=
  moveClause r 22158 (sparseMask 0x106010a010e0112011630ba) (by decide +kernel) fun h =>
  let h0 := pos h (eq6536 r) rfl
  let h1 := pos h (eq140 r) rfl
  let h2 := pos h (eq138 r) rfl
  let h3 := pos h (eq136 r) rfl
  let h4 := pos h (eq134 r) rfl
  let h5 := pos h (eq132 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22160 (r : Model) : Yes (asgn r) (seeds 22160) :=
  moveClause r 22160 (sparseMask 0x50c0518051e0524052a30bc) (by decide +kernel) fun h =>
  let h0 := pos h (eq6537 r) rfl
  let h1 := pos h (eq662 r) rfl
  let h2 := pos h (eq659 r) rfl
  let h3 := pos h (eq656 r) rfl
  let h4 := pos h (eq653 r) rfl
  let h5 := pos h (eq647 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22161 (r : Model) : Yes (asgn r) (seeds 22161) :=
  moveClause r 22161 (sparseMask 0x102010a010e0112011630be) (by decide +kernel) fun h =>
  let h0 := pos h (eq6538 r) rfl
  let h1 := pos h (eq140 r) rfl
  let h2 := pos h (eq138 r) rfl
  let h3 := pos h (eq136 r) rfl
  let h4 := pos h (eq134 r) rfl
  let h5 := pos h (eq130 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22162 (r : Model) : Yes (asgn r) (seeds 22162) :=
  moveClause r 22162 (sparseMask 0x52930bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6539 r) rfl
  let h1 := neg h (eq662 r) rfl
  h0.1 h1

theorem seed22163 (r : Model) : Yes (asgn r) (seeds 22163) :=
  moveClause r 22163 (sparseMask 0x50c0512051e0524052a30c0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6539 r) rfl
  let h1 := pos h (eq662 r) rfl
  let h2 := pos h (eq659 r) rfl
  let h3 := pos h (eq656 r) rfl
  let h4 := pos h (eq650 r) rfl
  let h5 := pos h (eq647 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22164 (r : Model) : Yes (asgn r) (seeds 22164) :=
  moveClause r 22164 (sparseMask 0x1020106010e0112011630c2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6540 r) rfl
  let h1 := pos h (eq140 r) rfl
  let h2 := pos h (eq138 r) rfl
  let h3 := pos h (eq136 r) rfl
  let h4 := pos h (eq132 r) rfl
  let h5 := pos h (eq130 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22165 (r : Model) : Yes (asgn r) (seeds 22165) :=
  moveClause r 22165 (sparseMask 0x50c051205180524052a30c4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6541 r) rfl
  let h1 := pos h (eq662 r) rfl
  let h2 := pos h (eq659 r) rfl
  let h3 := pos h (eq653 r) rfl
  let h4 := pos h (eq650 r) rfl
  let h5 := pos h (eq647 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22166 (r : Model) : Yes (asgn r) (seeds 22166) :=
  moveClause r 22166 (sparseMask 0x1020106010a0112011630c6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6542 r) rfl
  let h1 := pos h (eq140 r) rfl
  let h2 := pos h (eq138 r) rfl
  let h3 := pos h (eq134 r) rfl
  let h4 := pos h (eq132 r) rfl
  let h5 := pos h (eq130 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22167 (r : Model) : Yes (asgn r) (seeds 22167) :=
  moveClause r 22167 (sparseMask 0x50c05120518051e052a30c8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6543 r) rfl
  let h1 := pos h (eq662 r) rfl
  let h2 := pos h (eq656 r) rfl
  let h3 := pos h (eq653 r) rfl
  let h4 := pos h (eq650 r) rfl
  let h5 := pos h (eq647 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22168 (r : Model) : Yes (asgn r) (seeds 22168) :=
  moveClause r 22168 (sparseMask 0x10930c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq6544 r) rfl
  let h1 := neg h (eq134 r) rfl
  h0.2.2.1 h1

theorem seed22169 (r : Model) : Yes (asgn r) (seeds 22169) :=
  moveClause r 22169 (sparseMask 0x10530c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq6544 r) rfl
  let h1 := neg h (eq132 r) rfl
  h0.2.2.2.1 h1

theorem seed22170 (r : Model) : Yes (asgn r) (seeds 22170) :=
  moveClause r 22170 (sparseMask 0x10130c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq6544 r) rfl
  let h1 := neg h (eq130 r) rfl
  h0.2.2.2.2 h1

theorem seed22171 (r : Model) : Yes (asgn r) (seeds 22171) :=
  moveClause r 22171 (sparseMask 0x1020106010a010e011630ca) (by decide +kernel) fun h =>
  let h0 := pos h (eq6544 r) rfl
  let h1 := pos h (eq140 r) rfl
  let h2 := pos h (eq136 r) rfl
  let h3 := pos h (eq134 r) rfl
  let h4 := pos h (eq132 r) rfl
  let h5 := pos h (eq130 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22173 (r : Model) : Yes (asgn r) (seeds 22173) :=
  moveClause r 22173 (sparseMask 0x50c05120518051e052430cc) (by decide +kernel) fun h =>
  let h0 := pos h (eq6545 r) rfl
  let h1 := pos h (eq659 r) rfl
  let h2 := pos h (eq656 r) rfl
  let h3 := pos h (eq653 r) rfl
  let h4 := pos h (eq650 r) rfl
  let h5 := pos h (eq647 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22174 (r : Model) : Yes (asgn r) (seeds 22174) :=
  moveClause r 22174 (sparseMask 0x10130cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq6546 r) rfl
  let h1 := neg h (eq130 r) rfl
  h0.2.2.2.2 h1

theorem seed22175 (r : Model) : Yes (asgn r) (seeds 22175) :=
  moveClause r 22175 (sparseMask 0x1020106010a010e011230ce) (by decide +kernel) fun h =>
  let h0 := pos h (eq6546 r) rfl
  let h1 := pos h (eq138 r) rfl
  let h2 := pos h (eq136 r) rfl
  let h3 := pos h (eq134 r) rfl
  let h4 := pos h (eq132 r) rfl
  let h5 := pos h (eq130 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22176 (r : Model) : Yes (asgn r) (seeds 22176) :=
  moveClause r 22176 (sparseMask 0x43930cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6547 r) rfl
  let h1 := neg h (eq542 r) rfl
  h0.2.2.1 h1

theorem seed22177 (r : Model) : Yes (asgn r) (seeds 22177) :=
  moveClause r 22177 (sparseMask 0x43730cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6547 r) rfl
  let h1 := neg h (eq541 r) rfl
  h0.2.2.2.1 h1

theorem seed22178 (r : Model) : Yes (asgn r) (seeds 22178) :=
  moveClause r 22178 (sparseMask 0x43530cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6547 r) rfl
  let h1 := neg h (eq540 r) rfl
  h0.2.2.2.2 h1

theorem seed22179 (r : Model) : Yes (asgn r) (seeds 22179) :=
  moveClause r 22179 (sparseMask 0x4360438043a043c043e30d0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6547 r) rfl
  let h1 := pos h (eq544 r) rfl
  let h2 := pos h (eq543 r) rfl
  let h3 := pos h (eq542 r) rfl
  let h4 := pos h (eq541 r) rfl
  let h5 := pos h (eq540 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22180 (r : Model) : Yes (asgn r) (seeds 22180) :=
  moveClause r 22180 (sparseMask 0x452045404560458045a30d2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6548 r) rfl
  let h1 := pos h (eq558 r) rfl
  let h2 := pos h (eq557 r) rfl
  let h3 := pos h (eq556 r) rfl
  let h4 := pos h (eq555 r) rfl
  let h5 := pos h (eq554 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22181 (r : Model) : Yes (asgn r) (seeds 22181) :=
  moveClause r 22181 (sparseMask 0x23c023e02400242024430d4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6549 r) rfl
  let h1 := pos h (eq291 r) rfl
  let h2 := pos h (eq290 r) rfl
  let h3 := pos h (eq289 r) rfl
  let h4 := pos h (eq288 r) rfl
  let h5 := pos h (eq287 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22182 (r : Model) : Yes (asgn r) (seeds 22182) :=
  moveClause r 22182 (sparseMask 0x34b30d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq6550 r) rfl
  let h1 := neg h (eq423 r) rfl
  h0.2.2.2.1 h1

theorem seed22183 (r : Model) : Yes (asgn r) (seeds 22183) :=
  moveClause r 22183 (sparseMask 0x34a034c034e0350035230d6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6550 r) rfl
  let h1 := pos h (eq426 r) rfl
  let h2 := pos h (eq425 r) rfl
  let h3 := pos h (eq424 r) rfl
  let h4 := pos h (eq423 r) rfl
  let h5 := pos h (eq422 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22184 (r : Model) : Yes (asgn r) (seeds 22184) :=
  moveClause r 22184 (sparseMask 0x53e054005420544054630d8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6551 r) rfl
  let h1 := pos h (eq676 r) rfl
  let h2 := pos h (eq675 r) rfl
  let h3 := pos h (eq674 r) rfl
  let h4 := pos h (eq673 r) rfl
  let h5 := pos h (eq672 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22185 (r : Model) : Yes (asgn r) (seeds 22185) :=
  moveClause r 22185 (sparseMask 0x55a055c055e0560056230da) (by decide +kernel) fun h =>
  let h0 := pos h (eq6552 r) rfl
  let h1 := pos h (eq690 r) rfl
  let h2 := pos h (eq689 r) rfl
  let h3 := pos h (eq688 r) rfl
  let h4 := pos h (eq687 r) rfl
  let h5 := pos h (eq686 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22186 (r : Model) : Yes (asgn r) (seeds 22186) :=
  moveClause r 22186 (sparseMask 0x25f30db) (by decide +kernel) fun h =>
  let h0 := neg h (eq6553 r) rfl
  let h1 := neg h (eq305 r) rfl
  h0.2.2.2.1 h1

theorem seed22187 (r : Model) : Yes (asgn r) (seeds 22187) :=
  moveClause r 22187 (sparseMask 0x25e026002620264026630dc) (by decide +kernel) fun h =>
  let h0 := pos h (eq6553 r) rfl
  let h1 := pos h (eq308 r) rfl
  let h2 := pos h (eq307 r) rfl
  let h3 := pos h (eq306 r) rfl
  let h4 := pos h (eq305 r) rfl
  let h5 := pos h (eq304 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22188 (r : Model) : Yes (asgn r) (seeds 22188) :=
  moveClause r 22188 (sparseMask 0x36d30dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq6554 r) rfl
  let h1 := neg h (eq440 r) rfl
  h0.2.2.2.1 h1

theorem seed22189 (r : Model) : Yes (asgn r) (seeds 22189) :=
  moveClause r 22189 (sparseMask 0x36c036e03700372037430de) (by decide +kernel) fun h =>
  let h0 := pos h (eq6554 r) rfl
  let h1 := pos h (eq443 r) rfl
  let h2 := pos h (eq442 r) rfl
  let h3 := pos h (eq441 r) rfl
  let h4 := pos h (eq440 r) rfl
  let h5 := pos h (eq439 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22190 (r : Model) : Yes (asgn r) (seeds 22190) :=
  moveClause r 22190 (sparseMask 0x6120618061e062430e0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6555 r) rfl
  let h1 := pos h (eq787 r) rfl
  let h2 := pos h (eq784 r) rfl
  let h3 := pos h (eq781 r) rfl
  let h4 := pos h (eq778 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22191 (r : Model) : Yes (asgn r) (seeds 22191) :=
  moveClause r 22191 (sparseMask 0x6f006f606fc070230e2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6556 r) rfl
  let h1 := pos h (eq898 r) rfl
  let h2 := pos h (eq895 r) rfl
  let h3 := pos h (eq892 r) rfl
  let h4 := pos h (eq889 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22192 (r : Model) : Yes (asgn r) (seeds 22192) :=
  moveClause r 22192 (sparseMask 0x71207140716071830e4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6557 r) rfl
  let h1 := pos h (eq909 r) rfl
  let h2 := pos h (eq908 r) rfl
  let h3 := pos h (eq907 r) rfl
  let h4 := pos h (eq906 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22193 (r : Model) : Yes (asgn r) (seeds 22193) :=
  moveClause r 22193 (sparseMask 0x728072a072c072e30e6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6558 r) rfl
  let h1 := pos h (eq920 r) rfl
  let h2 := pos h (eq919 r) rfl
  let h3 := pos h (eq918 r) rfl
  let h4 := pos h (eq917 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22194 (r : Model) : Yes (asgn r) (seeds 22194) :=
  moveClause r 22194 (sparseMask 0x138013c0140014430e8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6559 r) rfl
  let h1 := pos h (eq163 r) rfl
  let h2 := pos h (eq161 r) rfl
  let h3 := pos h (eq159 r) rfl
  let h4 := pos h (eq157 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22196 (r : Model) : Yes (asgn r) (seeds 22196) :=
  moveClause r 22196 (sparseMask 0x62330e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq6560 r) rfl
  let h1 := neg h (eq787 r) rfl
  h0.1 h1

theorem seed22197 (r : Model) : Yes (asgn r) (seeds 22197) :=
  moveClause r 22197 (sparseMask 0x60c0618061e062430ea) (by decide +kernel) fun h =>
  let h0 := pos h (eq6560 r) rfl
  let h1 := pos h (eq787 r) rfl
  let h2 := pos h (eq784 r) rfl
  let h3 := pos h (eq781 r) rfl
  let h4 := pos h (eq775 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22198 (r : Model) : Yes (asgn r) (seeds 22198) :=
  moveClause r 22198 (sparseMask 0x7c930eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6561 r) rfl
  let h1 := neg h (eq998 r) rfl
  h0.1 h1

theorem seed22199 (r : Model) : Yes (asgn r) (seeds 22199) :=
  moveClause r 22199 (sparseMask 0x7c330eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6561 r) rfl
  let h1 := neg h (eq995 r) rfl
  h0.2.1 h1

theorem seed22200 (r : Model) : Yes (asgn r) (seeds 22200) :=
  moveClause r 22200 (sparseMask 0x7b807be07c407ca30ec) (by decide +kernel) fun h =>
  let h0 := pos h (eq6561 r) rfl
  let h1 := pos h (eq998 r) rfl
  let h2 := pos h (eq995 r) rfl
  let h3 := pos h (eq992 r) rfl
  let h4 := pos h (eq989 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22201 (r : Model) : Yes (asgn r) (seeds 22201) :=
  moveClause r 22201 (sparseMask 0x7d807da07dc07de30ee) (by decide +kernel) fun h =>
  let h0 := pos h (eq6562 r) rfl
  let h1 := pos h (eq1008 r) rfl
  let h2 := pos h (eq1007 r) rfl
  let h3 := pos h (eq1006 r) rfl
  let h4 := pos h (eq1005 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22202 (r : Model) : Yes (asgn r) (seeds 22202) :=
  moveClause r 22202 (sparseMask 0x7ec07ee07f007f230f0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6563 r) rfl
  let h1 := pos h (eq1018 r) rfl
  let h2 := pos h (eq1017 r) rfl
  let h3 := pos h (eq1016 r) rfl
  let h4 := pos h (eq1015 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22203 (r : Model) : Yes (asgn r) (seeds 22203) :=
  moveClause r 22203 (sparseMask 0x134013c0140014430f2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6564 r) rfl
  let h1 := pos h (eq163 r) rfl
  let h2 := pos h (eq161 r) rfl
  let h3 := pos h (eq159 r) rfl
  let h4 := pos h (eq155 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22205 (r : Model) : Yes (asgn r) (seeds 22205) :=
  moveClause r 22205 (sparseMask 0x60c0612061e062430f4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6565 r) rfl
  let h1 := pos h (eq787 r) rfl
  let h2 := pos h (eq784 r) rfl
  let h3 := pos h (eq778 r) rfl
  let h4 := pos h (eq775 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22206 (r : Model) : Yes (asgn r) (seeds 22206) :=
  moveClause r 22206 (sparseMask 0x86c08700876087c30f6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6566 r) rfl
  let h1 := pos h (eq1087 r) rfl
  let h2 := pos h (eq1084 r) rfl
  let h3 := pos h (eq1081 r) rfl
  let h4 := pos h (eq1079 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22207 (r : Model) : Yes (asgn r) (seeds 22207) :=
  moveClause r 22207 (sparseMask 0x888088a088c088e30f8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6567 r) rfl
  let h1 := pos h (eq1096 r) rfl
  let h2 := pos h (eq1095 r) rfl
  let h3 := pos h (eq1094 r) rfl
  let h4 := pos h (eq1093 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22208 (r : Model) : Yes (asgn r) (seeds 22208) :=
  moveClause r 22208 (sparseMask 0x89a089c089e08a030fa) (by decide +kernel) fun h =>
  let h0 := pos h (eq6568 r) rfl
  let h1 := pos h (eq1105 r) rfl
  let h2 := pos h (eq1104 r) rfl
  let h3 := pos h (eq1103 r) rfl
  let h4 := pos h (eq1102 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22209 (r : Model) : Yes (asgn r) (seeds 22209) :=
  moveClause r 22209 (sparseMask 0x13401380140014430fc) (by decide +kernel) fun h =>
  let h0 := pos h (eq6569 r) rfl
  let h1 := pos h (eq163 r) rfl
  let h2 := pos h (eq161 r) rfl
  let h3 := pos h (eq157 r) rfl
  let h4 := pos h (eq155 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22211 (r : Model) : Yes (asgn r) (seeds 22211) :=
  moveClause r 22211 (sparseMask 0x60c06120618062430fe) (by decide +kernel) fun h =>
  let h0 := pos h (eq6570 r) rfl
  let h1 := pos h (eq787 r) rfl
  let h2 := pos h (eq781 r) rfl
  let h3 := pos h (eq778 r) rfl
  let h4 := pos h (eq775 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22212 (r : Model) : Yes (asgn r) (seeds 22212) :=
  moveClause r 22212 (sparseMask 0x9040908090c09123100) (by decide +kernel) fun h =>
  let h0 := pos h (eq6571 r) rfl
  let h1 := pos h (eq1162 r) rfl
  let h2 := pos h (eq1159 r) rfl
  let h3 := pos h (eq1157 r) rfl
  let h4 := pos h (eq1155 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22213 (r : Model) : Yes (asgn r) (seeds 22213) :=
  moveClause r 22213 (sparseMask 0x91a091c091e09203102) (by decide +kernel) fun h =>
  let h0 := pos h (eq6572 r) rfl
  let h1 := pos h (eq1169 r) rfl
  let h2 := pos h (eq1168 r) rfl
  let h3 := pos h (eq1167 r) rfl
  let h4 := pos h (eq1166 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22214 (r : Model) : Yes (asgn r) (seeds 22214) :=
  moveClause r 22214 (sparseMask 0x92b3103) (by decide +kernel) fun h =>
  let h0 := neg h (eq6573 r) rfl
  let h1 := neg h (eq1175 r) rfl
  h0.2.1 h1

theorem seed22215 (r : Model) : Yes (asgn r) (seeds 22215) :=
  moveClause r 22215 (sparseMask 0x9293103) (by decide +kernel) fun h =>
  let h0 := neg h (eq6573 r) rfl
  let h1 := neg h (eq1174 r) rfl
  h0.2.2.1 h1

theorem seed22216 (r : Model) : Yes (asgn r) (seeds 22216) :=
  moveClause r 22216 (sparseMask 0x9273103) (by decide +kernel) fun h =>
  let h0 := neg h (eq6573 r) rfl
  let h1 := neg h (eq1173 r) rfl
  h0.2.2.2 h1

theorem seed22217 (r : Model) : Yes (asgn r) (seeds 22217) :=
  moveClause r 22217 (sparseMask 0x928092a092c092e3104) (by decide +kernel) fun h =>
  let h0 := pos h (eq6573 r) rfl
  let h1 := pos h (eq1176 r) rfl
  let h2 := pos h (eq1175 r) rfl
  let h3 := pos h (eq1174 r) rfl
  let h4 := pos h (eq1173 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22218 (r : Model) : Yes (asgn r) (seeds 22218) :=
  moveClause r 22218 (sparseMask 0x1340138013c01443106) (by decide +kernel) fun h =>
  let h0 := pos h (eq6574 r) rfl
  let h1 := pos h (eq163 r) rfl
  let h2 := pos h (eq159 r) rfl
  let h3 := pos h (eq157 r) rfl
  let h4 := pos h (eq155 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22219 (r : Model) : Yes (asgn r) (seeds 22219) :=
  moveClause r 22219 (sparseMask 0x60c06120618061e3108) (by decide +kernel) fun h =>
  let h0 := pos h (eq6575 r) rfl
  let h1 := pos h (eq784 r) rfl
  let h2 := pos h (eq781 r) rfl
  let h3 := pos h (eq778 r) rfl
  let h4 := pos h (eq775 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22220 (r : Model) : Yes (asgn r) (seeds 22220) :=
  moveClause r 22220 (sparseMask 0x978097c09800984310a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6576 r) rfl
  let h1 := pos h (eq1219 r) rfl
  let h2 := pos h (eq1217 r) rfl
  let h3 := pos h (eq1215 r) rfl
  let h4 := pos h (eq1213 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22221 (r : Model) : Yes (asgn r) (seeds 22221) :=
  moveClause r 22221 (sparseMask 0x98a098c098e0990310c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6577 r) rfl
  let h1 := pos h (eq1225 r) rfl
  let h2 := pos h (eq1224 r) rfl
  let h3 := pos h (eq1223 r) rfl
  let h4 := pos h (eq1222 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22222 (r : Model) : Yes (asgn r) (seeds 22222) :=
  moveClause r 22222 (sparseMask 0x99b310d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6578 r) rfl
  let h1 := neg h (eq1231 r) rfl
  h0.1 h1

theorem seed22223 (r : Model) : Yes (asgn r) (seeds 22223) :=
  moveClause r 22223 (sparseMask 0x999310d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6578 r) rfl
  let h1 := neg h (eq1230 r) rfl
  h0.2.1 h1

theorem seed22224 (r : Model) : Yes (asgn r) (seeds 22224) :=
  moveClause r 22224 (sparseMask 0x9960998099a099c310e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6578 r) rfl
  let h1 := pos h (eq1231 r) rfl
  let h2 := pos h (eq1230 r) rfl
  let h3 := pos h (eq1229 r) rfl
  let h4 := pos h (eq1228 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22225 (r : Model) : Yes (asgn r) (seeds 22225) :=
  moveClause r 22225 (sparseMask 0x1340138013c01403110) (by decide +kernel) fun h =>
  let h0 := pos h (eq6579 r) rfl
  let h1 := pos h (eq161 r) rfl
  let h2 := pos h (eq159 r) rfl
  let h3 := pos h (eq157 r) rfl
  let h4 := pos h (eq155 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22226 (r : Model) : Yes (asgn r) (seeds 22226) :=
  moveClause r 22226 (sparseMask 0x43d3111) (by decide +kernel) fun h =>
  let h0 := neg h (eq6580 r) rfl
  let h1 := neg h (eq544 r) rfl
  h0.1 h1

theorem seed22227 (r : Model) : Yes (asgn r) (seeds 22227) :=
  moveClause r 22227 (sparseMask 0x43b3111) (by decide +kernel) fun h =>
  let h0 := neg h (eq6580 r) rfl
  let h1 := neg h (eq543 r) rfl
  h0.2.1 h1

theorem seed22228 (r : Model) : Yes (asgn r) (seeds 22228) :=
  moveClause r 22228 (sparseMask 0x4393111) (by decide +kernel) fun h =>
  let h0 := neg h (eq6580 r) rfl
  let h1 := neg h (eq542 r) rfl
  h0.2.2.1 h1

theorem seed22229 (r : Model) : Yes (asgn r) (seeds 22229) :=
  moveClause r 22229 (sparseMask 0x4340438043a043c043e3112) (by decide +kernel) fun h =>
  let h0 := pos h (eq6580 r) rfl
  let h1 := pos h (eq544 r) rfl
  let h2 := pos h (eq543 r) rfl
  let h3 := pos h (eq542 r) rfl
  let h4 := pos h (eq541 r) rfl
  let h5 := pos h (eq539 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22230 (r : Model) : Yes (asgn r) (seeds 22230) :=
  moveClause r 22230 (sparseMask 0x4593113) (by decide +kernel) fun h =>
  let h0 := neg h (eq6581 r) rfl
  let h1 := neg h (eq558 r) rfl
  h0.1 h1

theorem seed22231 (r : Model) : Yes (asgn r) (seeds 22231) :=
  moveClause r 22231 (sparseMask 0x4573113) (by decide +kernel) fun h =>
  let h0 := neg h (eq6581 r) rfl
  let h1 := neg h (eq557 r) rfl
  h0.2.1 h1

theorem seed22232 (r : Model) : Yes (asgn r) (seeds 22232) :=
  moveClause r 22232 (sparseMask 0x4553113) (by decide +kernel) fun h =>
  let h0 := neg h (eq6581 r) rfl
  let h1 := neg h (eq556 r) rfl
  h0.2.2.1 h1

theorem seed22233 (r : Model) : Yes (asgn r) (seeds 22233) :=
  moveClause r 22233 (sparseMask 0x450045404560458045a3114) (by decide +kernel) fun h =>
  let h0 := pos h (eq6581 r) rfl
  let h1 := pos h (eq558 r) rfl
  let h2 := pos h (eq557 r) rfl
  let h3 := pos h (eq556 r) rfl
  let h4 := pos h (eq555 r) rfl
  let h5 := pos h (eq553 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22234 (r : Model) : Yes (asgn r) (seeds 22234) :=
  moveClause r 22234 (sparseMask 0x23a023e0240024202443116) (by decide +kernel) fun h =>
  let h0 := pos h (eq6582 r) rfl
  let h1 := pos h (eq291 r) rfl
  let h2 := pos h (eq290 r) rfl
  let h3 := pos h (eq289 r) rfl
  let h4 := pos h (eq288 r) rfl
  let h5 := pos h (eq286 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22235 (r : Model) : Yes (asgn r) (seeds 22235) :=
  moveClause r 22235 (sparseMask 0x348034c034e035003523118) (by decide +kernel) fun h =>
  let h0 := pos h (eq6583 r) rfl
  let h1 := pos h (eq426 r) rfl
  let h2 := pos h (eq425 r) rfl
  let h3 := pos h (eq424 r) rfl
  let h4 := pos h (eq423 r) rfl
  let h5 := pos h (eq421 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22236 (r : Model) : Yes (asgn r) (seeds 22236) :=
  moveClause r 22236 (sparseMask 0x5433119) (by decide +kernel) fun h =>
  let h0 := neg h (eq6584 r) rfl
  let h1 := neg h (eq675 r) rfl
  h0.2.1 h1

theorem seed22237 (r : Model) : Yes (asgn r) (seeds 22237) :=
  moveClause r 22237 (sparseMask 0x5413119) (by decide +kernel) fun h =>
  let h0 := neg h (eq6584 r) rfl
  let h1 := neg h (eq674 r) rfl
  h0.2.2.1 h1

theorem seed22238 (r : Model) : Yes (asgn r) (seeds 22238) :=
  moveClause r 22238 (sparseMask 0x53f3119) (by decide +kernel) fun h =>
  let h0 := neg h (eq6584 r) rfl
  let h1 := neg h (eq673 r) rfl
  h0.2.2.2.1 h1

theorem seed22239 (r : Model) : Yes (asgn r) (seeds 22239) :=
  moveClause r 22239 (sparseMask 0x53c0540054205440546311a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6584 r) rfl
  let h1 := pos h (eq676 r) rfl
  let h2 := pos h (eq675 r) rfl
  let h3 := pos h (eq674 r) rfl
  let h4 := pos h (eq673 r) rfl
  let h5 := pos h (eq671 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22240 (r : Model) : Yes (asgn r) (seeds 22240) :=
  moveClause r 22240 (sparseMask 0x558055c055e05600562311c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6585 r) rfl
  let h1 := pos h (eq690 r) rfl
  let h2 := pos h (eq689 r) rfl
  let h3 := pos h (eq688 r) rfl
  let h4 := pos h (eq687 r) rfl
  let h5 := pos h (eq685 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22241 (r : Model) : Yes (asgn r) (seeds 22241) :=
  moveClause r 22241 (sparseMask 0x25c0260026202640266311e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6586 r) rfl
  let h1 := pos h (eq308 r) rfl
  let h2 := pos h (eq307 r) rfl
  let h3 := pos h (eq306 r) rfl
  let h4 := pos h (eq305 r) rfl
  let h5 := pos h (eq303 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22242 (r : Model) : Yes (asgn r) (seeds 22242) :=
  moveClause r 22242 (sparseMask 0x36a036e0370037203743120) (by decide +kernel) fun h =>
  let h0 := pos h (eq6587 r) rfl
  let h1 := pos h (eq443 r) rfl
  let h2 := pos h (eq442 r) rfl
  let h3 := pos h (eq441 r) rfl
  let h4 := pos h (eq440 r) rfl
  let h5 := pos h (eq438 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22243 (r : Model) : Yes (asgn r) (seeds 22243) :=
  moveClause r 22243 (sparseMask 0x63b3121) (by decide +kernel) fun h =>
  let h0 := neg h (eq6588 r) rfl
  let h1 := neg h (eq799 r) rfl
  h0.1 h1

theorem seed22244 (r : Model) : Yes (asgn r) (seeds 22244) :=
  moveClause r 22244 (sparseMask 0x6393121) (by decide +kernel) fun h =>
  let h0 := neg h (eq6588 r) rfl
  let h1 := neg h (eq798 r) rfl
  h0.2.1 h1

theorem seed22245 (r : Model) : Yes (asgn r) (seeds 22245) :=
  moveClause r 22245 (sparseMask 0x6373121) (by decide +kernel) fun h =>
  let h0 := neg h (eq6588 r) rfl
  let h1 := neg h (eq797 r) rfl
  h0.2.2.1 h1

theorem seed22246 (r : Model) : Yes (asgn r) (seeds 22246) :=
  moveClause r 22246 (sparseMask 0x6360638063a063c3122) (by decide +kernel) fun h =>
  let h0 := pos h (eq6588 r) rfl
  let h1 := pos h (eq799 r) rfl
  let h2 := pos h (eq798 r) rfl
  let h3 := pos h (eq797 r) rfl
  let h4 := pos h (eq796 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22247 (r : Model) : Yes (asgn r) (seeds 22247) :=
  moveClause r 22247 (sparseMask 0x64e0650065206543124) (by decide +kernel) fun h =>
  let h0 := pos h (eq6589 r) rfl
  let h1 := pos h (eq811 r) rfl
  let h2 := pos h (eq810 r) rfl
  let h3 := pos h (eq809 r) rfl
  let h4 := pos h (eq808 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22248 (r : Model) : Yes (asgn r) (seeds 22248) :=
  moveClause r 22248 (sparseMask 0x27a027c027e02803126) (by decide +kernel) fun h =>
  let h0 := pos h (eq6590 r) rfl
  let h1 := pos h (eq321 r) rfl
  let h2 := pos h (eq320 r) rfl
  let h3 := pos h (eq319 r) rfl
  let h4 := pos h (eq318 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22249 (r : Model) : Yes (asgn r) (seeds 22249) :=
  moveClause r 22249 (sparseMask 0x388038a038c038e3128) (by decide +kernel) fun h =>
  let h0 := pos h (eq6591 r) rfl
  let h1 := pos h (eq456 r) rfl
  let h2 := pos h (eq455 r) rfl
  let h3 := pos h (eq454 r) rfl
  let h4 := pos h (eq453 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22251 (r : Model) : Yes (asgn r) (seeds 22251) :=
  moveClause r 22251 (sparseMask 0x7013129) (by decide +kernel) fun h =>
  let h0 := neg h (eq6592 r) rfl
  let h1 := neg h (eq898 r) rfl
  h0.1 h1

theorem seed22252 (r : Model) : Yes (asgn r) (seeds 22252) :=
  moveClause r 22252 (sparseMask 0x6fb3129) (by decide +kernel) fun h =>
  let h0 := neg h (eq6592 r) rfl
  let h1 := neg h (eq895 r) rfl
  h0.2.1 h1

theorem seed22253 (r : Model) : Yes (asgn r) (seeds 22253) :=
  moveClause r 22253 (sparseMask 0x6ea06f606fc0702312a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6592 r) rfl
  let h1 := pos h (eq898 r) rfl
  let h2 := pos h (eq895 r) rfl
  let h3 := pos h (eq892 r) rfl
  let h4 := pos h (eq886 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22254 (r : Model) : Yes (asgn r) (seeds 22254) :=
  moveClause r 22254 (sparseMask 0x7c9312b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6593 r) rfl
  let h1 := neg h (eq998 r) rfl
  h0.1 h1

theorem seed22255 (r : Model) : Yes (asgn r) (seeds 22255) :=
  moveClause r 22255 (sparseMask 0x7c3312b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6593 r) rfl
  let h1 := neg h (eq995 r) rfl
  h0.2.1 h1

theorem seed22256 (r : Model) : Yes (asgn r) (seeds 22256) :=
  moveClause r 22256 (sparseMask 0x7bd312b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6593 r) rfl
  let h1 := neg h (eq992 r) rfl
  h0.2.2.1 h1

theorem seed22257 (r : Model) : Yes (asgn r) (seeds 22257) :=
  moveClause r 22257 (sparseMask 0x7b407be07c407ca312c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6593 r) rfl
  let h1 := pos h (eq998 r) rfl
  let h2 := pos h (eq995 r) rfl
  let h3 := pos h (eq992 r) rfl
  let h4 := pos h (eq987 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22258 (r : Model) : Yes (asgn r) (seeds 22258) :=
  moveClause r 22258 (sparseMask 0x7d607da07dc07de312e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6594 r) rfl
  let h1 := pos h (eq1008 r) rfl
  let h2 := pos h (eq1007 r) rfl
  let h3 := pos h (eq1006 r) rfl
  let h4 := pos h (eq1004 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22259 (r : Model) : Yes (asgn r) (seeds 22259) :=
  moveClause r 22259 (sparseMask 0x7ea07ee07f007f23130) (by decide +kernel) fun h =>
  let h0 := pos h (eq6595 r) rfl
  let h1 := pos h (eq1018 r) rfl
  let h2 := pos h (eq1017 r) rfl
  let h3 := pos h (eq1016 r) rfl
  let h4 := pos h (eq1014 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22260 (r : Model) : Yes (asgn r) (seeds 22260) :=
  moveClause r 22260 (sparseMask 0x1640168016c3132) (by decide +kernel) fun h =>
  let h0 := pos h (eq6596 r) rfl
  let h1 := pos h (eq183 r) rfl
  let h2 := pos h (eq181 r) rfl
  let h3 := pos h (eq179 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22262 (r : Model) : Yes (asgn r) (seeds 22262) :=
  moveClause r 22262 (sparseMask 0x6ea06f006fc07023134) (by decide +kernel) fun h =>
  let h0 := pos h (eq6597 r) rfl
  let h1 := pos h (eq898 r) rfl
  let h2 := pos h (eq895 r) rfl
  let h3 := pos h (eq889 r) rfl
  let h4 := pos h (eq886 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22263 (r : Model) : Yes (asgn r) (seeds 22263) :=
  moveClause r 22263 (sparseMask 0x8753135) (by decide +kernel) fun h =>
  let h0 := neg h (eq6598 r) rfl
  let h1 := neg h (eq1084 r) rfl
  h0.2.1 h1

theorem seed22264 (r : Model) : Yes (asgn r) (seeds 22264) :=
  moveClause r 22264 (sparseMask 0x86808700876087c3136) (by decide +kernel) fun h =>
  let h0 := pos h (eq6598 r) rfl
  let h1 := pos h (eq1087 r) rfl
  let h2 := pos h (eq1084 r) rfl
  let h3 := pos h (eq1081 r) rfl
  let h4 := pos h (eq1077 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22265 (r : Model) : Yes (asgn r) (seeds 22265) :=
  moveClause r 22265 (sparseMask 0x886088a088c088e3138) (by decide +kernel) fun h =>
  let h0 := pos h (eq6599 r) rfl
  let h1 := pos h (eq1096 r) rfl
  let h2 := pos h (eq1095 r) rfl
  let h3 := pos h (eq1094 r) rfl
  let h4 := pos h (eq1092 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22266 (r : Model) : Yes (asgn r) (seeds 22266) :=
  moveClause r 22266 (sparseMask 0x898089c089e08a0313a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6600 r) rfl
  let h1 := pos h (eq1105 r) rfl
  let h2 := pos h (eq1104 r) rfl
  let h3 := pos h (eq1103 r) rfl
  let h4 := pos h (eq1101 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22267 (r : Model) : Yes (asgn r) (seeds 22267) :=
  moveClause r 22267 (sparseMask 0x15f313b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6601 r) rfl
  let h1 := neg h (eq177 r) rfl
  h0.2.2 h1

theorem seed22268 (r : Model) : Yes (asgn r) (seeds 22268) :=
  moveClause r 22268 (sparseMask 0x1600168016c313c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6601 r) rfl
  let h1 := pos h (eq183 r) rfl
  let h2 := pos h (eq181 r) rfl
  let h3 := pos h (eq177 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22270 (r : Model) : Yes (asgn r) (seeds 22270) :=
  moveClause r 22270 (sparseMask 0x701313d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6602 r) rfl
  let h1 := neg h (eq898 r) rfl
  h0.1 h1

theorem seed22271 (r : Model) : Yes (asgn r) (seeds 22271) :=
  moveClause r 22271 (sparseMask 0x6ea06f006f60702313e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6602 r) rfl
  let h1 := pos h (eq898 r) rfl
  let h2 := pos h (eq892 r) rfl
  let h3 := pos h (eq889 r) rfl
  let h4 := pos h (eq886 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22272 (r : Model) : Yes (asgn r) (seeds 22272) :=
  moveClause r 22272 (sparseMask 0x9000908090c09123140) (by decide +kernel) fun h =>
  let h0 := pos h (eq6603 r) rfl
  let h1 := pos h (eq1162 r) rfl
  let h2 := pos h (eq1159 r) rfl
  let h3 := pos h (eq1157 r) rfl
  let h4 := pos h (eq1153 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22273 (r : Model) : Yes (asgn r) (seeds 22273) :=
  moveClause r 22273 (sparseMask 0x918091c091e09203142) (by decide +kernel) fun h =>
  let h0 := pos h (eq6604 r) rfl
  let h1 := pos h (eq1169 r) rfl
  let h2 := pos h (eq1168 r) rfl
  let h3 := pos h (eq1167 r) rfl
  let h4 := pos h (eq1165 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22274 (r : Model) : Yes (asgn r) (seeds 22274) :=
  moveClause r 22274 (sparseMask 0x926092a092c092e3144) (by decide +kernel) fun h =>
  let h0 := pos h (eq6605 r) rfl
  let h1 := pos h (eq1176 r) rfl
  let h2 := pos h (eq1175 r) rfl
  let h3 := pos h (eq1174 r) rfl
  let h4 := pos h (eq1172 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22275 (r : Model) : Yes (asgn r) (seeds 22275) :=
  moveClause r 22275 (sparseMask 0x1600164016c3146) (by decide +kernel) fun h =>
  let h0 := pos h (eq6606 r) rfl
  let h1 := pos h (eq183 r) rfl
  let h2 := pos h (eq179 r) rfl
  let h3 := pos h (eq177 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22276 (r : Model) : Yes (asgn r) (seeds 22276) :=
  moveClause r 22276 (sparseMask 0x6ea06f006f606fc3148) (by decide +kernel) fun h =>
  let h0 := pos h (eq6607 r) rfl
  let h1 := pos h (eq895 r) rfl
  let h2 := pos h (eq892 r) rfl
  let h3 := pos h (eq889 r) rfl
  let h4 := pos h (eq886 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22277 (r : Model) : Yes (asgn r) (seeds 22277) :=
  moveClause r 22277 (sparseMask 0x974097c09800984314a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6608 r) rfl
  let h1 := pos h (eq1219 r) rfl
  let h2 := pos h (eq1217 r) rfl
  let h3 := pos h (eq1215 r) rfl
  let h4 := pos h (eq1211 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22278 (r : Model) : Yes (asgn r) (seeds 22278) :=
  moveClause r 22278 (sparseMask 0x988098c098e0990314c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6609 r) rfl
  let h1 := pos h (eq1225 r) rfl
  let h2 := pos h (eq1224 r) rfl
  let h3 := pos h (eq1223 r) rfl
  let h4 := pos h (eq1221 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22279 (r : Model) : Yes (asgn r) (seeds 22279) :=
  moveClause r 22279 (sparseMask 0x9940998099a099c314e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6610 r) rfl
  let h1 := pos h (eq1231 r) rfl
  let h2 := pos h (eq1230 r) rfl
  let h3 := pos h (eq1229 r) rfl
  let h4 := pos h (eq1227 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22280 (r : Model) : Yes (asgn r) (seeds 22280) :=
  moveClause r 22280 (sparseMask 0x160016401683150) (by decide +kernel) fun h =>
  let h0 := pos h (eq6611 r) rfl
  let h1 := pos h (eq181 r) rfl
  let h2 := pos h (eq179 r) rfl
  let h3 := pos h (eq177 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22281 (r : Model) : Yes (asgn r) (seeds 22281) :=
  moveClause r 22281 (sparseMask 0x43d3151) (by decide +kernel) fun h =>
  let h0 := neg h (eq6612 r) rfl
  let h1 := neg h (eq544 r) rfl
  h0.1 h1

theorem seed22282 (r : Model) : Yes (asgn r) (seeds 22282) :=
  moveClause r 22282 (sparseMask 0x43b3151) (by decide +kernel) fun h =>
  let h0 := neg h (eq6612 r) rfl
  let h1 := neg h (eq543 r) rfl
  h0.2.1 h1

theorem seed22283 (r : Model) : Yes (asgn r) (seeds 22283) :=
  moveClause r 22283 (sparseMask 0x4393151) (by decide +kernel) fun h =>
  let h0 := neg h (eq6612 r) rfl
  let h1 := neg h (eq542 r) rfl
  h0.2.2.1 h1

theorem seed22284 (r : Model) : Yes (asgn r) (seeds 22284) :=
  moveClause r 22284 (sparseMask 0x4340436043a043c043e3152) (by decide +kernel) fun h =>
  let h0 := pos h (eq6612 r) rfl
  let h1 := pos h (eq544 r) rfl
  let h2 := pos h (eq543 r) rfl
  let h3 := pos h (eq542 r) rfl
  let h4 := pos h (eq540 r) rfl
  let h5 := pos h (eq539 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22285 (r : Model) : Yes (asgn r) (seeds 22285) :=
  moveClause r 22285 (sparseMask 0x4573153) (by decide +kernel) fun h =>
  let h0 := neg h (eq6613 r) rfl
  let h1 := neg h (eq557 r) rfl
  h0.2.1 h1

theorem seed22286 (r : Model) : Yes (asgn r) (seeds 22286) :=
  moveClause r 22286 (sparseMask 0x450045204560458045a3154) (by decide +kernel) fun h =>
  let h0 := pos h (eq6613 r) rfl
  let h1 := pos h (eq558 r) rfl
  let h2 := pos h (eq557 r) rfl
  let h3 := pos h (eq556 r) rfl
  let h4 := pos h (eq554 r) rfl
  let h5 := pos h (eq553 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22287 (r : Model) : Yes (asgn r) (seeds 22287) :=
  moveClause r 22287 (sparseMask 0x23a023c0240024202443156) (by decide +kernel) fun h =>
  let h0 := pos h (eq6614 r) rfl
  let h1 := pos h (eq291 r) rfl
  let h2 := pos h (eq290 r) rfl
  let h3 := pos h (eq289 r) rfl
  let h4 := pos h (eq287 r) rfl
  let h5 := pos h (eq286 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22288 (r : Model) : Yes (asgn r) (seeds 22288) :=
  moveClause r 22288 (sparseMask 0x348034a034e035003523158) (by decide +kernel) fun h =>
  let h0 := pos h (eq6615 r) rfl
  let h1 := pos h (eq426 r) rfl
  let h2 := pos h (eq425 r) rfl
  let h3 := pos h (eq424 r) rfl
  let h4 := pos h (eq422 r) rfl
  let h5 := pos h (eq421 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22289 (r : Model) : Yes (asgn r) (seeds 22289) :=
  moveClause r 22289 (sparseMask 0x53c053e054205440546315a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6616 r) rfl
  let h1 := pos h (eq676 r) rfl
  let h2 := pos h (eq675 r) rfl
  let h3 := pos h (eq674 r) rfl
  let h4 := pos h (eq672 r) rfl
  let h5 := pos h (eq671 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22290 (r : Model) : Yes (asgn r) (seeds 22290) :=
  moveClause r 22290 (sparseMask 0x561315b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6617 r) rfl
  let h1 := neg h (eq690 r) rfl
  h0.1 h1

theorem seed22291 (r : Model) : Yes (asgn r) (seeds 22291) :=
  moveClause r 22291 (sparseMask 0x55f315b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6617 r) rfl
  let h1 := neg h (eq689 r) rfl
  h0.2.1 h1

theorem seed22292 (r : Model) : Yes (asgn r) (seeds 22292) :=
  moveClause r 22292 (sparseMask 0x55d315b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6617 r) rfl
  let h1 := neg h (eq688 r) rfl
  h0.2.2.1 h1

theorem seed22293 (r : Model) : Yes (asgn r) (seeds 22293) :=
  moveClause r 22293 (sparseMask 0x559315b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6617 r) rfl
  let h1 := neg h (eq686 r) rfl
  h0.2.2.2.1 h1

theorem seed22294 (r : Model) : Yes (asgn r) (seeds 22294) :=
  moveClause r 22294 (sparseMask 0x557315b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6617 r) rfl
  let h1 := neg h (eq685 r) rfl
  h0.2.2.2.2 h1

theorem seed22295 (r : Model) : Yes (asgn r) (seeds 22295) :=
  moveClause r 22295 (sparseMask 0x558055a055e05600562315c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6617 r) rfl
  let h1 := pos h (eq690 r) rfl
  let h2 := pos h (eq689 r) rfl
  let h3 := pos h (eq688 r) rfl
  let h4 := pos h (eq686 r) rfl
  let h5 := pos h (eq685 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22296 (r : Model) : Yes (asgn r) (seeds 22296) :=
  moveClause r 22296 (sparseMask 0x25c025e026202640266315e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6618 r) rfl
  let h1 := pos h (eq308 r) rfl
  let h2 := pos h (eq307 r) rfl
  let h3 := pos h (eq306 r) rfl
  let h4 := pos h (eq304 r) rfl
  let h5 := pos h (eq303 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22297 (r : Model) : Yes (asgn r) (seeds 22297) :=
  moveClause r 22297 (sparseMask 0x373315f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6619 r) rfl
  let h1 := neg h (eq443 r) rfl
  h0.1 h1

theorem seed22298 (r : Model) : Yes (asgn r) (seeds 22298) :=
  moveClause r 22298 (sparseMask 0x371315f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6619 r) rfl
  let h1 := neg h (eq442 r) rfl
  h0.2.1 h1

theorem seed22299 (r : Model) : Yes (asgn r) (seeds 22299) :=
  moveClause r 22299 (sparseMask 0x36f315f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6619 r) rfl
  let h1 := neg h (eq441 r) rfl
  h0.2.2.1 h1

theorem seed22300 (r : Model) : Yes (asgn r) (seeds 22300) :=
  moveClause r 22300 (sparseMask 0x36b315f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6619 r) rfl
  let h1 := neg h (eq439 r) rfl
  h0.2.2.2.1 h1

theorem seed22301 (r : Model) : Yes (asgn r) (seeds 22301) :=
  moveClause r 22301 (sparseMask 0x369315f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6619 r) rfl
  let h1 := neg h (eq438 r) rfl
  h0.2.2.2.2 h1

theorem seed22302 (r : Model) : Yes (asgn r) (seeds 22302) :=
  moveClause r 22302 (sparseMask 0x36a036c0370037203743160) (by decide +kernel) fun h =>
  let h0 := pos h (eq6619 r) rfl
  let h1 := pos h (eq443 r) rfl
  let h2 := pos h (eq442 r) rfl
  let h3 := pos h (eq441 r) rfl
  let h4 := pos h (eq439 r) rfl
  let h5 := pos h (eq438 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22303 (r : Model) : Yes (asgn r) (seeds 22303) :=
  moveClause r 22303 (sparseMask 0x6340638063a063c3162) (by decide +kernel) fun h =>
  let h0 := pos h (eq6620 r) rfl
  let h1 := pos h (eq799 r) rfl
  let h2 := pos h (eq798 r) rfl
  let h3 := pos h (eq797 r) rfl
  let h4 := pos h (eq795 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22304 (r : Model) : Yes (asgn r) (seeds 22304) :=
  moveClause r 22304 (sparseMask 0x64c0650065206543164) (by decide +kernel) fun h =>
  let h0 := pos h (eq6621 r) rfl
  let h1 := pos h (eq811 r) rfl
  let h2 := pos h (eq810 r) rfl
  let h3 := pos h (eq809 r) rfl
  let h4 := pos h (eq807 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22305 (r : Model) : Yes (asgn r) (seeds 22305) :=
  moveClause r 22305 (sparseMask 0x278027c027e02803166) (by decide +kernel) fun h =>
  let h0 := pos h (eq6622 r) rfl
  let h1 := pos h (eq321 r) rfl
  let h2 := pos h (eq320 r) rfl
  let h3 := pos h (eq319 r) rfl
  let h4 := pos h (eq317 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22306 (r : Model) : Yes (asgn r) (seeds 22306) :=
  moveClause r 22306 (sparseMask 0x386038a038c038e3168) (by decide +kernel) fun h =>
  let h0 := pos h (eq6623 r) rfl
  let h1 := pos h (eq456 r) rfl
  let h2 := pos h (eq455 r) rfl
  let h3 := pos h (eq454 r) rfl
  let h4 := pos h (eq452 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22308 (r : Model) : Yes (asgn r) (seeds 22308) :=
  moveClause r 22308 (sparseMask 0x7173169) (by decide +kernel) fun h =>
  let h0 := neg h (eq6624 r) rfl
  let h1 := neg h (eq909 r) rfl
  h0.1 h1

theorem seed22309 (r : Model) : Yes (asgn r) (seeds 22309) :=
  moveClause r 22309 (sparseMask 0x7153169) (by decide +kernel) fun h =>
  let h0 := neg h (eq6624 r) rfl
  let h1 := neg h (eq908 r) rfl
  h0.2.1 h1

theorem seed22310 (r : Model) : Yes (asgn r) (seeds 22310) :=
  moveClause r 22310 (sparseMask 0x7133169) (by decide +kernel) fun h =>
  let h0 := neg h (eq6624 r) rfl
  let h1 := neg h (eq907 r) rfl
  h0.2.2.1 h1

theorem seed22311 (r : Model) : Yes (asgn r) (seeds 22311) :=
  moveClause r 22311 (sparseMask 0x710071407160718316a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6624 r) rfl
  let h1 := pos h (eq909 r) rfl
  let h2 := pos h (eq908 r) rfl
  let h3 := pos h (eq907 r) rfl
  let h4 := pos h (eq905 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22312 (r : Model) : Yes (asgn r) (seeds 22312) :=
  moveClause r 22312 (sparseMask 0x726072a072c072e316c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6625 r) rfl
  let h1 := pos h (eq920 r) rfl
  let h2 := pos h (eq919 r) rfl
  let h3 := pos h (eq918 r) rfl
  let h4 := pos h (eq916 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22313 (r : Model) : Yes (asgn r) (seeds 22313) :=
  moveClause r 22313 (sparseMask 0x29402960298316e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6626 r) rfl
  let h1 := pos h (eq333 r) rfl
  let h2 := pos h (eq332 r) rfl
  let h3 := pos h (eq331 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22314 (r : Model) : Yes (asgn r) (seeds 22314) :=
  moveClause r 22314 (sparseMask 0x3a203a403a63170) (by decide +kernel) fun h =>
  let h0 := pos h (eq6627 r) rfl
  let h1 := pos h (eq468 r) rfl
  let h2 := pos h (eq467 r) rfl
  let h3 := pos h (eq466 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22315 (r : Model) : Yes (asgn r) (seeds 22315) :=
  moveClause r 22315 (sparseMask 0x7b407b807c407ca3172) (by decide +kernel) fun h =>
  let h0 := pos h (eq6628 r) rfl
  let h1 := pos h (eq998 r) rfl
  let h2 := pos h (eq995 r) rfl
  let h3 := pos h (eq989 r) rfl
  let h4 := pos h (eq987 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22316 (r : Model) : Yes (asgn r) (seeds 22316) :=
  moveClause r 22316 (sparseMask 0x868086c0876087c3174) (by decide +kernel) fun h =>
  let h0 := pos h (eq6629 r) rfl
  let h1 := pos h (eq1087 r) rfl
  let h2 := pos h (eq1084 r) rfl
  let h3 := pos h (eq1079 r) rfl
  let h4 := pos h (eq1077 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22317 (r : Model) : Yes (asgn r) (seeds 22317) :=
  moveClause r 22317 (sparseMask 0x8860888088c088e3176) (by decide +kernel) fun h =>
  let h0 := pos h (eq6630 r) rfl
  let h1 := pos h (eq1096 r) rfl
  let h2 := pos h (eq1095 r) rfl
  let h3 := pos h (eq1093 r) rfl
  let h4 := pos h (eq1092 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22318 (r : Model) : Yes (asgn r) (seeds 22318) :=
  moveClause r 22318 (sparseMask 0x898089a089e08a03178) (by decide +kernel) fun h =>
  let h0 := pos h (eq6631 r) rfl
  let h1 := pos h (eq1105 r) rfl
  let h2 := pos h (eq1104 r) rfl
  let h3 := pos h (eq1102 r) rfl
  let h4 := pos h (eq1101 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22319 (r : Model) : Yes (asgn r) (seeds 22319) :=
  moveClause r 22319 (sparseMask 0x18a018e317a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6632 r) rfl
  let h1 := pos h (eq200 r) rfl
  let h2 := pos h (eq198 r) rfl
  h0 ⟨h1,h2⟩

end ElevenFiveSAT
