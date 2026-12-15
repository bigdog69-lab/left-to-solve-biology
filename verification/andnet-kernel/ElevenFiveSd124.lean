import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed22321 (r : Model) : Yes (asgn r) (seeds 22321) :=
  moveClause r 22321 (sparseMask 0x7b407b807be07ca317c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6633 r) rfl
  let h1 := pos h (eq998 r) rfl
  let h2 := pos h (eq992 r) rfl
  let h3 := pos h (eq989 r) rfl
  let h4 := pos h (eq987 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22322 (r : Model) : Yes (asgn r) (seeds 22322) :=
  moveClause r 22322 (sparseMask 0x9000904090c0912317e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6634 r) rfl
  let h1 := pos h (eq1162 r) rfl
  let h2 := pos h (eq1159 r) rfl
  let h3 := pos h (eq1155 r) rfl
  let h4 := pos h (eq1153 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22323 (r : Model) : Yes (asgn r) (seeds 22323) :=
  moveClause r 22323 (sparseMask 0x918091a091e09203180) (by decide +kernel) fun h =>
  let h0 := pos h (eq6635 r) rfl
  let h1 := pos h (eq1169 r) rfl
  let h2 := pos h (eq1168 r) rfl
  let h3 := pos h (eq1166 r) rfl
  let h4 := pos h (eq1165 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22324 (r : Model) : Yes (asgn r) (seeds 22324) :=
  moveClause r 22324 (sparseMask 0x9260928092c092e3182) (by decide +kernel) fun h =>
  let h0 := pos h (eq6636 r) rfl
  let h1 := pos h (eq1176 r) rfl
  let h2 := pos h (eq1175 r) rfl
  let h3 := pos h (eq1173 r) rfl
  let h4 := pos h (eq1172 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22325 (r : Model) : Yes (asgn r) (seeds 22325) :=
  moveClause r 22325 (sparseMask 0x186018e3184) (by decide +kernel) fun h =>
  let h0 := pos h (eq6637 r) rfl
  let h1 := pos h (eq200 r) rfl
  let h2 := pos h (eq196 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22326 (r : Model) : Yes (asgn r) (seeds 22326) :=
  moveClause r 22326 (sparseMask 0x7b407b807be07c43186) (by decide +kernel) fun h =>
  let h0 := pos h (eq6638 r) rfl
  let h1 := pos h (eq995 r) rfl
  let h2 := pos h (eq992 r) rfl
  let h3 := pos h (eq989 r) rfl
  let h4 := pos h (eq987 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22327 (r : Model) : Yes (asgn r) (seeds 22327) :=
  moveClause r 22327 (sparseMask 0x9740978098009843188) (by decide +kernel) fun h =>
  let h0 := pos h (eq6639 r) rfl
  let h1 := pos h (eq1219 r) rfl
  let h2 := pos h (eq1217 r) rfl
  let h3 := pos h (eq1213 r) rfl
  let h4 := pos h (eq1211 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22328 (r : Model) : Yes (asgn r) (seeds 22328) :=
  moveClause r 22328 (sparseMask 0x988098a098e0990318a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6640 r) rfl
  let h1 := pos h (eq1225 r) rfl
  let h2 := pos h (eq1224 r) rfl
  let h3 := pos h (eq1222 r) rfl
  let h4 := pos h (eq1221 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22329 (r : Model) : Yes (asgn r) (seeds 22329) :=
  moveClause r 22329 (sparseMask 0x99b318b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6641 r) rfl
  let h1 := neg h (eq1231 r) rfl
  h0.1 h1

theorem seed22330 (r : Model) : Yes (asgn r) (seeds 22330) :=
  moveClause r 22330 (sparseMask 0x999318b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6641 r) rfl
  let h1 := neg h (eq1230 r) rfl
  h0.2.1 h1

theorem seed22331 (r : Model) : Yes (asgn r) (seeds 22331) :=
  moveClause r 22331 (sparseMask 0x9940996099a099c318c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6641 r) rfl
  let h1 := pos h (eq1231 r) rfl
  let h2 := pos h (eq1230 r) rfl
  let h3 := pos h (eq1228 r) rfl
  let h4 := pos h (eq1227 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22332 (r : Model) : Yes (asgn r) (seeds 22332) :=
  moveClause r 22332 (sparseMask 0x189318d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6642 r) rfl
  let h1 := neg h (eq198 r) rfl
  h0.1 h1

theorem seed22333 (r : Model) : Yes (asgn r) (seeds 22333) :=
  moveClause r 22333 (sparseMask 0x185318d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6642 r) rfl
  let h1 := neg h (eq196 r) rfl
  h0.2 h1

theorem seed22334 (r : Model) : Yes (asgn r) (seeds 22334) :=
  moveClause r 22334 (sparseMask 0x186018a318e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6642 r) rfl
  let h1 := pos h (eq198 r) rfl
  let h2 := pos h (eq196 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22335 (r : Model) : Yes (asgn r) (seeds 22335) :=
  moveClause r 22335 (sparseMask 0x43404360438043c043e3190) (by decide +kernel) fun h =>
  let h0 := pos h (eq6643 r) rfl
  let h1 := pos h (eq544 r) rfl
  let h2 := pos h (eq543 r) rfl
  let h3 := pos h (eq541 r) rfl
  let h4 := pos h (eq540 r) rfl
  let h5 := pos h (eq539 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22336 (r : Model) : Yes (asgn r) (seeds 22336) :=
  moveClause r 22336 (sparseMask 0x450045204540458045a3192) (by decide +kernel) fun h =>
  let h0 := pos h (eq6644 r) rfl
  let h1 := pos h (eq558 r) rfl
  let h2 := pos h (eq557 r) rfl
  let h3 := pos h (eq555 r) rfl
  let h4 := pos h (eq554 r) rfl
  let h5 := pos h (eq553 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22337 (r : Model) : Yes (asgn r) (seeds 22337) :=
  moveClause r 22337 (sparseMask 0x23b3193) (by decide +kernel) fun h =>
  let h0 := neg h (eq6645 r) rfl
  let h1 := neg h (eq287 r) rfl
  h0.2.2.2.1 h1

theorem seed22338 (r : Model) : Yes (asgn r) (seeds 22338) :=
  moveClause r 22338 (sparseMask 0x23a023c023e024202443194) (by decide +kernel) fun h =>
  let h0 := pos h (eq6645 r) rfl
  let h1 := pos h (eq291 r) rfl
  let h2 := pos h (eq290 r) rfl
  let h3 := pos h (eq288 r) rfl
  let h4 := pos h (eq287 r) rfl
  let h5 := pos h (eq286 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22339 (r : Model) : Yes (asgn r) (seeds 22339) :=
  moveClause r 22339 (sparseMask 0x34f3195) (by decide +kernel) fun h =>
  let h0 := neg h (eq6646 r) rfl
  let h1 := neg h (eq425 r) rfl
  h0.2.1 h1

theorem seed22340 (r : Model) : Yes (asgn r) (seeds 22340) :=
  moveClause r 22340 (sparseMask 0x3493195) (by decide +kernel) fun h =>
  let h0 := neg h (eq6646 r) rfl
  let h1 := neg h (eq422 r) rfl
  h0.2.2.2.1 h1

theorem seed22341 (r : Model) : Yes (asgn r) (seeds 22341) :=
  moveClause r 22341 (sparseMask 0x348034a034c035003523196) (by decide +kernel) fun h =>
  let h0 := pos h (eq6646 r) rfl
  let h1 := pos h (eq426 r) rfl
  let h2 := pos h (eq425 r) rfl
  let h3 := pos h (eq423 r) rfl
  let h4 := pos h (eq422 r) rfl
  let h5 := pos h (eq421 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22342 (r : Model) : Yes (asgn r) (seeds 22342) :=
  moveClause r 22342 (sparseMask 0x53c053e0540054405463198) (by decide +kernel) fun h =>
  let h0 := pos h (eq6647 r) rfl
  let h1 := pos h (eq676 r) rfl
  let h2 := pos h (eq675 r) rfl
  let h3 := pos h (eq673 r) rfl
  let h4 := pos h (eq672 r) rfl
  let h5 := pos h (eq671 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22343 (r : Model) : Yes (asgn r) (seeds 22343) :=
  moveClause r 22343 (sparseMask 0x558055a055c05600562319a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6648 r) rfl
  let h1 := pos h (eq690 r) rfl
  let h2 := pos h (eq689 r) rfl
  let h3 := pos h (eq687 r) rfl
  let h4 := pos h (eq686 r) rfl
  let h5 := pos h (eq685 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22344 (r : Model) : Yes (asgn r) (seeds 22344) :=
  moveClause r 22344 (sparseMask 0x25d319b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6649 r) rfl
  let h1 := neg h (eq304 r) rfl
  h0.2.2.2.1 h1

theorem seed22345 (r : Model) : Yes (asgn r) (seeds 22345) :=
  moveClause r 22345 (sparseMask 0x25b319b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6649 r) rfl
  let h1 := neg h (eq303 r) rfl
  h0.2.2.2.2 h1

theorem seed22346 (r : Model) : Yes (asgn r) (seeds 22346) :=
  moveClause r 22346 (sparseMask 0x25c025e026002640266319c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6649 r) rfl
  let h1 := pos h (eq308 r) rfl
  let h2 := pos h (eq307 r) rfl
  let h3 := pos h (eq305 r) rfl
  let h4 := pos h (eq304 r) rfl
  let h5 := pos h (eq303 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22347 (r : Model) : Yes (asgn r) (seeds 22347) :=
  moveClause r 22347 (sparseMask 0x36d319d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6650 r) rfl
  let h1 := neg h (eq440 r) rfl
  h0.2.2.1 h1

theorem seed22348 (r : Model) : Yes (asgn r) (seeds 22348) :=
  moveClause r 22348 (sparseMask 0x36b319d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6650 r) rfl
  let h1 := neg h (eq439 r) rfl
  h0.2.2.2.1 h1

theorem seed22349 (r : Model) : Yes (asgn r) (seeds 22349) :=
  moveClause r 22349 (sparseMask 0x369319d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6650 r) rfl
  let h1 := neg h (eq438 r) rfl
  h0.2.2.2.2 h1

theorem seed22350 (r : Model) : Yes (asgn r) (seeds 22350) :=
  moveClause r 22350 (sparseMask 0x36a036c036e03720374319e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6650 r) rfl
  let h1 := pos h (eq443 r) rfl
  let h2 := pos h (eq442 r) rfl
  let h3 := pos h (eq440 r) rfl
  let h4 := pos h (eq439 r) rfl
  let h5 := pos h (eq438 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22351 (r : Model) : Yes (asgn r) (seeds 22351) :=
  moveClause r 22351 (sparseMask 0x6340636063a063c31a0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6651 r) rfl
  let h1 := pos h (eq799 r) rfl
  let h2 := pos h (eq798 r) rfl
  let h3 := pos h (eq796 r) rfl
  let h4 := pos h (eq795 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22352 (r : Model) : Yes (asgn r) (seeds 22352) :=
  moveClause r 22352 (sparseMask 0x64c064e0652065431a2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6652 r) rfl
  let h1 := pos h (eq811 r) rfl
  let h2 := pos h (eq810 r) rfl
  let h3 := pos h (eq808 r) rfl
  let h4 := pos h (eq807 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22353 (r : Model) : Yes (asgn r) (seeds 22353) :=
  moveClause r 22353 (sparseMask 0x278027a027e028031a4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6653 r) rfl
  let h1 := pos h (eq321 r) rfl
  let h2 := pos h (eq320 r) rfl
  let h3 := pos h (eq318 r) rfl
  let h4 := pos h (eq317 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22354 (r : Model) : Yes (asgn r) (seeds 22354) :=
  moveClause r 22354 (sparseMask 0x3860388038c038e31a6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6654 r) rfl
  let h1 := pos h (eq456 r) rfl
  let h2 := pos h (eq455 r) rfl
  let h3 := pos h (eq453 r) rfl
  let h4 := pos h (eq452 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22356 (r : Model) : Yes (asgn r) (seeds 22356) :=
  moveClause r 22356 (sparseMask 0x71731a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq6655 r) rfl
  let h1 := neg h (eq909 r) rfl
  h0.1 h1

theorem seed22357 (r : Model) : Yes (asgn r) (seeds 22357) :=
  moveClause r 22357 (sparseMask 0x71007120716071831a8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6655 r) rfl
  let h1 := pos h (eq909 r) rfl
  let h2 := pos h (eq908 r) rfl
  let h3 := pos h (eq906 r) rfl
  let h4 := pos h (eq905 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22358 (r : Model) : Yes (asgn r) (seeds 22358) :=
  moveClause r 22358 (sparseMask 0x7260728072c072e31aa) (by decide +kernel) fun h =>
  let h0 := pos h (eq6656 r) rfl
  let h1 := pos h (eq920 r) rfl
  let h2 := pos h (eq919 r) rfl
  let h3 := pos h (eq917 r) rfl
  let h4 := pos h (eq916 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22359 (r : Model) : Yes (asgn r) (seeds 22359) :=
  moveClause r 22359 (sparseMask 0x29131ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq6657 r) rfl
  let h1 := neg h (eq330 r) rfl
  h0.2.2 h1

theorem seed22360 (r : Model) : Yes (asgn r) (seeds 22360) :=
  moveClause r 22360 (sparseMask 0x2920296029831ac) (by decide +kernel) fun h =>
  let h0 := pos h (eq6657 r) rfl
  let h1 := pos h (eq333 r) rfl
  let h2 := pos h (eq332 r) rfl
  let h3 := pos h (eq330 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22361 (r : Model) : Yes (asgn r) (seeds 22361) :=
  moveClause r 22361 (sparseMask 0x3a003a403a631ae) (by decide +kernel) fun h =>
  let h0 := pos h (eq6658 r) rfl
  let h1 := pos h (eq468 r) rfl
  let h2 := pos h (eq467 r) rfl
  let h3 := pos h (eq465 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22363 (r : Model) : Yes (asgn r) (seeds 22363) :=
  moveClause r 22363 (sparseMask 0x7d607d807dc07de31b0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6659 r) rfl
  let h1 := pos h (eq1008 r) rfl
  let h2 := pos h (eq1007 r) rfl
  let h3 := pos h (eq1005 r) rfl
  let h4 := pos h (eq1004 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22364 (r : Model) : Yes (asgn r) (seeds 22364) :=
  moveClause r 22364 (sparseMask 0x7ea07ec07f007f231b2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6660 r) rfl
  let h1 := pos h (eq1018 r) rfl
  let h2 := pos h (eq1017 r) rfl
  let h3 := pos h (eq1015 r) rfl
  let h4 := pos h (eq1014 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22365 (r : Model) : Yes (asgn r) (seeds 22365) :=
  moveClause r 22365 (sparseMask 0x2ac02ae31b4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6661 r) rfl
  let h1 := pos h (eq344 r) rfl
  let h2 := pos h (eq343 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22366 (r : Model) : Yes (asgn r) (seeds 22366) :=
  moveClause r 22366 (sparseMask 0x3ba03bc31b6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6662 r) rfl
  let h1 := pos h (eq479 r) rfl
  let h2 := pos h (eq478 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22367 (r : Model) : Yes (asgn r) (seeds 22367) :=
  moveClause r 22367 (sparseMask 0x868086c0870087c31b8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6663 r) rfl
  let h1 := pos h (eq1087 r) rfl
  let h2 := pos h (eq1081 r) rfl
  let h3 := pos h (eq1079 r) rfl
  let h4 := pos h (eq1077 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22368 (r : Model) : Yes (asgn r) (seeds 22368) :=
  moveClause r 22368 (sparseMask 0x90009040908091231ba) (by decide +kernel) fun h =>
  let h0 := pos h (eq6664 r) rfl
  let h1 := pos h (eq1162 r) rfl
  let h2 := pos h (eq1157 r) rfl
  let h3 := pos h (eq1155 r) rfl
  let h4 := pos h (eq1153 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22369 (r : Model) : Yes (asgn r) (seeds 22369) :=
  moveClause r 22369 (sparseMask 0x918091a091c092031bc) (by decide +kernel) fun h =>
  let h0 := pos h (eq6665 r) rfl
  let h1 := pos h (eq1169 r) rfl
  let h2 := pos h (eq1167 r) rfl
  let h3 := pos h (eq1166 r) rfl
  let h4 := pos h (eq1165 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22370 (r : Model) : Yes (asgn r) (seeds 22370) :=
  moveClause r 22370 (sparseMask 0x9260928092a092e31be) (by decide +kernel) fun h =>
  let h0 := pos h (eq6666 r) rfl
  let h1 := pos h (eq1176 r) rfl
  let h2 := pos h (eq1174 r) rfl
  let h3 := pos h (eq1173 r) rfl
  let h4 := pos h (eq1172 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22371 (r : Model) : Yes (asgn r) (seeds 22371) :=
  moveClause r 22371 (sparseMask 0x868086c0870087631c0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6667 r) rfl
  let h1 := pos h (eq1084 r) rfl
  let h2 := pos h (eq1081 r) rfl
  let h3 := pos h (eq1079 r) rfl
  let h4 := pos h (eq1077 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22372 (r : Model) : Yes (asgn r) (seeds 22372) :=
  moveClause r 22372 (sparseMask 0x9740978097c098431c2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6668 r) rfl
  let h1 := pos h (eq1219 r) rfl
  let h2 := pos h (eq1215 r) rfl
  let h3 := pos h (eq1213 r) rfl
  let h4 := pos h (eq1211 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22373 (r : Model) : Yes (asgn r) (seeds 22373) :=
  moveClause r 22373 (sparseMask 0x988098a098c099031c4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6669 r) rfl
  let h1 := pos h (eq1225 r) rfl
  let h2 := pos h (eq1223 r) rfl
  let h3 := pos h (eq1222 r) rfl
  let h4 := pos h (eq1221 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22374 (r : Model) : Yes (asgn r) (seeds 22374) :=
  moveClause r 22374 (sparseMask 0x99409960998099c31c6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6670 r) rfl
  let h1 := pos h (eq1231 r) rfl
  let h2 := pos h (eq1229 r) rfl
  let h3 := pos h (eq1228 r) rfl
  let h4 := pos h (eq1227 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22375 (r : Model) : Yes (asgn r) (seeds 22375) :=
  moveClause r 22375 (sparseMask 0x43404360438043a043e31c8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6671 r) rfl
  let h1 := pos h (eq544 r) rfl
  let h2 := pos h (eq542 r) rfl
  let h3 := pos h (eq541 r) rfl
  let h4 := pos h (eq540 r) rfl
  let h5 := pos h (eq539 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22376 (r : Model) : Yes (asgn r) (seeds 22376) :=
  moveClause r 22376 (sparseMask 0x450045204540456045a31ca) (by decide +kernel) fun h =>
  let h0 := pos h (eq6672 r) rfl
  let h1 := pos h (eq558 r) rfl
  let h2 := pos h (eq556 r) rfl
  let h3 := pos h (eq555 r) rfl
  let h4 := pos h (eq554 r) rfl
  let h5 := pos h (eq553 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22377 (r : Model) : Yes (asgn r) (seeds 22377) :=
  moveClause r 22377 (sparseMask 0x23a023c023e0240024431cc) (by decide +kernel) fun h =>
  let h0 := pos h (eq6673 r) rfl
  let h1 := pos h (eq291 r) rfl
  let h2 := pos h (eq289 r) rfl
  let h3 := pos h (eq288 r) rfl
  let h4 := pos h (eq287 r) rfl
  let h5 := pos h (eq286 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22378 (r : Model) : Yes (asgn r) (seeds 22378) :=
  moveClause r 22378 (sparseMask 0x348034a034c034e035231ce) (by decide +kernel) fun h =>
  let h0 := pos h (eq6674 r) rfl
  let h1 := pos h (eq426 r) rfl
  let h2 := pos h (eq424 r) rfl
  let h3 := pos h (eq423 r) rfl
  let h4 := pos h (eq422 r) rfl
  let h5 := pos h (eq421 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22379 (r : Model) : Yes (asgn r) (seeds 22379) :=
  moveClause r 22379 (sparseMask 0x54131cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6675 r) rfl
  let h1 := neg h (eq674 r) rfl
  h0.2.1 h1

theorem seed22380 (r : Model) : Yes (asgn r) (seeds 22380) :=
  moveClause r 22380 (sparseMask 0x53f31cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6675 r) rfl
  let h1 := neg h (eq673 r) rfl
  h0.2.2.1 h1

theorem seed22381 (r : Model) : Yes (asgn r) (seeds 22381) :=
  moveClause r 22381 (sparseMask 0x53d31cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq6675 r) rfl
  let h1 := neg h (eq672 r) rfl
  h0.2.2.2.1 h1

theorem seed22382 (r : Model) : Yes (asgn r) (seeds 22382) :=
  moveClause r 22382 (sparseMask 0x53c053e05400542054631d0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6675 r) rfl
  let h1 := pos h (eq676 r) rfl
  let h2 := pos h (eq674 r) rfl
  let h3 := pos h (eq673 r) rfl
  let h4 := pos h (eq672 r) rfl
  let h5 := pos h (eq671 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22383 (r : Model) : Yes (asgn r) (seeds 22383) :=
  moveClause r 22383 (sparseMask 0x558055a055c055e056231d2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6676 r) rfl
  let h1 := pos h (eq690 r) rfl
  let h2 := pos h (eq688 r) rfl
  let h3 := pos h (eq687 r) rfl
  let h4 := pos h (eq686 r) rfl
  let h5 := pos h (eq685 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22384 (r : Model) : Yes (asgn r) (seeds 22384) :=
  moveClause r 22384 (sparseMask 0x26531d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq6677 r) rfl
  let h1 := neg h (eq308 r) rfl
  h0.1 h1

theorem seed22385 (r : Model) : Yes (asgn r) (seeds 22385) :=
  moveClause r 22385 (sparseMask 0x25c025e02600262026631d4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6677 r) rfl
  let h1 := pos h (eq308 r) rfl
  let h2 := pos h (eq306 r) rfl
  let h3 := pos h (eq305 r) rfl
  let h4 := pos h (eq304 r) rfl
  let h5 := pos h (eq303 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22386 (r : Model) : Yes (asgn r) (seeds 22386) :=
  moveClause r 22386 (sparseMask 0x36a036c036e0370037431d6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6678 r) rfl
  let h1 := pos h (eq443 r) rfl
  let h2 := pos h (eq441 r) rfl
  let h3 := pos h (eq440 r) rfl
  let h4 := pos h (eq439 r) rfl
  let h5 := pos h (eq438 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22388 (r : Model) : Yes (asgn r) (seeds 22388) :=
  moveClause r 22388 (sparseMask 0x63406360638063c31d8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6679 r) rfl
  let h1 := pos h (eq799 r) rfl
  let h2 := pos h (eq797 r) rfl
  let h3 := pos h (eq796 r) rfl
  let h4 := pos h (eq795 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22389 (r : Model) : Yes (asgn r) (seeds 22389) :=
  moveClause r 22389 (sparseMask 0x64c064e0650065431da) (by decide +kernel) fun h =>
  let h0 := pos h (eq6680 r) rfl
  let h1 := pos h (eq811 r) rfl
  let h2 := pos h (eq809 r) rfl
  let h3 := pos h (eq808 r) rfl
  let h4 := pos h (eq807 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22390 (r : Model) : Yes (asgn r) (seeds 22390) :=
  moveClause r 22390 (sparseMask 0x278027a027c028031dc) (by decide +kernel) fun h =>
  let h0 := pos h (eq6681 r) rfl
  let h1 := pos h (eq321 r) rfl
  let h2 := pos h (eq319 r) rfl
  let h3 := pos h (eq318 r) rfl
  let h4 := pos h (eq317 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22391 (r : Model) : Yes (asgn r) (seeds 22391) :=
  moveClause r 22391 (sparseMask 0x38731dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq6682 r) rfl
  let h1 := neg h (eq453 r) rfl
  h0.2.2.1 h1

theorem seed22392 (r : Model) : Yes (asgn r) (seeds 22392) :=
  moveClause r 22392 (sparseMask 0x3860388038a038e31de) (by decide +kernel) fun h =>
  let h0 := pos h (eq6682 r) rfl
  let h1 := pos h (eq456 r) rfl
  let h2 := pos h (eq454 r) rfl
  let h3 := pos h (eq453 r) rfl
  let h4 := pos h (eq452 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22394 (r : Model) : Yes (asgn r) (seeds 22394) :=
  moveClause r 22394 (sparseMask 0x71007120714071831e0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6683 r) rfl
  let h1 := pos h (eq909 r) rfl
  let h2 := pos h (eq907 r) rfl
  let h3 := pos h (eq906 r) rfl
  let h4 := pos h (eq905 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22395 (r : Model) : Yes (asgn r) (seeds 22395) :=
  moveClause r 22395 (sparseMask 0x7260728072a072e31e2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6684 r) rfl
  let h1 := pos h (eq920 r) rfl
  let h2 := pos h (eq918 r) rfl
  let h3 := pos h (eq917 r) rfl
  let h4 := pos h (eq916 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22396 (r : Model) : Yes (asgn r) (seeds 22396) :=
  moveClause r 22396 (sparseMask 0x2920294029831e4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6685 r) rfl
  let h1 := pos h (eq333 r) rfl
  let h2 := pos h (eq331 r) rfl
  let h3 := pos h (eq330 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22397 (r : Model) : Yes (asgn r) (seeds 22397) :=
  moveClause r 22397 (sparseMask 0x3a003a203a631e6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6686 r) rfl
  let h1 := pos h (eq468 r) rfl
  let h2 := pos h (eq466 r) rfl
  let h3 := pos h (eq465 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22398 (r : Model) : Yes (asgn r) (seeds 22398) :=
  moveClause r 22398 (sparseMask 0x7d607d807da07de31e8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6687 r) rfl
  let h1 := pos h (eq1008 r) rfl
  let h2 := pos h (eq1006 r) rfl
  let h3 := pos h (eq1005 r) rfl
  let h4 := pos h (eq1004 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22399 (r : Model) : Yes (asgn r) (seeds 22399) :=
  moveClause r 22399 (sparseMask 0x7ea07ec07ee07f231ea) (by decide +kernel) fun h =>
  let h0 := pos h (eq6688 r) rfl
  let h1 := pos h (eq1018 r) rfl
  let h2 := pos h (eq1016 r) rfl
  let h3 := pos h (eq1015 r) rfl
  let h4 := pos h (eq1014 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22400 (r : Model) : Yes (asgn r) (seeds 22400) :=
  moveClause r 22400 (sparseMask 0x2aa02ae31ec) (by decide +kernel) fun h =>
  let h0 := pos h (eq6689 r) rfl
  let h1 := pos h (eq344 r) rfl
  let h2 := pos h (eq342 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22401 (r : Model) : Yes (asgn r) (seeds 22401) :=
  moveClause r 22401 (sparseMask 0x3b731ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq6690 r) rfl
  let h1 := neg h (eq477 r) rfl
  h0.2 h1

theorem seed22402 (r : Model) : Yes (asgn r) (seeds 22402) :=
  moveClause r 22402 (sparseMask 0x3b803bc31ee) (by decide +kernel) fun h =>
  let h0 := pos h (eq6690 r) rfl
  let h1 := pos h (eq479 r) rfl
  let h2 := pos h (eq477 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22403 (r : Model) : Yes (asgn r) (seeds 22403) :=
  moveClause r 22403 (sparseMask 0x8860888088a088e31f0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6691 r) rfl
  let h1 := pos h (eq1096 r) rfl
  let h2 := pos h (eq1094 r) rfl
  let h3 := pos h (eq1093 r) rfl
  let h4 := pos h (eq1092 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22404 (r : Model) : Yes (asgn r) (seeds 22404) :=
  moveClause r 22404 (sparseMask 0x898089a089c08a031f2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6692 r) rfl
  let h1 := pos h (eq1105 r) rfl
  let h2 := pos h (eq1103 r) rfl
  let h3 := pos h (eq1102 r) rfl
  let h4 := pos h (eq1101 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22406 (r : Model) : Yes (asgn r) (seeds 22406) :=
  moveClause r 22406 (sparseMask 0x90009040908090c31f4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6693 r) rfl
  let h1 := pos h (eq1159 r) rfl
  let h2 := pos h (eq1157 r) rfl
  let h3 := pos h (eq1155 r) rfl
  let h4 := pos h (eq1153 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22407 (r : Model) : Yes (asgn r) (seeds 22407) :=
  moveClause r 22407 (sparseMask 0x9740978097c098031f6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6694 r) rfl
  let h1 := pos h (eq1217 r) rfl
  let h2 := pos h (eq1215 r) rfl
  let h3 := pos h (eq1213 r) rfl
  let h4 := pos h (eq1211 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22408 (r : Model) : Yes (asgn r) (seeds 22408) :=
  moveClause r 22408 (sparseMask 0x988098a098c098e31f8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6695 r) rfl
  let h1 := pos h (eq1224 r) rfl
  let h2 := pos h (eq1223 r) rfl
  let h3 := pos h (eq1222 r) rfl
  let h4 := pos h (eq1221 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22409 (r : Model) : Yes (asgn r) (seeds 22409) :=
  moveClause r 22409 (sparseMask 0x99409960998099a31fa) (by decide +kernel) fun h =>
  let h0 := pos h (eq6696 r) rfl
  let h1 := pos h (eq1230 r) rfl
  let h2 := pos h (eq1229 r) rfl
  let h3 := pos h (eq1228 r) rfl
  let h4 := pos h (eq1227 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22411 (r : Model) : Yes (asgn r) (seeds 22411) :=
  moveClause r 22411 (sparseMask 0x43931fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6697 r) rfl
  let h1 := neg h (eq542 r) rfl
  h0.2.1 h1

theorem seed22412 (r : Model) : Yes (asgn r) (seeds 22412) :=
  moveClause r 22412 (sparseMask 0x43731fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6697 r) rfl
  let h1 := neg h (eq541 r) rfl
  h0.2.2.1 h1

theorem seed22413 (r : Model) : Yes (asgn r) (seeds 22413) :=
  moveClause r 22413 (sparseMask 0x43404360438043a043c31fc) (by decide +kernel) fun h =>
  let h0 := pos h (eq6697 r) rfl
  let h1 := pos h (eq543 r) rfl
  let h2 := pos h (eq542 r) rfl
  let h3 := pos h (eq541 r) rfl
  let h4 := pos h (eq540 r) rfl
  let h5 := pos h (eq539 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22414 (r : Model) : Yes (asgn r) (seeds 22414) :=
  moveClause r 22414 (sparseMask 0x45331fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq6698 r) rfl
  let h1 := neg h (eq555 r) rfl
  h0.2.2.1 h1

theorem seed22415 (r : Model) : Yes (asgn r) (seeds 22415) :=
  moveClause r 22415 (sparseMask 0x45131fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq6698 r) rfl
  let h1 := neg h (eq554 r) rfl
  h0.2.2.2.1 h1

theorem seed22416 (r : Model) : Yes (asgn r) (seeds 22416) :=
  moveClause r 22416 (sparseMask 0x450045204540456045831fe) (by decide +kernel) fun h =>
  let h0 := pos h (eq6698 r) rfl
  let h1 := pos h (eq557 r) rfl
  let h2 := pos h (eq556 r) rfl
  let h3 := pos h (eq555 r) rfl
  let h4 := pos h (eq554 r) rfl
  let h5 := pos h (eq553 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22417 (r : Model) : Yes (asgn r) (seeds 22417) :=
  moveClause r 22417 (sparseMask 0x24131ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq6699 r) rfl
  let h1 := neg h (eq290 r) rfl
  h0.1 h1

theorem seed22418 (r : Model) : Yes (asgn r) (seeds 22418) :=
  moveClause r 22418 (sparseMask 0x23f31ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq6699 r) rfl
  let h1 := neg h (eq289 r) rfl
  h0.2.1 h1

theorem seed22419 (r : Model) : Yes (asgn r) (seeds 22419) :=
  moveClause r 22419 (sparseMask 0x23d31ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq6699 r) rfl
  let h1 := neg h (eq288 r) rfl
  h0.2.2.1 h1

theorem seed22420 (r : Model) : Yes (asgn r) (seeds 22420) :=
  moveClause r 22420 (sparseMask 0x23b31ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq6699 r) rfl
  let h1 := neg h (eq287 r) rfl
  h0.2.2.2.1 h1

theorem seed22421 (r : Model) : Yes (asgn r) (seeds 22421) :=
  moveClause r 22421 (sparseMask 0x23931ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq6699 r) rfl
  let h1 := neg h (eq286 r) rfl
  h0.2.2.2.2 h1

theorem seed22422 (r : Model) : Yes (asgn r) (seeds 22422) :=
  moveClause r 22422 (sparseMask 0x23a023c023e024002423200) (by decide +kernel) fun h =>
  let h0 := pos h (eq6699 r) rfl
  let h1 := pos h (eq290 r) rfl
  let h2 := pos h (eq289 r) rfl
  let h3 := pos h (eq288 r) rfl
  let h4 := pos h (eq287 r) rfl
  let h5 := pos h (eq286 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22423 (r : Model) : Yes (asgn r) (seeds 22423) :=
  moveClause r 22423 (sparseMask 0x34d3201) (by decide +kernel) fun h =>
  let h0 := neg h (eq6700 r) rfl
  let h1 := neg h (eq424 r) rfl
  h0.2.1 h1

theorem seed22424 (r : Model) : Yes (asgn r) (seeds 22424) :=
  moveClause r 22424 (sparseMask 0x34b3201) (by decide +kernel) fun h =>
  let h0 := neg h (eq6700 r) rfl
  let h1 := neg h (eq423 r) rfl
  h0.2.2.1 h1

theorem seed22425 (r : Model) : Yes (asgn r) (seeds 22425) :=
  moveClause r 22425 (sparseMask 0x3493201) (by decide +kernel) fun h =>
  let h0 := neg h (eq6700 r) rfl
  let h1 := neg h (eq422 r) rfl
  h0.2.2.2.1 h1

theorem seed22426 (r : Model) : Yes (asgn r) (seeds 22426) :=
  moveClause r 22426 (sparseMask 0x3473201) (by decide +kernel) fun h =>
  let h0 := neg h (eq6700 r) rfl
  let h1 := neg h (eq421 r) rfl
  h0.2.2.2.2 h1

theorem seed22427 (r : Model) : Yes (asgn r) (seeds 22427) :=
  moveClause r 22427 (sparseMask 0x348034a034c034e03503202) (by decide +kernel) fun h =>
  let h0 := pos h (eq6700 r) rfl
  let h1 := pos h (eq425 r) rfl
  let h2 := pos h (eq424 r) rfl
  let h3 := pos h (eq423 r) rfl
  let h4 := pos h (eq422 r) rfl
  let h5 := pos h (eq421 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22428 (r : Model) : Yes (asgn r) (seeds 22428) :=
  moveClause r 22428 (sparseMask 0x53c053e0540054205443204) (by decide +kernel) fun h =>
  let h0 := pos h (eq6701 r) rfl
  let h1 := pos h (eq675 r) rfl
  let h2 := pos h (eq674 r) rfl
  let h3 := pos h (eq673 r) rfl
  let h4 := pos h (eq672 r) rfl
  let h5 := pos h (eq671 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22429 (r : Model) : Yes (asgn r) (seeds 22429) :=
  moveClause r 22429 (sparseMask 0x55d3205) (by decide +kernel) fun h =>
  let h0 := neg h (eq6702 r) rfl
  let h1 := neg h (eq688 r) rfl
  h0.2.1 h1

theorem seed22430 (r : Model) : Yes (asgn r) (seeds 22430) :=
  moveClause r 22430 (sparseMask 0x55b3205) (by decide +kernel) fun h =>
  let h0 := neg h (eq6702 r) rfl
  let h1 := neg h (eq687 r) rfl
  h0.2.2.1 h1

theorem seed22431 (r : Model) : Yes (asgn r) (seeds 22431) :=
  moveClause r 22431 (sparseMask 0x5593205) (by decide +kernel) fun h =>
  let h0 := neg h (eq6702 r) rfl
  let h1 := neg h (eq686 r) rfl
  h0.2.2.2.1 h1

theorem seed22432 (r : Model) : Yes (asgn r) (seeds 22432) :=
  moveClause r 22432 (sparseMask 0x558055a055c055e05603206) (by decide +kernel) fun h =>
  let h0 := pos h (eq6702 r) rfl
  let h1 := pos h (eq689 r) rfl
  let h2 := pos h (eq688 r) rfl
  let h3 := pos h (eq687 r) rfl
  let h4 := pos h (eq686 r) rfl
  let h5 := pos h (eq685 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22433 (r : Model) : Yes (asgn r) (seeds 22433) :=
  moveClause r 22433 (sparseMask 0x25c025e0260026202643208) (by decide +kernel) fun h =>
  let h0 := pos h (eq6703 r) rfl
  let h1 := pos h (eq307 r) rfl
  let h2 := pos h (eq306 r) rfl
  let h3 := pos h (eq305 r) rfl
  let h4 := pos h (eq304 r) rfl
  let h5 := pos h (eq303 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22434 (r : Model) : Yes (asgn r) (seeds 22434) :=
  moveClause r 22434 (sparseMask 0x36a036c036e03700372320a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6704 r) rfl
  let h1 := pos h (eq442 r) rfl
  let h2 := pos h (eq441 r) rfl
  let h3 := pos h (eq440 r) rfl
  let h4 := pos h (eq439 r) rfl
  let h5 := pos h (eq438 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22436 (r : Model) : Yes (asgn r) (seeds 22436) :=
  moveClause r 22436 (sparseMask 0x639320b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6705 r) rfl
  let h1 := neg h (eq798 r) rfl
  h0.1 h1

theorem seed22437 (r : Model) : Yes (asgn r) (seeds 22437) :=
  moveClause r 22437 (sparseMask 0x637320b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6705 r) rfl
  let h1 := neg h (eq797 r) rfl
  h0.2.1 h1

theorem seed22438 (r : Model) : Yes (asgn r) (seeds 22438) :=
  moveClause r 22438 (sparseMask 0x635320b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6705 r) rfl
  let h1 := neg h (eq796 r) rfl
  h0.2.2.1 h1

theorem seed22439 (r : Model) : Yes (asgn r) (seeds 22439) :=
  moveClause r 22439 (sparseMask 0x633320b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6705 r) rfl
  let h1 := neg h (eq795 r) rfl
  h0.2.2.2 h1

theorem seed22440 (r : Model) : Yes (asgn r) (seeds 22440) :=
  moveClause r 22440 (sparseMask 0x63406360638063a320c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6705 r) rfl
  let h1 := pos h (eq798 r) rfl
  let h2 := pos h (eq797 r) rfl
  let h3 := pos h (eq796 r) rfl
  let h4 := pos h (eq795 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22441 (r : Model) : Yes (asgn r) (seeds 22441) :=
  moveClause r 22441 (sparseMask 0x64c064e06500652320e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6706 r) rfl
  let h1 := pos h (eq810 r) rfl
  let h2 := pos h (eq809 r) rfl
  let h3 := pos h (eq808 r) rfl
  let h4 := pos h (eq807 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22442 (r : Model) : Yes (asgn r) (seeds 22442) :=
  moveClause r 22442 (sparseMask 0x27b320f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6707 r) rfl
  let h1 := neg h (eq319 r) rfl
  h0.2.1 h1

theorem seed22443 (r : Model) : Yes (asgn r) (seeds 22443) :=
  moveClause r 22443 (sparseMask 0x279320f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6707 r) rfl
  let h1 := neg h (eq318 r) rfl
  h0.2.2.1 h1

theorem seed22444 (r : Model) : Yes (asgn r) (seeds 22444) :=
  moveClause r 22444 (sparseMask 0x278027a027c027e3210) (by decide +kernel) fun h =>
  let h0 := pos h (eq6707 r) rfl
  let h1 := pos h (eq320 r) rfl
  let h2 := pos h (eq319 r) rfl
  let h3 := pos h (eq318 r) rfl
  let h4 := pos h (eq317 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22445 (r : Model) : Yes (asgn r) (seeds 22445) :=
  moveClause r 22445 (sparseMask 0x3893211) (by decide +kernel) fun h =>
  let h0 := neg h (eq6708 r) rfl
  let h1 := neg h (eq454 r) rfl
  h0.2.1 h1

theorem seed22446 (r : Model) : Yes (asgn r) (seeds 22446) :=
  moveClause r 22446 (sparseMask 0x3873211) (by decide +kernel) fun h =>
  let h0 := neg h (eq6708 r) rfl
  let h1 := neg h (eq453 r) rfl
  h0.2.2.1 h1

theorem seed22447 (r : Model) : Yes (asgn r) (seeds 22447) :=
  moveClause r 22447 (sparseMask 0x3860388038a038c3212) (by decide +kernel) fun h =>
  let h0 := pos h (eq6708 r) rfl
  let h1 := pos h (eq455 r) rfl
  let h2 := pos h (eq454 r) rfl
  let h3 := pos h (eq453 r) rfl
  let h4 := pos h (eq452 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22448 (r : Model) : Yes (asgn r) (seeds 22448) :=
  moveClause r 22448 (sparseMask 0x7100712071407163214) (by decide +kernel) fun h =>
  let h0 := pos h (eq6709 r) rfl
  let h1 := pos h (eq908 r) rfl
  let h2 := pos h (eq907 r) rfl
  let h3 := pos h (eq906 r) rfl
  let h4 := pos h (eq905 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22449 (r : Model) : Yes (asgn r) (seeds 22449) :=
  moveClause r 22449 (sparseMask 0x7293215) (by decide +kernel) fun h =>
  let h0 := neg h (eq6710 r) rfl
  let h1 := neg h (eq918 r) rfl
  h0.2.1 h1

theorem seed22450 (r : Model) : Yes (asgn r) (seeds 22450) :=
  moveClause r 22450 (sparseMask 0x7273215) (by decide +kernel) fun h =>
  let h0 := neg h (eq6710 r) rfl
  let h1 := neg h (eq917 r) rfl
  h0.2.2.1 h1

theorem seed22451 (r : Model) : Yes (asgn r) (seeds 22451) :=
  moveClause r 22451 (sparseMask 0x7260728072a072c3216) (by decide +kernel) fun h =>
  let h0 := pos h (eq6710 r) rfl
  let h1 := pos h (eq919 r) rfl
  let h2 := pos h (eq918 r) rfl
  let h3 := pos h (eq917 r) rfl
  let h4 := pos h (eq916 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22452 (r : Model) : Yes (asgn r) (seeds 22452) :=
  moveClause r 22452 (sparseMask 0x292029402963218) (by decide +kernel) fun h =>
  let h0 := pos h (eq6711 r) rfl
  let h1 := pos h (eq332 r) rfl
  let h2 := pos h (eq331 r) rfl
  let h3 := pos h (eq330 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22453 (r : Model) : Yes (asgn r) (seeds 22453) :=
  moveClause r 22453 (sparseMask 0x3a003a203a4321a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6712 r) rfl
  let h1 := pos h (eq467 r) rfl
  let h2 := pos h (eq466 r) rfl
  let h3 := pos h (eq465 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22455 (r : Model) : Yes (asgn r) (seeds 22455) :=
  moveClause r 22455 (sparseMask 0x7d607d807da07dc321c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6713 r) rfl
  let h1 := pos h (eq1007 r) rfl
  let h2 := pos h (eq1006 r) rfl
  let h3 := pos h (eq1005 r) rfl
  let h4 := pos h (eq1004 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22456 (r : Model) : Yes (asgn r) (seeds 22456) :=
  moveClause r 22456 (sparseMask 0x7ea07ec07ee07f0321e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6714 r) rfl
  let h1 := pos h (eq1017 r) rfl
  let h2 := pos h (eq1016 r) rfl
  let h3 := pos h (eq1015 r) rfl
  let h4 := pos h (eq1014 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22457 (r : Model) : Yes (asgn r) (seeds 22457) :=
  moveClause r 22457 (sparseMask 0x2aa02ac3220) (by decide +kernel) fun h =>
  let h0 := pos h (eq6715 r) rfl
  let h1 := pos h (eq343 r) rfl
  let h2 := pos h (eq342 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22458 (r : Model) : Yes (asgn r) (seeds 22458) :=
  moveClause r 22458 (sparseMask 0x3b803ba3222) (by decide +kernel) fun h =>
  let h0 := pos h (eq6716 r) rfl
  let h1 := pos h (eq478 r) rfl
  let h2 := pos h (eq477 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22459 (r : Model) : Yes (asgn r) (seeds 22459) :=
  moveClause r 22459 (sparseMask 0x8860888088a088c3224) (by decide +kernel) fun h =>
  let h0 := pos h (eq6717 r) rfl
  let h1 := pos h (eq1095 r) rfl
  let h2 := pos h (eq1094 r) rfl
  let h3 := pos h (eq1093 r) rfl
  let h4 := pos h (eq1092 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22460 (r : Model) : Yes (asgn r) (seeds 22460) :=
  moveClause r 22460 (sparseMask 0x898089a089c089e3226) (by decide +kernel) fun h =>
  let h0 := pos h (eq6718 r) rfl
  let h1 := pos h (eq1104 r) rfl
  let h2 := pos h (eq1103 r) rfl
  let h3 := pos h (eq1102 r) rfl
  let h4 := pos h (eq1101 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22462 (r : Model) : Yes (asgn r) (seeds 22462) :=
  moveClause r 22462 (sparseMask 0x918091a091c091e3228) (by decide +kernel) fun h =>
  let h0 := pos h (eq6719 r) rfl
  let h1 := pos h (eq1168 r) rfl
  let h2 := pos h (eq1167 r) rfl
  let h3 := pos h (eq1166 r) rfl
  let h4 := pos h (eq1165 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22463 (r : Model) : Yes (asgn r) (seeds 22463) :=
  moveClause r 22463 (sparseMask 0x9260928092a092c322a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6720 r) rfl
  let h1 := pos h (eq1175 r) rfl
  let h2 := pos h (eq1174 r) rfl
  let h3 := pos h (eq1173 r) rfl
  let h4 := pos h (eq1172 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22473 (r : Model) : Yes (asgn r) (seeds 22473) :=
  moveClause r 22473 (sparseMask 0x328032a032c032e0330322c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6721 r) rfl
  let h1 := pos h (eq409 r) rfl
  let h2 := pos h (eq408 r) rfl
  let h3 := pos h (eq407 r) rfl
  let h4 := pos h (eq406 r) rfl
  let h5 := pos h (eq405 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22474 (r : Model) : Yes (asgn r) (seeds 22474) :=
  moveClause r 22474 (sparseMask 0x21f322d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6722 r) rfl
  let h1 := neg h (eq273 r) rfl
  h0.2.1 h1

theorem seed22475 (r : Model) : Yes (asgn r) (seeds 22475) :=
  moveClause r 22475 (sparseMask 0x21b322d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6722 r) rfl
  let h1 := neg h (eq271 r) rfl
  h0.2.2.2.1 h1

theorem seed22476 (r : Model) : Yes (asgn r) (seeds 22476) :=
  moveClause r 22476 (sparseMask 0x21a021c021e02200222322e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6722 r) rfl
  let h1 := pos h (eq274 r) rfl
  let h2 := pos h (eq273 r) rfl
  let h3 := pos h (eq272 r) rfl
  let h4 := pos h (eq271 r) rfl
  let h5 := pos h (eq270 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22478 (r : Model) : Yes (asgn r) (seeds 22478) :=
  moveClause r 22478 (sparseMask 0x579322f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6723 r) rfl
  let h1 := neg h (eq702 r) rfl
  h0.2.2.1 h1

theorem seed22479 (r : Model) : Yes (asgn r) (seeds 22479) :=
  moveClause r 22479 (sparseMask 0x577322f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6723 r) rfl
  let h1 := neg h (eq701 r) rfl
  h0.2.2.2.1 h1

theorem seed22480 (r : Model) : Yes (asgn r) (seeds 22480) :=
  moveClause r 22480 (sparseMask 0x575322f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6723 r) rfl
  let h1 := neg h (eq700 r) rfl
  h0.2.2.2.2 h1

theorem seed22481 (r : Model) : Yes (asgn r) (seeds 22481) :=
  moveClause r 22481 (sparseMask 0x5760578057a057c057e3230) (by decide +kernel) fun h =>
  let h0 := pos h (eq6723 r) rfl
  let h1 := pos h (eq704 r) rfl
  let h2 := pos h (eq703 r) rfl
  let h3 := pos h (eq702 r) rfl
  let h4 := pos h (eq701 r) rfl
  let h5 := pos h (eq700 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22482 (r : Model) : Yes (asgn r) (seeds 22482) :=
  moveClause r 22482 (sparseMask 0x47404760478047a047c3232) (by decide +kernel) fun h =>
  let h0 := pos h (eq6724 r) rfl
  let h1 := pos h (eq575 r) rfl
  let h2 := pos h (eq574 r) rfl
  let h3 := pos h (eq573 r) rfl
  let h4 := pos h (eq572 r) rfl
  let h5 := pos h (eq571 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22483 (r : Model) : Yes (asgn r) (seeds 22483) :=
  moveClause r 22483 (sparseMask 0x73e0740074207443234) (by decide +kernel) fun h =>
  let h0 := pos h (eq6725 r) rfl
  let h1 := pos h (eq931 r) rfl
  let h2 := pos h (eq930 r) rfl
  let h3 := pos h (eq929 r) rfl
  let h4 := pos h (eq928 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22485 (r : Model) : Yes (asgn r) (seeds 22485) :=
  moveClause r 22485 (sparseMask 0x8000802080408063236) (by decide +kernel) fun h =>
  let h0 := pos h (eq6726 r) rfl
  let h1 := pos h (eq1028 r) rfl
  let h2 := pos h (eq1027 r) rfl
  let h3 := pos h (eq1026 r) rfl
  let h4 := pos h (eq1025 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22487 (r : Model) : Yes (asgn r) (seeds 22487) :=
  moveClause r 22487 (sparseMask 0x8ac08ae08b008b23238) (by decide +kernel) fun h =>
  let h0 := pos h (eq6727 r) rfl
  let h1 := pos h (eq1114 r) rfl
  let h2 := pos h (eq1113 r) rfl
  let h3 := pos h (eq1112 r) rfl
  let h4 := pos h (eq1111 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22488 (r : Model) : Yes (asgn r) (seeds 22488) :=
  moveClause r 22488 (sparseMask 0x9393239) (by decide +kernel) fun h =>
  let h0 := neg h (eq6728 r) rfl
  let h1 := neg h (eq1182 r) rfl
  h0.2.1 h1

theorem seed22489 (r : Model) : Yes (asgn r) (seeds 22489) :=
  moveClause r 22489 (sparseMask 0x9373239) (by decide +kernel) fun h =>
  let h0 := neg h (eq6728 r) rfl
  let h1 := neg h (eq1181 r) rfl
  h0.2.2.1 h1

theorem seed22490 (r : Model) : Yes (asgn r) (seeds 22490) :=
  moveClause r 22490 (sparseMask 0x9353239) (by decide +kernel) fun h =>
  let h0 := neg h (eq6728 r) rfl
  let h1 := neg h (eq1180 r) rfl
  h0.2.2.2 h1

theorem seed22491 (r : Model) : Yes (asgn r) (seeds 22491) :=
  moveClause r 22491 (sparseMask 0x9360938093a093c323a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6728 r) rfl
  let h1 := pos h (eq1183 r) rfl
  let h2 := pos h (eq1182 r) rfl
  let h3 := pos h (eq1181 r) rfl
  let h4 := pos h (eq1180 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22493 (r : Model) : Yes (asgn r) (seeds 22493) :=
  moveClause r 22493 (sparseMask 0x9a209a409a609a8323c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6729 r) rfl
  let h1 := pos h (eq1237 r) rfl
  let h2 := pos h (eq1236 r) rfl
  let h3 := pos h (eq1235 r) rfl
  let h4 := pos h (eq1234 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22495 (r : Model) : Yes (asgn r) (seeds 22495) :=
  moveClause r 22495 (sparseMask 0x326032a032c032e0330323e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6730 r) rfl
  let h1 := pos h (eq409 r) rfl
  let h2 := pos h (eq408 r) rfl
  let h3 := pos h (eq407 r) rfl
  let h4 := pos h (eq406 r) rfl
  let h5 := pos h (eq404 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22496 (r : Model) : Yes (asgn r) (seeds 22496) :=
  moveClause r 22496 (sparseMask 0x21d323f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6731 r) rfl
  let h1 := neg h (eq272 r) rfl
  h0.2.2.1 h1

theorem seed22497 (r : Model) : Yes (asgn r) (seeds 22497) :=
  moveClause r 22497 (sparseMask 0x21b323f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6731 r) rfl
  let h1 := neg h (eq271 r) rfl
  h0.2.2.2.1 h1

theorem seed22498 (r : Model) : Yes (asgn r) (seeds 22498) :=
  moveClause r 22498 (sparseMask 0x218021c021e022002223240) (by decide +kernel) fun h =>
  let h0 := pos h (eq6731 r) rfl
  let h1 := pos h (eq274 r) rfl
  let h2 := pos h (eq273 r) rfl
  let h3 := pos h (eq272 r) rfl
  let h4 := pos h (eq271 r) rfl
  let h5 := pos h (eq269 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

end ElevenFiveSAT
