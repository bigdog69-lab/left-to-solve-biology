import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed24120 (r : Model) : Yes (asgn r) (seeds 24120) :=
  moveClause r 24120 (sparseMask 0x918091c091e364e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7250 r) rfl
  let h1 := pos h (eq1168 r) rfl
  let h2 := pos h (eq1167 r) rfl
  let h3 := pos h (eq1165 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24131 (r : Model) : Yes (asgn r) (seeds 24131) :=
  moveClause r 24131 (sparseMask 0x45004560458045a3650) (by decide +kernel) fun h =>
  let h0 := pos h (eq7251 r) rfl
  let h1 := pos h (eq558 r) rfl
  let h2 := pos h (eq557 r) rfl
  let h3 := pos h (eq556 r) rfl
  let h4 := pos h (eq553 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24132 (r : Model) : Yes (asgn r) (seeds 24132) :=
  moveClause r 24132 (sparseMask 0x3513651) (by decide +kernel) fun h =>
  let h0 := neg h (eq7252 r) rfl
  let h1 := neg h (eq426 r) rfl
  h0.1 h1

theorem seed24133 (r : Model) : Yes (asgn r) (seeds 24133) :=
  moveClause r 24133 (sparseMask 0x348034e035003523652) (by decide +kernel) fun h =>
  let h0 := pos h (eq7252 r) rfl
  let h1 := pos h (eq426 r) rfl
  let h2 := pos h (eq425 r) rfl
  let h3 := pos h (eq424 r) rfl
  let h4 := pos h (eq421 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24134 (r : Model) : Yes (asgn r) (seeds 24134) :=
  moveClause r 24134 (sparseMask 0x558055e056005623654) (by decide +kernel) fun h =>
  let h0 := pos h (eq7253 r) rfl
  let h1 := pos h (eq690 r) rfl
  let h2 := pos h (eq689 r) rfl
  let h3 := pos h (eq688 r) rfl
  let h4 := pos h (eq685 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24135 (r : Model) : Yes (asgn r) (seeds 24135) :=
  moveClause r 24135 (sparseMask 0x36a0370037203743656) (by decide +kernel) fun h =>
  let h0 := pos h (eq7254 r) rfl
  let h1 := pos h (eq443 r) rfl
  let h2 := pos h (eq442 r) rfl
  let h3 := pos h (eq441 r) rfl
  let h4 := pos h (eq438 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24136 (r : Model) : Yes (asgn r) (seeds 24136) :=
  moveClause r 24136 (sparseMask 0x650065206543658) (by decide +kernel) fun h =>
  let h0 := pos h (eq7255 r) rfl
  let h1 := pos h (eq811 r) rfl
  let h2 := pos h (eq810 r) rfl
  let h3 := pos h (eq809 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24137 (r : Model) : Yes (asgn r) (seeds 24137) :=
  moveClause r 24137 (sparseMask 0x38a038c038e365a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7256 r) rfl
  let h1 := pos h (eq456 r) rfl
  let h2 := pos h (eq455 r) rfl
  let h3 := pos h (eq454 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24139 (r : Model) : Yes (asgn r) (seeds 24139) :=
  moveClause r 24139 (sparseMask 0x898089e08a0365c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7257 r) rfl
  let h1 := pos h (eq1105 r) rfl
  let h2 := pos h (eq1104 r) rfl
  let h3 := pos h (eq1101 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24141 (r : Model) : Yes (asgn r) (seeds 24141) :=
  moveClause r 24141 (sparseMask 0x926092c092e365e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7258 r) rfl
  let h1 := pos h (eq1176 r) rfl
  let h2 := pos h (eq1175 r) rfl
  let h3 := pos h (eq1172 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24143 (r : Model) : Yes (asgn r) (seeds 24143) :=
  moveClause r 24143 (sparseMask 0x994099a099c3660) (by decide +kernel) fun h =>
  let h0 := pos h (eq7259 r) rfl
  let h1 := pos h (eq1231 r) rfl
  let h2 := pos h (eq1230 r) rfl
  let h3 := pos h (eq1227 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24144 (r : Model) : Yes (asgn r) (seeds 24144) :=
  moveClause r 24144 (sparseMask 0x45004540458045a3662) (by decide +kernel) fun h =>
  let h0 := pos h (eq7260 r) rfl
  let h1 := pos h (eq558 r) rfl
  let h2 := pos h (eq557 r) rfl
  let h3 := pos h (eq555 r) rfl
  let h4 := pos h (eq553 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24145 (r : Model) : Yes (asgn r) (seeds 24145) :=
  moveClause r 24145 (sparseMask 0x348034c035003523664) (by decide +kernel) fun h =>
  let h0 := pos h (eq7261 r) rfl
  let h1 := pos h (eq426 r) rfl
  let h2 := pos h (eq425 r) rfl
  let h3 := pos h (eq423 r) rfl
  let h4 := pos h (eq421 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24146 (r : Model) : Yes (asgn r) (seeds 24146) :=
  moveClause r 24146 (sparseMask 0x558055c056005623666) (by decide +kernel) fun h =>
  let h0 := pos h (eq7262 r) rfl
  let h1 := pos h (eq690 r) rfl
  let h2 := pos h (eq689 r) rfl
  let h3 := pos h (eq687 r) rfl
  let h4 := pos h (eq685 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24147 (r : Model) : Yes (asgn r) (seeds 24147) :=
  moveClause r 24147 (sparseMask 0x36a036e037203743668) (by decide +kernel) fun h =>
  let h0 := pos h (eq7263 r) rfl
  let h1 := pos h (eq443 r) rfl
  let h2 := pos h (eq442 r) rfl
  let h3 := pos h (eq440 r) rfl
  let h4 := pos h (eq438 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24148 (r : Model) : Yes (asgn r) (seeds 24148) :=
  moveClause r 24148 (sparseMask 0x64e06520654366a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7264 r) rfl
  let h1 := pos h (eq811 r) rfl
  let h2 := pos h (eq810 r) rfl
  let h3 := pos h (eq808 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24149 (r : Model) : Yes (asgn r) (seeds 24149) :=
  moveClause r 24149 (sparseMask 0x388038c038e366c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7265 r) rfl
  let h1 := pos h (eq456 r) rfl
  let h2 := pos h (eq455 r) rfl
  let h3 := pos h (eq453 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24150 (r : Model) : Yes (asgn r) (seeds 24150) :=
  moveClause r 24150 (sparseMask 0x7ea07f007f2366e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7266 r) rfl
  let h1 := pos h (eq1018 r) rfl
  let h2 := pos h (eq1017 r) rfl
  let h3 := pos h (eq1014 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24151 (r : Model) : Yes (asgn r) (seeds 24151) :=
  moveClause r 24151 (sparseMask 0x926092a092e3670) (by decide +kernel) fun h =>
  let h0 := pos h (eq7267 r) rfl
  let h1 := pos h (eq1176 r) rfl
  let h2 := pos h (eq1174 r) rfl
  let h3 := pos h (eq1172 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24152 (r : Model) : Yes (asgn r) (seeds 24152) :=
  moveClause r 24152 (sparseMask 0x9940998099c3672) (by decide +kernel) fun h =>
  let h0 := pos h (eq7268 r) rfl
  let h1 := pos h (eq1231 r) rfl
  let h2 := pos h (eq1229 r) rfl
  let h3 := pos h (eq1227 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24154 (r : Model) : Yes (asgn r) (seeds 24154) :=
  moveClause r 24154 (sparseMask 0x45004540456045a3674) (by decide +kernel) fun h =>
  let h0 := pos h (eq7269 r) rfl
  let h1 := pos h (eq558 r) rfl
  let h2 := pos h (eq556 r) rfl
  let h3 := pos h (eq555 r) rfl
  let h4 := pos h (eq553 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24155 (r : Model) : Yes (asgn r) (seeds 24155) :=
  moveClause r 24155 (sparseMask 0x348034c034e03523676) (by decide +kernel) fun h =>
  let h0 := pos h (eq7270 r) rfl
  let h1 := pos h (eq426 r) rfl
  let h2 := pos h (eq424 r) rfl
  let h3 := pos h (eq423 r) rfl
  let h4 := pos h (eq421 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24156 (r : Model) : Yes (asgn r) (seeds 24156) :=
  moveClause r 24156 (sparseMask 0x558055c055e05623678) (by decide +kernel) fun h =>
  let h0 := pos h (eq7271 r) rfl
  let h1 := pos h (eq690 r) rfl
  let h2 := pos h (eq688 r) rfl
  let h3 := pos h (eq687 r) rfl
  let h4 := pos h (eq685 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24157 (r : Model) : Yes (asgn r) (seeds 24157) :=
  moveClause r 24157 (sparseMask 0x36a036e03700374367a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7272 r) rfl
  let h1 := pos h (eq443 r) rfl
  let h2 := pos h (eq441 r) rfl
  let h3 := pos h (eq440 r) rfl
  let h4 := pos h (eq438 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24159 (r : Model) : Yes (asgn r) (seeds 24159) :=
  moveClause r 24159 (sparseMask 0x64e06500654367c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7273 r) rfl
  let h1 := pos h (eq811 r) rfl
  let h2 := pos h (eq809 r) rfl
  let h3 := pos h (eq808 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24160 (r : Model) : Yes (asgn r) (seeds 24160) :=
  moveClause r 24160 (sparseMask 0x388038a038e367e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7274 r) rfl
  let h1 := pos h (eq456 r) rfl
  let h2 := pos h (eq454 r) rfl
  let h3 := pos h (eq453 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24161 (r : Model) : Yes (asgn r) (seeds 24161) :=
  moveClause r 24161 (sparseMask 0x7ea07ee07f23680) (by decide +kernel) fun h =>
  let h0 := pos h (eq7275 r) rfl
  let h1 := pos h (eq1018 r) rfl
  let h2 := pos h (eq1016 r) rfl
  let h3 := pos h (eq1014 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24162 (r : Model) : Yes (asgn r) (seeds 24162) :=
  moveClause r 24162 (sparseMask 0x898089c08a03682) (by decide +kernel) fun h =>
  let h0 := pos h (eq7276 r) rfl
  let h1 := pos h (eq1105 r) rfl
  let h2 := pos h (eq1103 r) rfl
  let h3 := pos h (eq1101 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24163 (r : Model) : Yes (asgn r) (seeds 24163) :=
  moveClause r 24163 (sparseMask 0x9940998099a3684) (by decide +kernel) fun h =>
  let h0 := pos h (eq7277 r) rfl
  let h1 := pos h (eq1230 r) rfl
  let h2 := pos h (eq1229 r) rfl
  let h3 := pos h (eq1227 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24165 (r : Model) : Yes (asgn r) (seeds 24165) :=
  moveClause r 24165 (sparseMask 0x4500454045604583686) (by decide +kernel) fun h =>
  let h0 := pos h (eq7278 r) rfl
  let h1 := pos h (eq557 r) rfl
  let h2 := pos h (eq556 r) rfl
  let h3 := pos h (eq555 r) rfl
  let h4 := pos h (eq553 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24166 (r : Model) : Yes (asgn r) (seeds 24166) :=
  moveClause r 24166 (sparseMask 0x348034c034e03503688) (by decide +kernel) fun h =>
  let h0 := pos h (eq7279 r) rfl
  let h1 := pos h (eq425 r) rfl
  let h2 := pos h (eq424 r) rfl
  let h3 := pos h (eq423 r) rfl
  let h4 := pos h (eq421 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24167 (r : Model) : Yes (asgn r) (seeds 24167) :=
  moveClause r 24167 (sparseMask 0x558055c055e0560368a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7280 r) rfl
  let h1 := pos h (eq689 r) rfl
  let h2 := pos h (eq688 r) rfl
  let h3 := pos h (eq687 r) rfl
  let h4 := pos h (eq685 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24168 (r : Model) : Yes (asgn r) (seeds 24168) :=
  moveClause r 24168 (sparseMask 0x36a036e03700372368c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7281 r) rfl
  let h1 := pos h (eq442 r) rfl
  let h2 := pos h (eq441 r) rfl
  let h3 := pos h (eq440 r) rfl
  let h4 := pos h (eq438 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24170 (r : Model) : Yes (asgn r) (seeds 24170) :=
  moveClause r 24170 (sparseMask 0x64e06500652368e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7282 r) rfl
  let h1 := pos h (eq810 r) rfl
  let h2 := pos h (eq809 r) rfl
  let h3 := pos h (eq808 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24171 (r : Model) : Yes (asgn r) (seeds 24171) :=
  moveClause r 24171 (sparseMask 0x388038a038c3690) (by decide +kernel) fun h =>
  let h0 := pos h (eq7283 r) rfl
  let h1 := pos h (eq455 r) rfl
  let h2 := pos h (eq454 r) rfl
  let h3 := pos h (eq453 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24172 (r : Model) : Yes (asgn r) (seeds 24172) :=
  moveClause r 24172 (sparseMask 0x7ea07ee07f03692) (by decide +kernel) fun h =>
  let h0 := pos h (eq7284 r) rfl
  let h1 := pos h (eq1017 r) rfl
  let h2 := pos h (eq1016 r) rfl
  let h3 := pos h (eq1014 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24174 (r : Model) : Yes (asgn r) (seeds 24174) :=
  moveClause r 24174 (sparseMask 0x898089c089e3694) (by decide +kernel) fun h =>
  let h0 := pos h (eq7285 r) rfl
  let h1 := pos h (eq1104 r) rfl
  let h2 := pos h (eq1103 r) rfl
  let h3 := pos h (eq1101 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24175 (r : Model) : Yes (asgn r) (seeds 24175) :=
  moveClause r 24175 (sparseMask 0x926092a092c3696) (by decide +kernel) fun h =>
  let h0 := pos h (eq7286 r) rfl
  let h1 := pos h (eq1175 r) rfl
  let h2 := pos h (eq1174 r) rfl
  let h3 := pos h (eq1172 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24188 (r : Model) : Yes (asgn r) (seeds 24188) :=
  moveClause r 24188 (sparseMask 0x574057a057c057e3698) (by decide +kernel) fun h =>
  let h0 := pos h (eq7287 r) rfl
  let h1 := pos h (eq704 r) rfl
  let h2 := pos h (eq703 r) rfl
  let h3 := pos h (eq702 r) rfl
  let h4 := pos h (eq699 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24189 (r : Model) : Yes (asgn r) (seeds 24189) :=
  moveClause r 24189 (sparseMask 0x4720478047a047c369a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7288 r) rfl
  let h1 := pos h (eq575 r) rfl
  let h2 := pos h (eq574 r) rfl
  let h3 := pos h (eq573 r) rfl
  let h4 := pos h (eq570 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24190 (r : Model) : Yes (asgn r) (seeds 24190) :=
  moveClause r 24190 (sparseMask 0x668066a066c369c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7289 r) rfl
  let h1 := pos h (eq823 r) rfl
  let h2 := pos h (eq822 r) rfl
  let h3 := pos h (eq821 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24191 (r : Model) : Yes (asgn r) (seeds 24191) :=
  moveClause r 24191 (sparseMask 0x49204940496369e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7290 r) rfl
  let h1 := pos h (eq588 r) rfl
  let h2 := pos h (eq587 r) rfl
  let h3 := pos h (eq586 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24192 (r : Model) : Yes (asgn r) (seeds 24192) :=
  moveClause r 24192 (sparseMask 0x8aa08b008b236a0) (by decide +kernel) fun h =>
  let h0 := pos h (eq7291 r) rfl
  let h1 := pos h (eq1114 r) rfl
  let h2 := pos h (eq1113 r) rfl
  let h3 := pos h (eq1110 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24193 (r : Model) : Yes (asgn r) (seeds 24193) :=
  moveClause r 24193 (sparseMask 0x934093a093c36a2) (by decide +kernel) fun h =>
  let h0 := pos h (eq7292 r) rfl
  let h1 := pos h (eq1183 r) rfl
  let h2 := pos h (eq1182 r) rfl
  let h3 := pos h (eq1179 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24194 (r : Model) : Yes (asgn r) (seeds 24194) :=
  moveClause r 24194 (sparseMask 0x9a009a609a836a4) (by decide +kernel) fun h =>
  let h0 := pos h (eq7293 r) rfl
  let h1 := pos h (eq1237 r) rfl
  let h2 := pos h (eq1236 r) rfl
  let h3 := pos h (eq1233 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24196 (r : Model) : Yes (asgn r) (seeds 24196) :=
  moveClause r 24196 (sparseMask 0x5740578057c057e36a6) (by decide +kernel) fun h =>
  let h0 := pos h (eq7294 r) rfl
  let h1 := pos h (eq704 r) rfl
  let h2 := pos h (eq703 r) rfl
  let h3 := pos h (eq701 r) rfl
  let h4 := pos h (eq699 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24197 (r : Model) : Yes (asgn r) (seeds 24197) :=
  moveClause r 24197 (sparseMask 0x4720476047a047c36a8) (by decide +kernel) fun h =>
  let h0 := pos h (eq7295 r) rfl
  let h1 := pos h (eq575 r) rfl
  let h2 := pos h (eq574 r) rfl
  let h3 := pos h (eq572 r) rfl
  let h4 := pos h (eq570 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24198 (r : Model) : Yes (asgn r) (seeds 24198) :=
  moveClause r 24198 (sparseMask 0x666066a066c36aa) (by decide +kernel) fun h =>
  let h0 := pos h (eq7296 r) rfl
  let h1 := pos h (eq823 r) rfl
  let h2 := pos h (eq822 r) rfl
  let h3 := pos h (eq820 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24199 (r : Model) : Yes (asgn r) (seeds 24199) :=
  moveClause r 24199 (sparseMask 0x4900494049636ac) (by decide +kernel) fun h =>
  let h0 := pos h (eq7297 r) rfl
  let h1 := pos h (eq588 r) rfl
  let h2 := pos h (eq587 r) rfl
  let h3 := pos h (eq585 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24200 (r : Model) : Yes (asgn r) (seeds 24200) :=
  moveClause r 24200 (sparseMask 0x7fe0804080636ae) (by decide +kernel) fun h =>
  let h0 := pos h (eq7298 r) rfl
  let h1 := pos h (eq1028 r) rfl
  let h2 := pos h (eq1027 r) rfl
  let h3 := pos h (eq1024 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24202 (r : Model) : Yes (asgn r) (seeds 24202) :=
  moveClause r 24202 (sparseMask 0x9340938093c36b0) (by decide +kernel) fun h =>
  let h0 := pos h (eq7299 r) rfl
  let h1 := pos h (eq1183 r) rfl
  let h2 := pos h (eq1181 r) rfl
  let h3 := pos h (eq1179 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24204 (r : Model) : Yes (asgn r) (seeds 24204) :=
  moveClause r 24204 (sparseMask 0x9a009a409a836b2) (by decide +kernel) fun h =>
  let h0 := pos h (eq7300 r) rfl
  let h1 := pos h (eq1237 r) rfl
  let h2 := pos h (eq1235 r) rfl
  let h3 := pos h (eq1233 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24206 (r : Model) : Yes (asgn r) (seeds 24206) :=
  moveClause r 24206 (sparseMask 0x5740578057a057e36b4) (by decide +kernel) fun h =>
  let h0 := pos h (eq7301 r) rfl
  let h1 := pos h (eq704 r) rfl
  let h2 := pos h (eq702 r) rfl
  let h3 := pos h (eq701 r) rfl
  let h4 := pos h (eq699 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24207 (r : Model) : Yes (asgn r) (seeds 24207) :=
  moveClause r 24207 (sparseMask 0x47204760478047c36b6) (by decide +kernel) fun h =>
  let h0 := pos h (eq7302 r) rfl
  let h1 := pos h (eq575 r) rfl
  let h2 := pos h (eq573 r) rfl
  let h3 := pos h (eq572 r) rfl
  let h4 := pos h (eq570 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24208 (r : Model) : Yes (asgn r) (seeds 24208) :=
  moveClause r 24208 (sparseMask 0x6660668066c36b8) (by decide +kernel) fun h =>
  let h0 := pos h (eq7303 r) rfl
  let h1 := pos h (eq823 r) rfl
  let h2 := pos h (eq821 r) rfl
  let h3 := pos h (eq820 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24209 (r : Model) : Yes (asgn r) (seeds 24209) :=
  moveClause r 24209 (sparseMask 0x4900492049636ba) (by decide +kernel) fun h =>
  let h0 := pos h (eq7304 r) rfl
  let h1 := pos h (eq588 r) rfl
  let h2 := pos h (eq586 r) rfl
  let h3 := pos h (eq585 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24210 (r : Model) : Yes (asgn r) (seeds 24210) :=
  moveClause r 24210 (sparseMask 0x7fe0802080636bc) (by decide +kernel) fun h =>
  let h0 := pos h (eq7305 r) rfl
  let h1 := pos h (eq1028 r) rfl
  let h2 := pos h (eq1026 r) rfl
  let h3 := pos h (eq1024 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24211 (r : Model) : Yes (asgn r) (seeds 24211) :=
  moveClause r 24211 (sparseMask 0x8aa08ae08b236be) (by decide +kernel) fun h =>
  let h0 := pos h (eq7306 r) rfl
  let h1 := pos h (eq1114 r) rfl
  let h2 := pos h (eq1112 r) rfl
  let h3 := pos h (eq1110 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24212 (r : Model) : Yes (asgn r) (seeds 24212) :=
  moveClause r 24212 (sparseMask 0x9a009a409a636c0) (by decide +kernel) fun h =>
  let h0 := pos h (eq7307 r) rfl
  let h1 := pos h (eq1236 r) rfl
  let h2 := pos h (eq1235 r) rfl
  let h3 := pos h (eq1233 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24214 (r : Model) : Yes (asgn r) (seeds 24214) :=
  moveClause r 24214 (sparseMask 0x5740578057a057c36c2) (by decide +kernel) fun h =>
  let h0 := pos h (eq7308 r) rfl
  let h1 := pos h (eq703 r) rfl
  let h2 := pos h (eq702 r) rfl
  let h3 := pos h (eq701 r) rfl
  let h4 := pos h (eq699 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24215 (r : Model) : Yes (asgn r) (seeds 24215) :=
  moveClause r 24215 (sparseMask 0x47204760478047a36c4) (by decide +kernel) fun h =>
  let h0 := pos h (eq7309 r) rfl
  let h1 := pos h (eq574 r) rfl
  let h2 := pos h (eq573 r) rfl
  let h3 := pos h (eq572 r) rfl
  let h4 := pos h (eq570 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24216 (r : Model) : Yes (asgn r) (seeds 24216) :=
  moveClause r 24216 (sparseMask 0x6660668066a36c6) (by decide +kernel) fun h =>
  let h0 := pos h (eq7310 r) rfl
  let h1 := pos h (eq822 r) rfl
  let h2 := pos h (eq821 r) rfl
  let h3 := pos h (eq820 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24217 (r : Model) : Yes (asgn r) (seeds 24217) :=
  moveClause r 24217 (sparseMask 0x4900492049436c8) (by decide +kernel) fun h =>
  let h0 := pos h (eq7311 r) rfl
  let h1 := pos h (eq587 r) rfl
  let h2 := pos h (eq586 r) rfl
  let h3 := pos h (eq585 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24218 (r : Model) : Yes (asgn r) (seeds 24218) :=
  moveClause r 24218 (sparseMask 0x7fe0802080436ca) (by decide +kernel) fun h =>
  let h0 := pos h (eq7312 r) rfl
  let h1 := pos h (eq1027 r) rfl
  let h2 := pos h (eq1026 r) rfl
  let h3 := pos h (eq1024 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24219 (r : Model) : Yes (asgn r) (seeds 24219) :=
  moveClause r 24219 (sparseMask 0x8aa08ae08b036cc) (by decide +kernel) fun h =>
  let h0 := pos h (eq7313 r) rfl
  let h1 := pos h (eq1113 r) rfl
  let h2 := pos h (eq1112 r) rfl
  let h3 := pos h (eq1110 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24220 (r : Model) : Yes (asgn r) (seeds 24220) :=
  moveClause r 24220 (sparseMask 0x9340938093a36ce) (by decide +kernel) fun h =>
  let h0 := pos h (eq7314 r) rfl
  let h1 := pos h (eq1182 r) rfl
  let h2 := pos h (eq1181 r) rfl
  let h3 := pos h (eq1179 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24236 (r : Model) : Yes (asgn r) (seeds 24236) :=
  moveClause r 24236 (sparseMask 0x6800682068436d0) (by decide +kernel) fun h =>
  let h0 := pos h (eq7315 r) rfl
  let h1 := pos h (eq835 r) rfl
  let h2 := pos h (eq834 r) rfl
  let h3 := pos h (eq833 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24237 (r : Model) : Yes (asgn r) (seeds 24237) :=
  moveClause r 24237 (sparseMask 0x5940596059836d2) (by decide +kernel) fun h =>
  let h0 := pos h (eq7316 r) rfl
  let h1 := pos h (eq717 r) rfl
  let h2 := pos h (eq716 r) rfl
  let h3 := pos h (eq715 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24239 (r : Model) : Yes (asgn r) (seeds 24239) :=
  moveClause r 24239 (sparseMask 0x8bc08c208c436d4) (by decide +kernel) fun h =>
  let h0 := pos h (eq7317 r) rfl
  let h1 := pos h (eq1123 r) rfl
  let h2 := pos h (eq1122 r) rfl
  let h3 := pos h (eq1119 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24241 (r : Model) : Yes (asgn r) (seeds 24241) :=
  moveClause r 24241 (sparseMask 0x9420948094a36d6) (by decide +kernel) fun h =>
  let h0 := pos h (eq7318 r) rfl
  let h1 := pos h (eq1190 r) rfl
  let h2 := pos h (eq1189 r) rfl
  let h3 := pos h (eq1186 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24243 (r : Model) : Yes (asgn r) (seeds 24243) :=
  moveClause r 24243 (sparseMask 0x9ac09b209b436d8) (by decide +kernel) fun h =>
  let h0 := pos h (eq7319 r) rfl
  let h1 := pos h (eq1243 r) rfl
  let h2 := pos h (eq1242 r) rfl
  let h3 := pos h (eq1239 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24247 (r : Model) : Yes (asgn r) (seeds 24247) :=
  moveClause r 24247 (sparseMask 0x67e0682068436da) (by decide +kernel) fun h =>
  let h0 := pos h (eq7320 r) rfl
  let h1 := pos h (eq835 r) rfl
  let h2 := pos h (eq834 r) rfl
  let h3 := pos h (eq832 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24248 (r : Model) : Yes (asgn r) (seeds 24248) :=
  moveClause r 24248 (sparseMask 0x5920596059836dc) (by decide +kernel) fun h =>
  let h0 := pos h (eq7321 r) rfl
  let h1 := pos h (eq717 r) rfl
  let h2 := pos h (eq716 r) rfl
  let h3 := pos h (eq714 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24250 (r : Model) : Yes (asgn r) (seeds 24250) :=
  moveClause r 24250 (sparseMask 0x8120818081a36de) (by decide +kernel) fun h =>
  let h0 := pos h (eq7322 r) rfl
  let h1 := pos h (eq1038 r) rfl
  let h2 := pos h (eq1037 r) rfl
  let h3 := pos h (eq1034 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24252 (r : Model) : Yes (asgn r) (seeds 24252) :=
  moveClause r 24252 (sparseMask 0x9420946094a36e0) (by decide +kernel) fun h =>
  let h0 := pos h (eq7323 r) rfl
  let h1 := pos h (eq1190 r) rfl
  let h2 := pos h (eq1188 r) rfl
  let h3 := pos h (eq1186 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24254 (r : Model) : Yes (asgn r) (seeds 24254) :=
  moveClause r 24254 (sparseMask 0x9ac09b009b436e2) (by decide +kernel) fun h =>
  let h0 := pos h (eq7324 r) rfl
  let h1 := pos h (eq1243 r) rfl
  let h2 := pos h (eq1241 r) rfl
  let h3 := pos h (eq1239 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24257 (r : Model) : Yes (asgn r) (seeds 24257) :=
  moveClause r 24257 (sparseMask 0x67e0680068436e4) (by decide +kernel) fun h =>
  let h0 := pos h (eq7325 r) rfl
  let h1 := pos h (eq835 r) rfl
  let h2 := pos h (eq833 r) rfl
  let h3 := pos h (eq832 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24258 (r : Model) : Yes (asgn r) (seeds 24258) :=
  moveClause r 24258 (sparseMask 0x5920594059836e6) (by decide +kernel) fun h =>
  let h0 := pos h (eq7326 r) rfl
  let h1 := pos h (eq717 r) rfl
  let h2 := pos h (eq715 r) rfl
  let h3 := pos h (eq714 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24259 (r : Model) : Yes (asgn r) (seeds 24259) :=
  moveClause r 24259 (sparseMask 0x8120816081a36e8) (by decide +kernel) fun h =>
  let h0 := pos h (eq7327 r) rfl
  let h1 := pos h (eq1038 r) rfl
  let h2 := pos h (eq1036 r) rfl
  let h3 := pos h (eq1034 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24261 (r : Model) : Yes (asgn r) (seeds 24261) :=
  moveClause r 24261 (sparseMask 0x8bc08c008c436ea) (by decide +kernel) fun h =>
  let h0 := pos h (eq7328 r) rfl
  let h1 := pos h (eq1123 r) rfl
  let h2 := pos h (eq1121 r) rfl
  let h3 := pos h (eq1119 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24262 (r : Model) : Yes (asgn r) (seeds 24262) :=
  moveClause r 24262 (sparseMask 0x9ac09b009b236ec) (by decide +kernel) fun h =>
  let h0 := pos h (eq7329 r) rfl
  let h1 := pos h (eq1242 r) rfl
  let h2 := pos h (eq1241 r) rfl
  let h3 := pos h (eq1239 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24265 (r : Model) : Yes (asgn r) (seeds 24265) :=
  moveClause r 24265 (sparseMask 0x67e0680068236ee) (by decide +kernel) fun h =>
  let h0 := pos h (eq7330 r) rfl
  let h1 := pos h (eq834 r) rfl
  let h2 := pos h (eq833 r) rfl
  let h3 := pos h (eq832 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24266 (r : Model) : Yes (asgn r) (seeds 24266) :=
  moveClause r 24266 (sparseMask 0x5920594059636f0) (by decide +kernel) fun h =>
  let h0 := pos h (eq7331 r) rfl
  let h1 := pos h (eq716 r) rfl
  let h2 := pos h (eq715 r) rfl
  let h3 := pos h (eq714 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24267 (r : Model) : Yes (asgn r) (seeds 24267) :=
  moveClause r 24267 (sparseMask 0x8120816081836f2) (by decide +kernel) fun h =>
  let h0 := pos h (eq7332 r) rfl
  let h1 := pos h (eq1037 r) rfl
  let h2 := pos h (eq1036 r) rfl
  let h3 := pos h (eq1034 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24268 (r : Model) : Yes (asgn r) (seeds 24268) :=
  moveClause r 24268 (sparseMask 0x8bc08c008c236f4) (by decide +kernel) fun h =>
  let h0 := pos h (eq7333 r) rfl
  let h1 := pos h (eq1122 r) rfl
  let h2 := pos h (eq1121 r) rfl
  let h3 := pos h (eq1119 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24269 (r : Model) : Yes (asgn r) (seeds 24269) :=
  moveClause r 24269 (sparseMask 0x9420946094836f6) (by decide +kernel) fun h =>
  let h0 := pos h (eq7334 r) rfl
  let h1 := pos h (eq1189 r) rfl
  let h2 := pos h (eq1188 r) rfl
  let h3 := pos h (eq1186 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24282 (r : Model) : Yes (asgn r) (seeds 24282) :=
  moveClause r 24282 (sparseMask 0x8d208d436f8) (by decide +kernel) fun h =>
  let h0 := pos h (eq7335 r) rfl
  let h1 := pos h (eq1131 r) rfl
  let h2 := pos h (eq1130 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24285 (r : Model) : Yes (asgn r) (seeds 24285) :=
  moveClause r 24285 (sparseMask 0x954095636fa) (by decide +kernel) fun h =>
  let h0 := pos h (eq7336 r) rfl
  let h1 := pos h (eq1196 r) rfl
  let h2 := pos h (eq1195 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24287 (r : Model) : Yes (asgn r) (seeds 24287) :=
  moveClause r 24287 (sparseMask 0x9bc09be36fc) (by decide +kernel) fun h =>
  let h0 := pos h (eq7337 r) rfl
  let h1 := pos h (eq1248 r) rfl
  let h2 := pos h (eq1247 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24292 (r : Model) : Yes (asgn r) (seeds 24292) :=
  moveClause r 24292 (sparseMask 0x82a082c36fe) (by decide +kernel) fun h =>
  let h0 := pos h (eq7338 r) rfl
  let h1 := pos h (eq1047 r) rfl
  let h2 := pos h (eq1046 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24294 (r : Model) : Yes (asgn r) (seeds 24294) :=
  moveClause r 24294 (sparseMask 0x95209563700) (by decide +kernel) fun h =>
  let h0 := pos h (eq7339 r) rfl
  let h1 := pos h (eq1196 r) rfl
  let h2 := pos h (eq1194 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24296 (r : Model) : Yes (asgn r) (seeds 24296) :=
  moveClause r 24296 (sparseMask 0x9ba09be3702) (by decide +kernel) fun h =>
  let h0 := pos h (eq7340 r) rfl
  let h1 := pos h (eq1248 r) rfl
  let h2 := pos h (eq1246 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24299 (r : Model) : Yes (asgn r) (seeds 24299) :=
  moveClause r 24299 (sparseMask 0x828082c3704) (by decide +kernel) fun h =>
  let h0 := pos h (eq7341 r) rfl
  let h1 := pos h (eq1047 r) rfl
  let h2 := pos h (eq1045 r) rfl
  h0 ⟨h1,h2⟩

end ElevenFiveSAT
