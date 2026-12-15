import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed25070 (r : Model) : Yes (asgn r) (seeds 25070) :=
  moveClause r 25070 (sparseMask 0x3260328032a032c38a0) (by decide +kernel) fun h =>
  let h0 := pos h (eq7547 r) rfl
  let h1 := pos h (eq407 r) rfl
  let h2 := pos h (eq406 r) rfl
  let h3 := pos h (eq405 r) rfl
  let h4 := pos h (eq404 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed25071 (r : Model) : Yes (asgn r) (seeds 25071) :=
  moveClause r 25071 (sparseMask 0x218021a021c021e38a2) (by decide +kernel) fun h =>
  let h0 := pos h (eq7548 r) rfl
  let h1 := pos h (eq272 r) rfl
  let h2 := pos h (eq271 r) rfl
  let h3 := pos h (eq270 r) rfl
  let h4 := pos h (eq269 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed25072 (r : Model) : Yes (asgn r) (seeds 25072) :=
  moveClause r 25072 (sparseMask 0x43404360438043a38a4) (by decide +kernel) fun h =>
  let h0 := pos h (eq7549 r) rfl
  let h1 := pos h (eq542 r) rfl
  let h2 := pos h (eq541 r) rfl
  let h3 := pos h (eq540 r) rfl
  let h4 := pos h (eq539 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed25073 (r : Model) : Yes (asgn r) (seeds 25073) :=
  moveClause r 25073 (sparseMask 0x23a023c023e024038a6) (by decide +kernel) fun h =>
  let h0 := pos h (eq7550 r) rfl
  let h1 := pos h (eq289 r) rfl
  let h2 := pos h (eq288 r) rfl
  let h3 := pos h (eq287 r) rfl
  let h4 := pos h (eq286 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed25074 (r : Model) : Yes (asgn r) (seeds 25074) :=
  moveClause r 25074 (sparseMask 0x53c053e0540054238a8) (by decide +kernel) fun h =>
  let h0 := pos h (eq7551 r) rfl
  let h1 := pos h (eq674 r) rfl
  let h2 := pos h (eq673 r) rfl
  let h3 := pos h (eq672 r) rfl
  let h4 := pos h (eq671 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed25075 (r : Model) : Yes (asgn r) (seeds 25075) :=
  moveClause r 25075 (sparseMask 0x25c025e0260026238aa) (by decide +kernel) fun h =>
  let h0 := pos h (eq7552 r) rfl
  let h1 := pos h (eq306 r) rfl
  let h2 := pos h (eq305 r) rfl
  let h3 := pos h (eq304 r) rfl
  let h4 := pos h (eq303 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed25076 (r : Model) : Yes (asgn r) (seeds 25076) :=
  moveClause r 25076 (sparseMask 0x6340636063838ac) (by decide +kernel) fun h =>
  let h0 := pos h (eq7553 r) rfl
  let h1 := pos h (eq797 r) rfl
  let h2 := pos h (eq796 r) rfl
  let h3 := pos h (eq795 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed25077 (r : Model) : Yes (asgn r) (seeds 25077) :=
  moveClause r 25077 (sparseMask 0x278027a027c38ae) (by decide +kernel) fun h =>
  let h0 := pos h (eq7554 r) rfl
  let h1 := pos h (eq319 r) rfl
  let h2 := pos h (eq318 r) rfl
  let h3 := pos h (eq317 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed25078 (r : Model) : Yes (asgn r) (seeds 25078) :=
  moveClause r 25078 (sparseMask 0x7100712071438b0) (by decide +kernel) fun h =>
  let h0 := pos h (eq7555 r) rfl
  let h1 := pos h (eq907 r) rfl
  let h2 := pos h (eq906 r) rfl
  let h3 := pos h (eq905 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed25079 (r : Model) : Yes (asgn r) (seeds 25079) :=
  moveClause r 25079 (sparseMask 0x292029438b2) (by decide +kernel) fun h =>
  let h0 := pos h (eq7556 r) rfl
  let h1 := pos h (eq331 r) rfl
  let h2 := pos h (eq330 r) rfl
  h0 ⟨h1,h2⟩

theorem seed25080 (r : Model) : Yes (asgn r) (seeds 25080) :=
  moveClause r 25080 (sparseMask 0x7d607d807da38b4) (by decide +kernel) fun h =>
  let h0 := pos h (eq7557 r) rfl
  let h1 := pos h (eq1006 r) rfl
  let h2 := pos h (eq1005 r) rfl
  let h3 := pos h (eq1004 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed25082 (r : Model) : Yes (asgn r) (seeds 25082) :=
  moveClause r 25082 (sparseMask 0x8860888088a38b6) (by decide +kernel) fun h =>
  let h0 := pos h (eq7558 r) rfl
  let h1 := pos h (eq1094 r) rfl
  let h2 := pos h (eq1093 r) rfl
  let h3 := pos h (eq1092 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed25089 (r : Model) : Yes (asgn r) (seeds 25089) :=
  moveClause r 25089 (sparseMask 0x45004520454045638b8) (by decide +kernel) fun h =>
  let h0 := pos h (eq7559 r) rfl
  let h1 := pos h (eq556 r) rfl
  let h2 := pos h (eq555 r) rfl
  let h3 := pos h (eq554 r) rfl
  let h4 := pos h (eq553 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed25090 (r : Model) : Yes (asgn r) (seeds 25090) :=
  moveClause r 25090 (sparseMask 0x348034a034c034e38ba) (by decide +kernel) fun h =>
  let h0 := pos h (eq7560 r) rfl
  let h1 := pos h (eq424 r) rfl
  let h2 := pos h (eq423 r) rfl
  let h3 := pos h (eq422 r) rfl
  let h4 := pos h (eq421 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed25091 (r : Model) : Yes (asgn r) (seeds 25091) :=
  moveClause r 25091 (sparseMask 0x558055a055c055e38bc) (by decide +kernel) fun h =>
  let h0 := pos h (eq7561 r) rfl
  let h1 := pos h (eq688 r) rfl
  let h2 := pos h (eq687 r) rfl
  let h3 := pos h (eq686 r) rfl
  let h4 := pos h (eq685 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed25092 (r : Model) : Yes (asgn r) (seeds 25092) :=
  moveClause r 25092 (sparseMask 0x36a036c036e037038be) (by decide +kernel) fun h =>
  let h0 := pos h (eq7562 r) rfl
  let h1 := pos h (eq441 r) rfl
  let h2 := pos h (eq440 r) rfl
  let h3 := pos h (eq439 r) rfl
  let h4 := pos h (eq438 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed25093 (r : Model) : Yes (asgn r) (seeds 25093) :=
  moveClause r 25093 (sparseMask 0x64c064e065038c0) (by decide +kernel) fun h =>
  let h0 := pos h (eq7563 r) rfl
  let h1 := pos h (eq809 r) rfl
  let h2 := pos h (eq808 r) rfl
  let h3 := pos h (eq807 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed25094 (r : Model) : Yes (asgn r) (seeds 25094) :=
  moveClause r 25094 (sparseMask 0x3860388038a38c2) (by decide +kernel) fun h =>
  let h0 := pos h (eq7564 r) rfl
  let h1 := pos h (eq454 r) rfl
  let h2 := pos h (eq453 r) rfl
  let h3 := pos h (eq452 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed25095 (r : Model) : Yes (asgn r) (seeds 25095) :=
  moveClause r 25095 (sparseMask 0x7260728072a38c4) (by decide +kernel) fun h =>
  let h0 := pos h (eq7565 r) rfl
  let h1 := pos h (eq918 r) rfl
  let h2 := pos h (eq917 r) rfl
  let h3 := pos h (eq916 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed25096 (r : Model) : Yes (asgn r) (seeds 25096) :=
  moveClause r 25096 (sparseMask 0x3a003a238c6) (by decide +kernel) fun h =>
  let h0 := pos h (eq7566 r) rfl
  let h1 := pos h (eq466 r) rfl
  let h2 := pos h (eq465 r) rfl
  h0 ⟨h1,h2⟩

theorem seed25098 (r : Model) : Yes (asgn r) (seeds 25098) :=
  moveClause r 25098 (sparseMask 0x7ea07ec07ee38c8) (by decide +kernel) fun h =>
  let h0 := pos h (eq7567 r) rfl
  let h1 := pos h (eq1016 r) rfl
  let h2 := pos h (eq1015 r) rfl
  let h3 := pos h (eq1014 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed25099 (r : Model) : Yes (asgn r) (seeds 25099) :=
  moveClause r 25099 (sparseMask 0x898089a089c38ca) (by decide +kernel) fun h =>
  let h0 := pos h (eq7568 r) rfl
  let h1 := pos h (eq1103 r) rfl
  let h2 := pos h (eq1102 r) rfl
  let h3 := pos h (eq1101 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed25117 (r : Model) : Yes (asgn r) (seeds 25117) :=
  moveClause r 25117 (sparseMask 0x57405760578057a38cc) (by decide +kernel) fun h =>
  let h0 := pos h (eq7569 r) rfl
  let h1 := pos h (eq702 r) rfl
  let h2 := pos h (eq701 r) rfl
  let h3 := pos h (eq700 r) rfl
  let h4 := pos h (eq699 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed25118 (r : Model) : Yes (asgn r) (seeds 25118) :=
  moveClause r 25118 (sparseMask 0x47204740476047838ce) (by decide +kernel) fun h =>
  let h0 := pos h (eq7570 r) rfl
  let h1 := pos h (eq573 r) rfl
  let h2 := pos h (eq572 r) rfl
  let h3 := pos h (eq571 r) rfl
  let h4 := pos h (eq570 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed25119 (r : Model) : Yes (asgn r) (seeds 25119) :=
  moveClause r 25119 (sparseMask 0x6640666066838d0) (by decide +kernel) fun h =>
  let h0 := pos h (eq7571 r) rfl
  let h1 := pos h (eq821 r) rfl
  let h2 := pos h (eq820 r) rfl
  let h3 := pos h (eq819 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed25120 (r : Model) : Yes (asgn r) (seeds 25120) :=
  moveClause r 25120 (sparseMask 0x48e0490049238d2) (by decide +kernel) fun h =>
  let h0 := pos h (eq7572 r) rfl
  let h1 := pos h (eq586 r) rfl
  let h2 := pos h (eq585 r) rfl
  let h3 := pos h (eq584 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed25122 (r : Model) : Yes (asgn r) (seeds 25122) :=
  moveClause r 25122 (sparseMask 0x73c073e074038d4) (by decide +kernel) fun h =>
  let h0 := pos h (eq7573 r) rfl
  let h1 := pos h (eq929 r) rfl
  let h2 := pos h (eq928 r) rfl
  let h3 := pos h (eq927 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed25123 (r : Model) : Yes (asgn r) (seeds 25123) :=
  moveClause r 25123 (sparseMask 0x4a804aa38d6) (by decide +kernel) fun h =>
  let h0 := pos h (eq7574 r) rfl
  let h1 := pos h (eq598 r) rfl
  let h2 := pos h (eq597 r) rfl
  h0 ⟨h1,h2⟩

theorem seed25124 (r : Model) : Yes (asgn r) (seeds 25124) :=
  moveClause r 25124 (sparseMask 0x7fe0800080238d8) (by decide +kernel) fun h =>
  let h0 := pos h (eq7575 r) rfl
  let h1 := pos h (eq1026 r) rfl
  let h2 := pos h (eq1025 r) rfl
  let h3 := pos h (eq1024 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed25125 (r : Model) : Yes (asgn r) (seeds 25125) :=
  moveClause r 25125 (sparseMask 0x8aa08ac08ae38da) (by decide +kernel) fun h =>
  let h0 := pos h (eq7576 r) rfl
  let h1 := pos h (eq1112 r) rfl
  let h2 := pos h (eq1111 r) rfl
  let h3 := pos h (eq1110 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed25147 (r : Model) : Yes (asgn r) (seeds 25147) :=
  moveClause r 25147 (sparseMask 0x67c067e068038dc) (by decide +kernel) fun h =>
  let h0 := pos h (eq7577 r) rfl
  let h1 := pos h (eq833 r) rfl
  let h2 := pos h (eq832 r) rfl
  let h3 := pos h (eq831 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed25148 (r : Model) : Yes (asgn r) (seeds 25148) :=
  moveClause r 25148 (sparseMask 0x5900592059438de) (by decide +kernel) fun h =>
  let h0 := pos h (eq7578 r) rfl
  let h1 := pos h (eq715 r) rfl
  let h2 := pos h (eq714 r) rfl
  let h3 := pos h (eq713 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed25150 (r : Model) : Yes (asgn r) (seeds 25150) :=
  moveClause r 25150 (sparseMask 0x7520754075638e0) (by decide +kernel) fun h =>
  let h0 := pos h (eq7579 r) rfl
  let h1 := pos h (eq940 r) rfl
  let h2 := pos h (eq939 r) rfl
  let h3 := pos h (eq938 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed25151 (r : Model) : Yes (asgn r) (seeds 25151) :=
  moveClause r 25151 (sparseMask 0x5aa05ac38e2) (by decide +kernel) fun h =>
  let h0 := pos h (eq7580 r) rfl
  let h1 := pos h (eq727 r) rfl
  let h2 := pos h (eq726 r) rfl
  h0 ⟨h1,h2⟩

theorem seed25153 (r : Model) : Yes (asgn r) (seeds 25153) :=
  moveClause r 25153 (sparseMask 0x8120814081638e4) (by decide +kernel) fun h =>
  let h0 := pos h (eq7581 r) rfl
  let h1 := pos h (eq1036 r) rfl
  let h2 := pos h (eq1035 r) rfl
  let h3 := pos h (eq1034 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed25155 (r : Model) : Yes (asgn r) (seeds 25155) :=
  moveClause r 25155 (sparseMask 0x8bc08be08c038e6) (by decide +kernel) fun h =>
  let h0 := pos h (eq7582 r) rfl
  let h1 := pos h (eq1121 r) rfl
  let h2 := pos h (eq1120 r) rfl
  let h3 := pos h (eq1119 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed25178 (r : Model) : Yes (asgn r) (seeds 25178) :=
  moveClause r 25178 (sparseMask 0x768076a38e8) (by decide +kernel) fun h =>
  let h0 := pos h (eq7583 r) rfl
  let h1 := pos h (eq950 r) rfl
  let h2 := pos h (eq949 r) rfl
  h0 ⟨h1,h2⟩

theorem seed25179 (r : Model) : Yes (asgn r) (seeds 25179) :=
  moveClause r 25179 (sparseMask 0x694069638ea) (by decide +kernel) fun h =>
  let h0 := pos h (eq7584 r) rfl
  let h1 := pos h (eq844 r) rfl
  let h2 := pos h (eq843 r) rfl
  h0 ⟨h1,h2⟩

theorem seed25181 (r : Model) : Yes (asgn r) (seeds 25181) :=
  moveClause r 25181 (sparseMask 0x826082838ec) (by decide +kernel) fun h =>
  let h0 := pos h (eq7585 r) rfl
  let h1 := pos h (eq1045 r) rfl
  let h2 := pos h (eq1044 r) rfl
  h0 ⟨h1,h2⟩

theorem seed25182 (r : Model) : Yes (asgn r) (seeds 25182) :=
  moveClause r 25182 (sparseMask 0x8ce08d038ee) (by decide +kernel) fun h =>
  let h0 := pos h (eq7586 r) rfl
  let h1 := pos h (eq1129 r) rfl
  let h2 := pos h (eq1128 r) rfl
  h0 ⟨h1,h2⟩

end ElevenFiveSAT
