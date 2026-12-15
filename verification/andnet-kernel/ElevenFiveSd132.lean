import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed23760 (r : Model) : Yes (asgn r) (seeds 23760) :=
  moveClause r 23760 (sparseMask 0x21a021c021e0222351e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7098 r) rfl
  let h1 := pos h (eq274 r) rfl
  let h2 := pos h (eq272 r) rfl
  let h3 := pos h (eq271 r) rfl
  let h4 := pos h (eq270 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23761 (r : Model) : Yes (asgn r) (seeds 23761) :=
  moveClause r 23761 (sparseMask 0x4360438043a043e3520) (by decide +kernel) fun h =>
  let h0 := pos h (eq7099 r) rfl
  let h1 := pos h (eq544 r) rfl
  let h2 := pos h (eq542 r) rfl
  let h3 := pos h (eq541 r) rfl
  let h4 := pos h (eq540 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23762 (r : Model) : Yes (asgn r) (seeds 23762) :=
  moveClause r 23762 (sparseMask 0x23c023e024002443522) (by decide +kernel) fun h =>
  let h0 := pos h (eq7100 r) rfl
  let h1 := pos h (eq291 r) rfl
  let h2 := pos h (eq289 r) rfl
  let h3 := pos h (eq288 r) rfl
  let h4 := pos h (eq287 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23763 (r : Model) : Yes (asgn r) (seeds 23763) :=
  moveClause r 23763 (sparseMask 0x53e0540054205463524) (by decide +kernel) fun h =>
  let h0 := pos h (eq7101 r) rfl
  let h1 := pos h (eq676 r) rfl
  let h2 := pos h (eq674 r) rfl
  let h3 := pos h (eq673 r) rfl
  let h4 := pos h (eq672 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23764 (r : Model) : Yes (asgn r) (seeds 23764) :=
  moveClause r 23764 (sparseMask 0x25e0260026202663526) (by decide +kernel) fun h =>
  let h0 := pos h (eq7102 r) rfl
  let h1 := pos h (eq308 r) rfl
  let h2 := pos h (eq306 r) rfl
  let h3 := pos h (eq305 r) rfl
  let h4 := pos h (eq304 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23765 (r : Model) : Yes (asgn r) (seeds 23765) :=
  moveClause r 23765 (sparseMask 0x7133527) (by decide +kernel) fun h =>
  let h0 := neg h (eq7103 r) rfl
  let h1 := neg h (eq907 r) rfl
  h0.2.1 h1

theorem seed23766 (r : Model) : Yes (asgn r) (seeds 23766) :=
  moveClause r 23766 (sparseMask 0x7113527) (by decide +kernel) fun h =>
  let h0 := neg h (eq7103 r) rfl
  let h1 := neg h (eq906 r) rfl
  h0.2.2 h1

theorem seed23767 (r : Model) : Yes (asgn r) (seeds 23767) :=
  moveClause r 23767 (sparseMask 0x712071407183528) (by decide +kernel) fun h =>
  let h0 := pos h (eq7103 r) rfl
  let h1 := pos h (eq909 r) rfl
  let h2 := pos h (eq907 r) rfl
  let h3 := pos h (eq906 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23768 (r : Model) : Yes (asgn r) (seeds 23768) :=
  moveClause r 23768 (sparseMask 0x7d807da07de352a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7104 r) rfl
  let h1 := pos h (eq1008 r) rfl
  let h2 := pos h (eq1006 r) rfl
  let h3 := pos h (eq1005 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23770 (r : Model) : Yes (asgn r) (seeds 23770) :=
  moveClause r 23770 (sparseMask 0x888088a088e352c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7105 r) rfl
  let h1 := pos h (eq1096 r) rfl
  let h2 := pos h (eq1094 r) rfl
  let h3 := pos h (eq1093 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23772 (r : Model) : Yes (asgn r) (seeds 23772) :=
  moveClause r 23772 (sparseMask 0x98a098c098e352e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7106 r) rfl
  let h1 := pos h (eq1224 r) rfl
  let h2 := pos h (eq1223 r) rfl
  let h3 := pos h (eq1222 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23773 (r : Model) : Yes (asgn r) (seeds 23773) :=
  moveClause r 23773 (sparseMask 0x328032a032c032e3530) (by decide +kernel) fun h =>
  let h0 := pos h (eq7107 r) rfl
  let h1 := pos h (eq408 r) rfl
  let h2 := pos h (eq407 r) rfl
  let h3 := pos h (eq406 r) rfl
  let h4 := pos h (eq405 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23774 (r : Model) : Yes (asgn r) (seeds 23774) :=
  moveClause r 23774 (sparseMask 0x21a021c021e02203532) (by decide +kernel) fun h =>
  let h0 := pos h (eq7108 r) rfl
  let h1 := pos h (eq273 r) rfl
  let h2 := pos h (eq272 r) rfl
  let h3 := pos h (eq271 r) rfl
  let h4 := pos h (eq270 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23775 (r : Model) : Yes (asgn r) (seeds 23775) :=
  moveClause r 23775 (sparseMask 0x4360438043a043c3534) (by decide +kernel) fun h =>
  let h0 := pos h (eq7109 r) rfl
  let h1 := pos h (eq543 r) rfl
  let h2 := pos h (eq542 r) rfl
  let h3 := pos h (eq541 r) rfl
  let h4 := pos h (eq540 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23776 (r : Model) : Yes (asgn r) (seeds 23776) :=
  moveClause r 23776 (sparseMask 0x23c023e024002423536) (by decide +kernel) fun h =>
  let h0 := pos h (eq7110 r) rfl
  let h1 := pos h (eq290 r) rfl
  let h2 := pos h (eq289 r) rfl
  let h3 := pos h (eq288 r) rfl
  let h4 := pos h (eq287 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23777 (r : Model) : Yes (asgn r) (seeds 23777) :=
  moveClause r 23777 (sparseMask 0x53e0540054205443538) (by decide +kernel) fun h =>
  let h0 := pos h (eq7111 r) rfl
  let h1 := pos h (eq675 r) rfl
  let h2 := pos h (eq674 r) rfl
  let h3 := pos h (eq673 r) rfl
  let h4 := pos h (eq672 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23778 (r : Model) : Yes (asgn r) (seeds 23778) :=
  moveClause r 23778 (sparseMask 0x25e026002620264353a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7112 r) rfl
  let h1 := pos h (eq307 r) rfl
  let h2 := pos h (eq306 r) rfl
  let h3 := pos h (eq305 r) rfl
  let h4 := pos h (eq304 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23779 (r : Model) : Yes (asgn r) (seeds 23779) :=
  moveClause r 23779 (sparseMask 0x71207140716353c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7113 r) rfl
  let h1 := pos h (eq908 r) rfl
  let h2 := pos h (eq907 r) rfl
  let h3 := pos h (eq906 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23780 (r : Model) : Yes (asgn r) (seeds 23780) :=
  moveClause r 23780 (sparseMask 0x7d807da07dc353e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7114 r) rfl
  let h1 := pos h (eq1007 r) rfl
  let h2 := pos h (eq1006 r) rfl
  let h3 := pos h (eq1005 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23782 (r : Model) : Yes (asgn r) (seeds 23782) :=
  moveClause r 23782 (sparseMask 0x888088a088c3540) (by decide +kernel) fun h =>
  let h0 := pos h (eq7115 r) rfl
  let h1 := pos h (eq1095 r) rfl
  let h2 := pos h (eq1094 r) rfl
  let h3 := pos h (eq1093 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23783 (r : Model) : Yes (asgn r) (seeds 23783) :=
  moveClause r 23783 (sparseMask 0x91a091c091e3542) (by decide +kernel) fun h =>
  let h0 := pos h (eq7116 r) rfl
  let h1 := pos h (eq1168 r) rfl
  let h2 := pos h (eq1167 r) rfl
  let h3 := pos h (eq1166 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23791 (r : Model) : Yes (asgn r) (seeds 23791) :=
  moveClause r 23791 (sparseMask 0x45404560458045a3544) (by decide +kernel) fun h =>
  let h0 := pos h (eq7117 r) rfl
  let h1 := pos h (eq558 r) rfl
  let h2 := pos h (eq557 r) rfl
  let h3 := pos h (eq556 r) rfl
  let h4 := pos h (eq555 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23792 (r : Model) : Yes (asgn r) (seeds 23792) :=
  moveClause r 23792 (sparseMask 0x34c034e035003523546) (by decide +kernel) fun h =>
  let h0 := pos h (eq7118 r) rfl
  let h1 := pos h (eq426 r) rfl
  let h2 := pos h (eq425 r) rfl
  let h3 := pos h (eq424 r) rfl
  let h4 := pos h (eq423 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23793 (r : Model) : Yes (asgn r) (seeds 23793) :=
  moveClause r 23793 (sparseMask 0x55c055e056005623548) (by decide +kernel) fun h =>
  let h0 := pos h (eq7119 r) rfl
  let h1 := pos h (eq690 r) rfl
  let h2 := pos h (eq689 r) rfl
  let h3 := pos h (eq688 r) rfl
  let h4 := pos h (eq687 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23794 (r : Model) : Yes (asgn r) (seeds 23794) :=
  moveClause r 23794 (sparseMask 0x36e037003720374354a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7120 r) rfl
  let h1 := pos h (eq443 r) rfl
  let h2 := pos h (eq442 r) rfl
  let h3 := pos h (eq441 r) rfl
  let h4 := pos h (eq440 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23796 (r : Model) : Yes (asgn r) (seeds 23796) :=
  moveClause r 23796 (sparseMask 0x7ee07f007f2354c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7121 r) rfl
  let h1 := pos h (eq1018 r) rfl
  let h2 := pos h (eq1017 r) rfl
  let h3 := pos h (eq1016 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23797 (r : Model) : Yes (asgn r) (seeds 23797) :=
  moveClause r 23797 (sparseMask 0x89c089e08a0354e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7122 r) rfl
  let h1 := pos h (eq1105 r) rfl
  let h2 := pos h (eq1104 r) rfl
  let h3 := pos h (eq1103 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23798 (r : Model) : Yes (asgn r) (seeds 23798) :=
  moveClause r 23798 (sparseMask 0x92a092c092e3550) (by decide +kernel) fun h =>
  let h0 := pos h (eq7123 r) rfl
  let h1 := pos h (eq1176 r) rfl
  let h2 := pos h (eq1175 r) rfl
  let h3 := pos h (eq1174 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23799 (r : Model) : Yes (asgn r) (seeds 23799) :=
  moveClause r 23799 (sparseMask 0x998099a099c3552) (by decide +kernel) fun h =>
  let h0 := pos h (eq7124 r) rfl
  let h1 := pos h (eq1231 r) rfl
  let h2 := pos h (eq1230 r) rfl
  let h3 := pos h (eq1229 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23800 (r : Model) : Yes (asgn r) (seeds 23800) :=
  moveClause r 23800 (sparseMask 0x45204560458045a3554) (by decide +kernel) fun h =>
  let h0 := pos h (eq7125 r) rfl
  let h1 := pos h (eq558 r) rfl
  let h2 := pos h (eq557 r) rfl
  let h3 := pos h (eq556 r) rfl
  let h4 := pos h (eq554 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23801 (r : Model) : Yes (asgn r) (seeds 23801) :=
  moveClause r 23801 (sparseMask 0x34a034e035003523556) (by decide +kernel) fun h =>
  let h0 := pos h (eq7126 r) rfl
  let h1 := pos h (eq426 r) rfl
  let h2 := pos h (eq425 r) rfl
  let h3 := pos h (eq424 r) rfl
  let h4 := pos h (eq422 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23803 (r : Model) : Yes (asgn r) (seeds 23803) :=
  moveClause r 23803 (sparseMask 0x55a055e056005623558) (by decide +kernel) fun h =>
  let h0 := pos h (eq7127 r) rfl
  let h1 := pos h (eq690 r) rfl
  let h2 := pos h (eq689 r) rfl
  let h3 := pos h (eq688 r) rfl
  let h4 := pos h (eq686 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23804 (r : Model) : Yes (asgn r) (seeds 23804) :=
  moveClause r 23804 (sparseMask 0x36c037003720374355a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7128 r) rfl
  let h1 := pos h (eq443 r) rfl
  let h2 := pos h (eq442 r) rfl
  let h3 := pos h (eq441 r) rfl
  let h4 := pos h (eq439 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23805 (r : Model) : Yes (asgn r) (seeds 23805) :=
  moveClause r 23805 (sparseMask 0x72a072c072e355c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7129 r) rfl
  let h1 := pos h (eq920 r) rfl
  let h2 := pos h (eq919 r) rfl
  let h3 := pos h (eq918 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23806 (r : Model) : Yes (asgn r) (seeds 23806) :=
  moveClause r 23806 (sparseMask 0x89a089e08a0355e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7130 r) rfl
  let h1 := pos h (eq1105 r) rfl
  let h2 := pos h (eq1104 r) rfl
  let h3 := pos h (eq1102 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23808 (r : Model) : Yes (asgn r) (seeds 23808) :=
  moveClause r 23808 (sparseMask 0x928092c092e3560) (by decide +kernel) fun h =>
  let h0 := pos h (eq7131 r) rfl
  let h1 := pos h (eq1176 r) rfl
  let h2 := pos h (eq1175 r) rfl
  let h3 := pos h (eq1173 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23809 (r : Model) : Yes (asgn r) (seeds 23809) :=
  moveClause r 23809 (sparseMask 0x996099a099c3562) (by decide +kernel) fun h =>
  let h0 := pos h (eq7132 r) rfl
  let h1 := pos h (eq1231 r) rfl
  let h2 := pos h (eq1230 r) rfl
  let h3 := pos h (eq1228 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23810 (r : Model) : Yes (asgn r) (seeds 23810) :=
  moveClause r 23810 (sparseMask 0x45204540458045a3564) (by decide +kernel) fun h =>
  let h0 := pos h (eq7133 r) rfl
  let h1 := pos h (eq558 r) rfl
  let h2 := pos h (eq557 r) rfl
  let h3 := pos h (eq555 r) rfl
  let h4 := pos h (eq554 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23811 (r : Model) : Yes (asgn r) (seeds 23811) :=
  moveClause r 23811 (sparseMask 0x34a034c035003523566) (by decide +kernel) fun h =>
  let h0 := pos h (eq7134 r) rfl
  let h1 := pos h (eq426 r) rfl
  let h2 := pos h (eq425 r) rfl
  let h3 := pos h (eq423 r) rfl
  let h4 := pos h (eq422 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23812 (r : Model) : Yes (asgn r) (seeds 23812) :=
  moveClause r 23812 (sparseMask 0x55a055c056005623568) (by decide +kernel) fun h =>
  let h0 := pos h (eq7135 r) rfl
  let h1 := pos h (eq690 r) rfl
  let h2 := pos h (eq689 r) rfl
  let h3 := pos h (eq687 r) rfl
  let h4 := pos h (eq686 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23813 (r : Model) : Yes (asgn r) (seeds 23813) :=
  moveClause r 23813 (sparseMask 0x36c036e03720374356a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7136 r) rfl
  let h1 := pos h (eq443 r) rfl
  let h2 := pos h (eq442 r) rfl
  let h3 := pos h (eq440 r) rfl
  let h4 := pos h (eq439 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23814 (r : Model) : Yes (asgn r) (seeds 23814) :=
  moveClause r 23814 (sparseMask 0x728072c072e356c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7137 r) rfl
  let h1 := pos h (eq920 r) rfl
  let h2 := pos h (eq919 r) rfl
  let h3 := pos h (eq917 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23815 (r : Model) : Yes (asgn r) (seeds 23815) :=
  moveClause r 23815 (sparseMask 0x7ec07f007f2356e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7138 r) rfl
  let h1 := pos h (eq1018 r) rfl
  let h2 := pos h (eq1017 r) rfl
  let h3 := pos h (eq1015 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23816 (r : Model) : Yes (asgn r) (seeds 23816) :=
  moveClause r 23816 (sparseMask 0x928092a092e3570) (by decide +kernel) fun h =>
  let h0 := pos h (eq7139 r) rfl
  let h1 := pos h (eq1176 r) rfl
  let h2 := pos h (eq1174 r) rfl
  let h3 := pos h (eq1173 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23817 (r : Model) : Yes (asgn r) (seeds 23817) :=
  moveClause r 23817 (sparseMask 0x9960998099c3572) (by decide +kernel) fun h =>
  let h0 := pos h (eq7140 r) rfl
  let h1 := pos h (eq1231 r) rfl
  let h2 := pos h (eq1229 r) rfl
  let h3 := pos h (eq1228 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23818 (r : Model) : Yes (asgn r) (seeds 23818) :=
  moveClause r 23818 (sparseMask 0x45204540456045a3574) (by decide +kernel) fun h =>
  let h0 := pos h (eq7141 r) rfl
  let h1 := pos h (eq558 r) rfl
  let h2 := pos h (eq556 r) rfl
  let h3 := pos h (eq555 r) rfl
  let h4 := pos h (eq554 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23819 (r : Model) : Yes (asgn r) (seeds 23819) :=
  moveClause r 23819 (sparseMask 0x34a034c034e03523576) (by decide +kernel) fun h =>
  let h0 := pos h (eq7142 r) rfl
  let h1 := pos h (eq426 r) rfl
  let h2 := pos h (eq424 r) rfl
  let h3 := pos h (eq423 r) rfl
  let h4 := pos h (eq422 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23820 (r : Model) : Yes (asgn r) (seeds 23820) :=
  moveClause r 23820 (sparseMask 0x55a055c055e05623578) (by decide +kernel) fun h =>
  let h0 := pos h (eq7143 r) rfl
  let h1 := pos h (eq690 r) rfl
  let h2 := pos h (eq688 r) rfl
  let h3 := pos h (eq687 r) rfl
  let h4 := pos h (eq686 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23821 (r : Model) : Yes (asgn r) (seeds 23821) :=
  moveClause r 23821 (sparseMask 0x36c036e03700374357a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7144 r) rfl
  let h1 := pos h (eq443 r) rfl
  let h2 := pos h (eq441 r) rfl
  let h3 := pos h (eq440 r) rfl
  let h4 := pos h (eq439 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23822 (r : Model) : Yes (asgn r) (seeds 23822) :=
  moveClause r 23822 (sparseMask 0x728072a072e357c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7145 r) rfl
  let h1 := pos h (eq920 r) rfl
  let h2 := pos h (eq918 r) rfl
  let h3 := pos h (eq917 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23823 (r : Model) : Yes (asgn r) (seeds 23823) :=
  moveClause r 23823 (sparseMask 0x7ec07ee07f2357e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7146 r) rfl
  let h1 := pos h (eq1018 r) rfl
  let h2 := pos h (eq1016 r) rfl
  let h3 := pos h (eq1015 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23824 (r : Model) : Yes (asgn r) (seeds 23824) :=
  moveClause r 23824 (sparseMask 0x89a089c08a03580) (by decide +kernel) fun h =>
  let h0 := pos h (eq7147 r) rfl
  let h1 := pos h (eq1105 r) rfl
  let h2 := pos h (eq1103 r) rfl
  let h3 := pos h (eq1102 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23825 (r : Model) : Yes (asgn r) (seeds 23825) :=
  moveClause r 23825 (sparseMask 0x9960998099a3582) (by decide +kernel) fun h =>
  let h0 := pos h (eq7148 r) rfl
  let h1 := pos h (eq1230 r) rfl
  let h2 := pos h (eq1229 r) rfl
  let h3 := pos h (eq1228 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23827 (r : Model) : Yes (asgn r) (seeds 23827) :=
  moveClause r 23827 (sparseMask 0x4520454045604583584) (by decide +kernel) fun h =>
  let h0 := pos h (eq7149 r) rfl
  let h1 := pos h (eq557 r) rfl
  let h2 := pos h (eq556 r) rfl
  let h3 := pos h (eq555 r) rfl
  let h4 := pos h (eq554 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23828 (r : Model) : Yes (asgn r) (seeds 23828) :=
  moveClause r 23828 (sparseMask 0x34a034c034e03503586) (by decide +kernel) fun h =>
  let h0 := pos h (eq7150 r) rfl
  let h1 := pos h (eq425 r) rfl
  let h2 := pos h (eq424 r) rfl
  let h3 := pos h (eq423 r) rfl
  let h4 := pos h (eq422 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23829 (r : Model) : Yes (asgn r) (seeds 23829) :=
  moveClause r 23829 (sparseMask 0x55a055c055e05603588) (by decide +kernel) fun h =>
  let h0 := pos h (eq7151 r) rfl
  let h1 := pos h (eq689 r) rfl
  let h2 := pos h (eq688 r) rfl
  let h3 := pos h (eq687 r) rfl
  let h4 := pos h (eq686 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23830 (r : Model) : Yes (asgn r) (seeds 23830) :=
  moveClause r 23830 (sparseMask 0x36c036e03700372358a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7152 r) rfl
  let h1 := pos h (eq442 r) rfl
  let h2 := pos h (eq441 r) rfl
  let h3 := pos h (eq440 r) rfl
  let h4 := pos h (eq439 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23831 (r : Model) : Yes (asgn r) (seeds 23831) :=
  moveClause r 23831 (sparseMask 0x728072a072c358c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7153 r) rfl
  let h1 := pos h (eq919 r) rfl
  let h2 := pos h (eq918 r) rfl
  let h3 := pos h (eq917 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23832 (r : Model) : Yes (asgn r) (seeds 23832) :=
  moveClause r 23832 (sparseMask 0x7ec07ee07f0358e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7154 r) rfl
  let h1 := pos h (eq1017 r) rfl
  let h2 := pos h (eq1016 r) rfl
  let h3 := pos h (eq1015 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23833 (r : Model) : Yes (asgn r) (seeds 23833) :=
  moveClause r 23833 (sparseMask 0x89a089c089e3590) (by decide +kernel) fun h =>
  let h0 := pos h (eq7155 r) rfl
  let h1 := pos h (eq1104 r) rfl
  let h2 := pos h (eq1103 r) rfl
  let h3 := pos h (eq1102 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23834 (r : Model) : Yes (asgn r) (seeds 23834) :=
  moveClause r 23834 (sparseMask 0x928092a092c3592) (by decide +kernel) fun h =>
  let h0 := pos h (eq7156 r) rfl
  let h1 := pos h (eq1175 r) rfl
  let h2 := pos h (eq1174 r) rfl
  let h3 := pos h (eq1173 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23843 (r : Model) : Yes (asgn r) (seeds 23843) :=
  moveClause r 23843 (sparseMask 0x578057a057c057e3594) (by decide +kernel) fun h =>
  let h0 := pos h (eq7157 r) rfl
  let h1 := pos h (eq704 r) rfl
  let h2 := pos h (eq703 r) rfl
  let h3 := pos h (eq702 r) rfl
  let h4 := pos h (eq701 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23844 (r : Model) : Yes (asgn r) (seeds 23844) :=
  moveClause r 23844 (sparseMask 0x4760478047a047c3596) (by decide +kernel) fun h =>
  let h0 := pos h (eq7158 r) rfl
  let h1 := pos h (eq575 r) rfl
  let h2 := pos h (eq574 r) rfl
  let h3 := pos h (eq573 r) rfl
  let h4 := pos h (eq572 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23846 (r : Model) : Yes (asgn r) (seeds 23846) :=
  moveClause r 23846 (sparseMask 0x802080408063598) (by decide +kernel) fun h =>
  let h0 := pos h (eq7159 r) rfl
  let h1 := pos h (eq1028 r) rfl
  let h2 := pos h (eq1027 r) rfl
  let h3 := pos h (eq1026 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23847 (r : Model) : Yes (asgn r) (seeds 23847) :=
  moveClause r 23847 (sparseMask 0x8ae08b008b2359a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7160 r) rfl
  let h1 := pos h (eq1114 r) rfl
  let h2 := pos h (eq1113 r) rfl
  let h3 := pos h (eq1112 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23848 (r : Model) : Yes (asgn r) (seeds 23848) :=
  moveClause r 23848 (sparseMask 0x938093a093c359c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7161 r) rfl
  let h1 := pos h (eq1183 r) rfl
  let h2 := pos h (eq1182 r) rfl
  let h3 := pos h (eq1181 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23850 (r : Model) : Yes (asgn r) (seeds 23850) :=
  moveClause r 23850 (sparseMask 0x9a409a609a8359e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7162 r) rfl
  let h1 := pos h (eq1237 r) rfl
  let h2 := pos h (eq1236 r) rfl
  let h3 := pos h (eq1235 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23852 (r : Model) : Yes (asgn r) (seeds 23852) :=
  moveClause r 23852 (sparseMask 0x576057a057c057e35a0) (by decide +kernel) fun h =>
  let h0 := pos h (eq7163 r) rfl
  let h1 := pos h (eq704 r) rfl
  let h2 := pos h (eq703 r) rfl
  let h3 := pos h (eq702 r) rfl
  let h4 := pos h (eq700 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23853 (r : Model) : Yes (asgn r) (seeds 23853) :=
  moveClause r 23853 (sparseMask 0x4740478047a047c35a2) (by decide +kernel) fun h =>
  let h0 := pos h (eq7164 r) rfl
  let h1 := pos h (eq575 r) rfl
  let h2 := pos h (eq574 r) rfl
  let h3 := pos h (eq573 r) rfl
  let h4 := pos h (eq571 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23854 (r : Model) : Yes (asgn r) (seeds 23854) :=
  moveClause r 23854 (sparseMask 0x7400742074435a4) (by decide +kernel) fun h =>
  let h0 := pos h (eq7165 r) rfl
  let h1 := pos h (eq931 r) rfl
  let h2 := pos h (eq930 r) rfl
  let h3 := pos h (eq929 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23855 (r : Model) : Yes (asgn r) (seeds 23855) :=
  moveClause r 23855 (sparseMask 0x8ac08b008b235a6) (by decide +kernel) fun h =>
  let h0 := pos h (eq7166 r) rfl
  let h1 := pos h (eq1114 r) rfl
  let h2 := pos h (eq1113 r) rfl
  let h3 := pos h (eq1111 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23856 (r : Model) : Yes (asgn r) (seeds 23856) :=
  moveClause r 23856 (sparseMask 0x936093a093c35a8) (by decide +kernel) fun h =>
  let h0 := pos h (eq7167 r) rfl
  let h1 := pos h (eq1183 r) rfl
  let h2 := pos h (eq1182 r) rfl
  let h3 := pos h (eq1180 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23857 (r : Model) : Yes (asgn r) (seeds 23857) :=
  moveClause r 23857 (sparseMask 0x9a209a609a835aa) (by decide +kernel) fun h =>
  let h0 := pos h (eq7168 r) rfl
  let h1 := pos h (eq1237 r) rfl
  let h2 := pos h (eq1236 r) rfl
  let h3 := pos h (eq1234 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23859 (r : Model) : Yes (asgn r) (seeds 23859) :=
  moveClause r 23859 (sparseMask 0x5760578057c057e35ac) (by decide +kernel) fun h =>
  let h0 := pos h (eq7169 r) rfl
  let h1 := pos h (eq704 r) rfl
  let h2 := pos h (eq703 r) rfl
  let h3 := pos h (eq701 r) rfl
  let h4 := pos h (eq700 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23860 (r : Model) : Yes (asgn r) (seeds 23860) :=
  moveClause r 23860 (sparseMask 0x4740476047a047c35ae) (by decide +kernel) fun h =>
  let h0 := pos h (eq7170 r) rfl
  let h1 := pos h (eq575 r) rfl
  let h2 := pos h (eq574 r) rfl
  let h3 := pos h (eq572 r) rfl
  let h4 := pos h (eq571 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23862 (r : Model) : Yes (asgn r) (seeds 23862) :=
  moveClause r 23862 (sparseMask 0x73e0742074435b0) (by decide +kernel) fun h =>
  let h0 := pos h (eq7171 r) rfl
  let h1 := pos h (eq931 r) rfl
  let h2 := pos h (eq930 r) rfl
  let h3 := pos h (eq928 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23863 (r : Model) : Yes (asgn r) (seeds 23863) :=
  moveClause r 23863 (sparseMask 0x8000804080635b2) (by decide +kernel) fun h =>
  let h0 := pos h (eq7172 r) rfl
  let h1 := pos h (eq1028 r) rfl
  let h2 := pos h (eq1027 r) rfl
  let h3 := pos h (eq1025 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23864 (r : Model) : Yes (asgn r) (seeds 23864) :=
  moveClause r 23864 (sparseMask 0x9360938093c35b4) (by decide +kernel) fun h =>
  let h0 := pos h (eq7173 r) rfl
  let h1 := pos h (eq1183 r) rfl
  let h2 := pos h (eq1181 r) rfl
  let h3 := pos h (eq1180 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23866 (r : Model) : Yes (asgn r) (seeds 23866) :=
  moveClause r 23866 (sparseMask 0x9a209a409a835b6) (by decide +kernel) fun h =>
  let h0 := pos h (eq7174 r) rfl
  let h1 := pos h (eq1237 r) rfl
  let h2 := pos h (eq1235 r) rfl
  let h3 := pos h (eq1234 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23868 (r : Model) : Yes (asgn r) (seeds 23868) :=
  moveClause r 23868 (sparseMask 0x5760578057a057e35b8) (by decide +kernel) fun h =>
  let h0 := pos h (eq7175 r) rfl
  let h1 := pos h (eq704 r) rfl
  let h2 := pos h (eq702 r) rfl
  let h3 := pos h (eq701 r) rfl
  let h4 := pos h (eq700 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23869 (r : Model) : Yes (asgn r) (seeds 23869) :=
  moveClause r 23869 (sparseMask 0x47404760478047c35ba) (by decide +kernel) fun h =>
  let h0 := pos h (eq7176 r) rfl
  let h1 := pos h (eq575 r) rfl
  let h2 := pos h (eq573 r) rfl
  let h3 := pos h (eq572 r) rfl
  let h4 := pos h (eq571 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23870 (r : Model) : Yes (asgn r) (seeds 23870) :=
  moveClause r 23870 (sparseMask 0x73e0740074435bc) (by decide +kernel) fun h =>
  let h0 := pos h (eq7177 r) rfl
  let h1 := pos h (eq931 r) rfl
  let h2 := pos h (eq929 r) rfl
  let h3 := pos h (eq928 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23872 (r : Model) : Yes (asgn r) (seeds 23872) :=
  moveClause r 23872 (sparseMask 0x8000802080635be) (by decide +kernel) fun h =>
  let h0 := pos h (eq7178 r) rfl
  let h1 := pos h (eq1028 r) rfl
  let h2 := pos h (eq1026 r) rfl
  let h3 := pos h (eq1025 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23873 (r : Model) : Yes (asgn r) (seeds 23873) :=
  moveClause r 23873 (sparseMask 0x8ac08ae08b235c0) (by decide +kernel) fun h =>
  let h0 := pos h (eq7179 r) rfl
  let h1 := pos h (eq1114 r) rfl
  let h2 := pos h (eq1112 r) rfl
  let h3 := pos h (eq1111 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23874 (r : Model) : Yes (asgn r) (seeds 23874) :=
  moveClause r 23874 (sparseMask 0x9a209a409a635c2) (by decide +kernel) fun h =>
  let h0 := pos h (eq7180 r) rfl
  let h1 := pos h (eq1236 r) rfl
  let h2 := pos h (eq1235 r) rfl
  let h3 := pos h (eq1234 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23876 (r : Model) : Yes (asgn r) (seeds 23876) :=
  moveClause r 23876 (sparseMask 0x5760578057a057c35c4) (by decide +kernel) fun h =>
  let h0 := pos h (eq7181 r) rfl
  let h1 := pos h (eq703 r) rfl
  let h2 := pos h (eq702 r) rfl
  let h3 := pos h (eq701 r) rfl
  let h4 := pos h (eq700 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23877 (r : Model) : Yes (asgn r) (seeds 23877) :=
  moveClause r 23877 (sparseMask 0x47404760478047a35c6) (by decide +kernel) fun h =>
  let h0 := pos h (eq7182 r) rfl
  let h1 := pos h (eq574 r) rfl
  let h2 := pos h (eq573 r) rfl
  let h3 := pos h (eq572 r) rfl
  let h4 := pos h (eq571 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed23878 (r : Model) : Yes (asgn r) (seeds 23878) :=
  moveClause r 23878 (sparseMask 0x73e0740074235c8) (by decide +kernel) fun h =>
  let h0 := pos h (eq7183 r) rfl
  let h1 := pos h (eq930 r) rfl
  let h2 := pos h (eq929 r) rfl
  let h3 := pos h (eq928 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23879 (r : Model) : Yes (asgn r) (seeds 23879) :=
  moveClause r 23879 (sparseMask 0x8000802080435ca) (by decide +kernel) fun h =>
  let h0 := pos h (eq7184 r) rfl
  let h1 := pos h (eq1027 r) rfl
  let h2 := pos h (eq1026 r) rfl
  let h3 := pos h (eq1025 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23880 (r : Model) : Yes (asgn r) (seeds 23880) :=
  moveClause r 23880 (sparseMask 0x8ac08ae08b035cc) (by decide +kernel) fun h =>
  let h0 := pos h (eq7185 r) rfl
  let h1 := pos h (eq1113 r) rfl
  let h2 := pos h (eq1112 r) rfl
  let h3 := pos h (eq1111 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23881 (r : Model) : Yes (asgn r) (seeds 23881) :=
  moveClause r 23881 (sparseMask 0x9360938093a35ce) (by decide +kernel) fun h =>
  let h0 := pos h (eq7186 r) rfl
  let h1 := pos h (eq1182 r) rfl
  let h2 := pos h (eq1181 r) rfl
  let h3 := pos h (eq1180 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23895 (r : Model) : Yes (asgn r) (seeds 23895) :=
  moveClause r 23895 (sparseMask 0x8160818081a35d0) (by decide +kernel) fun h =>
  let h0 := pos h (eq7187 r) rfl
  let h1 := pos h (eq1038 r) rfl
  let h2 := pos h (eq1037 r) rfl
  let h3 := pos h (eq1036 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23897 (r : Model) : Yes (asgn r) (seeds 23897) :=
  moveClause r 23897 (sparseMask 0x8c008c208c435d2) (by decide +kernel) fun h =>
  let h0 := pos h (eq7188 r) rfl
  let h1 := pos h (eq1123 r) rfl
  let h2 := pos h (eq1122 r) rfl
  let h3 := pos h (eq1121 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23899 (r : Model) : Yes (asgn r) (seeds 23899) :=
  moveClause r 23899 (sparseMask 0x94535d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq7189 r) rfl
  let h1 := neg h (eq1188 r) rfl
  h0.2.2 h1

theorem seed23900 (r : Model) : Yes (asgn r) (seeds 23900) :=
  moveClause r 23900 (sparseMask 0x9460948094a35d4) (by decide +kernel) fun h =>
  let h0 := pos h (eq7189 r) rfl
  let h1 := pos h (eq1190 r) rfl
  let h2 := pos h (eq1189 r) rfl
  let h3 := pos h (eq1188 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23902 (r : Model) : Yes (asgn r) (seeds 23902) :=
  moveClause r 23902 (sparseMask 0x9b009b209b435d6) (by decide +kernel) fun h =>
  let h0 := pos h (eq7190 r) rfl
  let h1 := pos h (eq1243 r) rfl
  let h2 := pos h (eq1242 r) rfl
  let h3 := pos h (eq1241 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23905 (r : Model) : Yes (asgn r) (seeds 23905) :=
  moveClause r 23905 (sparseMask 0x7560758075a35d8) (by decide +kernel) fun h =>
  let h0 := pos h (eq7191 r) rfl
  let h1 := pos h (eq942 r) rfl
  let h2 := pos h (eq941 r) rfl
  let h3 := pos h (eq940 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23907 (r : Model) : Yes (asgn r) (seeds 23907) :=
  moveClause r 23907 (sparseMask 0x8be08c208c435da) (by decide +kernel) fun h =>
  let h0 := pos h (eq7192 r) rfl
  let h1 := pos h (eq1123 r) rfl
  let h2 := pos h (eq1122 r) rfl
  let h3 := pos h (eq1120 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23909 (r : Model) : Yes (asgn r) (seeds 23909) :=
  moveClause r 23909 (sparseMask 0x9440948094a35dc) (by decide +kernel) fun h =>
  let h0 := pos h (eq7193 r) rfl
  let h1 := pos h (eq1190 r) rfl
  let h2 := pos h (eq1189 r) rfl
  let h3 := pos h (eq1187 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23910 (r : Model) : Yes (asgn r) (seeds 23910) :=
  moveClause r 23910 (sparseMask 0x9ae09b209b435de) (by decide +kernel) fun h =>
  let h0 := pos h (eq7194 r) rfl
  let h1 := pos h (eq1243 r) rfl
  let h2 := pos h (eq1242 r) rfl
  let h3 := pos h (eq1240 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23913 (r : Model) : Yes (asgn r) (seeds 23913) :=
  moveClause r 23913 (sparseMask 0x7540758075a35e0) (by decide +kernel) fun h =>
  let h0 := pos h (eq7195 r) rfl
  let h1 := pos h (eq942 r) rfl
  let h2 := pos h (eq941 r) rfl
  let h3 := pos h (eq939 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23915 (r : Model) : Yes (asgn r) (seeds 23915) :=
  moveClause r 23915 (sparseMask 0x8140818081a35e2) (by decide +kernel) fun h =>
  let h0 := pos h (eq7196 r) rfl
  let h1 := pos h (eq1038 r) rfl
  let h2 := pos h (eq1037 r) rfl
  let h3 := pos h (eq1035 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23917 (r : Model) : Yes (asgn r) (seeds 23917) :=
  moveClause r 23917 (sparseMask 0x9440946094a35e4) (by decide +kernel) fun h =>
  let h0 := pos h (eq7197 r) rfl
  let h1 := pos h (eq1190 r) rfl
  let h2 := pos h (eq1188 r) rfl
  let h3 := pos h (eq1187 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23919 (r : Model) : Yes (asgn r) (seeds 23919) :=
  moveClause r 23919 (sparseMask 0x9ae09b009b435e6) (by decide +kernel) fun h =>
  let h0 := pos h (eq7198 r) rfl
  let h1 := pos h (eq1243 r) rfl
  let h2 := pos h (eq1241 r) rfl
  let h3 := pos h (eq1240 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23921 (r : Model) : Yes (asgn r) (seeds 23921) :=
  moveClause r 23921 (sparseMask 0x7540756075a35e8) (by decide +kernel) fun h =>
  let h0 := pos h (eq7199 r) rfl
  let h1 := pos h (eq942 r) rfl
  let h2 := pos h (eq940 r) rfl
  let h3 := pos h (eq939 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23922 (r : Model) : Yes (asgn r) (seeds 23922) :=
  moveClause r 23922 (sparseMask 0x8140816081a35ea) (by decide +kernel) fun h =>
  let h0 := pos h (eq7200 r) rfl
  let h1 := pos h (eq1038 r) rfl
  let h2 := pos h (eq1036 r) rfl
  let h3 := pos h (eq1035 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23923 (r : Model) : Yes (asgn r) (seeds 23923) :=
  moveClause r 23923 (sparseMask 0x8be08c008c435ec) (by decide +kernel) fun h =>
  let h0 := pos h (eq7201 r) rfl
  let h1 := pos h (eq1123 r) rfl
  let h2 := pos h (eq1121 r) rfl
  let h3 := pos h (eq1120 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23924 (r : Model) : Yes (asgn r) (seeds 23924) :=
  moveClause r 23924 (sparseMask 0x9ae09b009b235ee) (by decide +kernel) fun h =>
  let h0 := pos h (eq7202 r) rfl
  let h1 := pos h (eq1242 r) rfl
  let h2 := pos h (eq1241 r) rfl
  let h3 := pos h (eq1240 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23926 (r : Model) : Yes (asgn r) (seeds 23926) :=
  moveClause r 23926 (sparseMask 0x7540756075835f0) (by decide +kernel) fun h =>
  let h0 := pos h (eq7203 r) rfl
  let h1 := pos h (eq941 r) rfl
  let h2 := pos h (eq940 r) rfl
  let h3 := pos h (eq939 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23927 (r : Model) : Yes (asgn r) (seeds 23927) :=
  moveClause r 23927 (sparseMask 0x8140816081835f2) (by decide +kernel) fun h =>
  let h0 := pos h (eq7204 r) rfl
  let h1 := pos h (eq1037 r) rfl
  let h2 := pos h (eq1036 r) rfl
  let h3 := pos h (eq1035 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23928 (r : Model) : Yes (asgn r) (seeds 23928) :=
  moveClause r 23928 (sparseMask 0x8be08c008c235f4) (by decide +kernel) fun h =>
  let h0 := pos h (eq7205 r) rfl
  let h1 := pos h (eq1122 r) rfl
  let h2 := pos h (eq1121 r) rfl
  let h3 := pos h (eq1120 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed23929 (r : Model) : Yes (asgn r) (seeds 23929) :=
  moveClause r 23929 (sparseMask 0x9440946094835f6) (by decide +kernel) fun h =>
  let h0 := pos h (eq7206 r) rfl
  let h1 := pos h (eq1189 r) rfl
  let h2 := pos h (eq1188 r) rfl
  let h3 := pos h (eq1187 r) rfl
  h0 ⟨h1,h2,h3⟩

end ElevenFiveSAT
