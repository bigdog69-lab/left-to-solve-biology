import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed24787 (r : Model) : Yes (asgn r) (seeds 24787) :=
  moveClause r 24787 (sparseMask 0x3260328032a03303800) (by decide +kernel) fun h =>
  let h0 := pos h (eq7467 r) rfl
  let h1 := pos h (eq409 r) rfl
  let h2 := pos h (eq406 r) rfl
  let h3 := pos h (eq405 r) rfl
  let h4 := pos h (eq404 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24788 (r : Model) : Yes (asgn r) (seeds 24788) :=
  moveClause r 24788 (sparseMask 0x218021a021c02223802) (by decide +kernel) fun h =>
  let h0 := pos h (eq7468 r) rfl
  let h1 := pos h (eq274 r) rfl
  let h2 := pos h (eq271 r) rfl
  let h3 := pos h (eq270 r) rfl
  let h4 := pos h (eq269 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24789 (r : Model) : Yes (asgn r) (seeds 24789) :=
  moveClause r 24789 (sparseMask 0x43404360438043e3804) (by decide +kernel) fun h =>
  let h0 := pos h (eq7469 r) rfl
  let h1 := pos h (eq544 r) rfl
  let h2 := pos h (eq541 r) rfl
  let h3 := pos h (eq540 r) rfl
  let h4 := pos h (eq539 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24790 (r : Model) : Yes (asgn r) (seeds 24790) :=
  moveClause r 24790 (sparseMask 0x23a023c023e02443806) (by decide +kernel) fun h =>
  let h0 := pos h (eq7470 r) rfl
  let h1 := pos h (eq291 r) rfl
  let h2 := pos h (eq288 r) rfl
  let h3 := pos h (eq287 r) rfl
  let h4 := pos h (eq286 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24791 (r : Model) : Yes (asgn r) (seeds 24791) :=
  moveClause r 24791 (sparseMask 0x53c053e054005463808) (by decide +kernel) fun h =>
  let h0 := pos h (eq7471 r) rfl
  let h1 := pos h (eq676 r) rfl
  let h2 := pos h (eq673 r) rfl
  let h3 := pos h (eq672 r) rfl
  let h4 := pos h (eq671 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24792 (r : Model) : Yes (asgn r) (seeds 24792) :=
  moveClause r 24792 (sparseMask 0x25c025e02600266380a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7472 r) rfl
  let h1 := pos h (eq308 r) rfl
  let h2 := pos h (eq305 r) rfl
  let h3 := pos h (eq304 r) rfl
  let h4 := pos h (eq303 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24793 (r : Model) : Yes (asgn r) (seeds 24793) :=
  moveClause r 24793 (sparseMask 0x6340636063c380c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7473 r) rfl
  let h1 := pos h (eq799 r) rfl
  let h2 := pos h (eq796 r) rfl
  let h3 := pos h (eq795 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24794 (r : Model) : Yes (asgn r) (seeds 24794) :=
  moveClause r 24794 (sparseMask 0x278027a0280380e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7474 r) rfl
  let h1 := pos h (eq321 r) rfl
  let h2 := pos h (eq318 r) rfl
  let h3 := pos h (eq317 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24795 (r : Model) : Yes (asgn r) (seeds 24795) :=
  moveClause r 24795 (sparseMask 0x710071207183810) (by decide +kernel) fun h =>
  let h0 := pos h (eq7475 r) rfl
  let h1 := pos h (eq909 r) rfl
  let h2 := pos h (eq906 r) rfl
  let h3 := pos h (eq905 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24796 (r : Model) : Yes (asgn r) (seeds 24796) :=
  moveClause r 24796 (sparseMask 0x29202983812) (by decide +kernel) fun h =>
  let h0 := pos h (eq7476 r) rfl
  let h1 := pos h (eq333 r) rfl
  let h2 := pos h (eq330 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24797 (r : Model) : Yes (asgn r) (seeds 24797) :=
  moveClause r 24797 (sparseMask 0x7d607d807de3814) (by decide +kernel) fun h =>
  let h0 := pos h (eq7477 r) rfl
  let h1 := pos h (eq1008 r) rfl
  let h2 := pos h (eq1005 r) rfl
  let h3 := pos h (eq1004 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24798 (r : Model) : Yes (asgn r) (seeds 24798) :=
  moveClause r 24798 (sparseMask 0x988098a098c3816) (by decide +kernel) fun h =>
  let h0 := pos h (eq7478 r) rfl
  let h1 := pos h (eq1223 r) rfl
  let h2 := pos h (eq1222 r) rfl
  let h3 := pos h (eq1221 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24799 (r : Model) : Yes (asgn r) (seeds 24799) :=
  moveClause r 24799 (sparseMask 0x3260328032a032e3818) (by decide +kernel) fun h =>
  let h0 := pos h (eq7479 r) rfl
  let h1 := pos h (eq408 r) rfl
  let h2 := pos h (eq406 r) rfl
  let h3 := pos h (eq405 r) rfl
  let h4 := pos h (eq404 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24800 (r : Model) : Yes (asgn r) (seeds 24800) :=
  moveClause r 24800 (sparseMask 0x218021a021c0220381a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7480 r) rfl
  let h1 := pos h (eq273 r) rfl
  let h2 := pos h (eq271 r) rfl
  let h3 := pos h (eq270 r) rfl
  let h4 := pos h (eq269 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24801 (r : Model) : Yes (asgn r) (seeds 24801) :=
  moveClause r 24801 (sparseMask 0x43404360438043c381c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7481 r) rfl
  let h1 := pos h (eq543 r) rfl
  let h2 := pos h (eq541 r) rfl
  let h3 := pos h (eq540 r) rfl
  let h4 := pos h (eq539 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24802 (r : Model) : Yes (asgn r) (seeds 24802) :=
  moveClause r 24802 (sparseMask 0x23a023c023e0242381e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7482 r) rfl
  let h1 := pos h (eq290 r) rfl
  let h2 := pos h (eq288 r) rfl
  let h3 := pos h (eq287 r) rfl
  let h4 := pos h (eq286 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24803 (r : Model) : Yes (asgn r) (seeds 24803) :=
  moveClause r 24803 (sparseMask 0x53c053e054005443820) (by decide +kernel) fun h =>
  let h0 := pos h (eq7483 r) rfl
  let h1 := pos h (eq675 r) rfl
  let h2 := pos h (eq673 r) rfl
  let h3 := pos h (eq672 r) rfl
  let h4 := pos h (eq671 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24804 (r : Model) : Yes (asgn r) (seeds 24804) :=
  moveClause r 24804 (sparseMask 0x25c025e026002643822) (by decide +kernel) fun h =>
  let h0 := pos h (eq7484 r) rfl
  let h1 := pos h (eq307 r) rfl
  let h2 := pos h (eq305 r) rfl
  let h3 := pos h (eq304 r) rfl
  let h4 := pos h (eq303 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24805 (r : Model) : Yes (asgn r) (seeds 24805) :=
  moveClause r 24805 (sparseMask 0x6340636063a3824) (by decide +kernel) fun h =>
  let h0 := pos h (eq7485 r) rfl
  let h1 := pos h (eq798 r) rfl
  let h2 := pos h (eq796 r) rfl
  let h3 := pos h (eq795 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24806 (r : Model) : Yes (asgn r) (seeds 24806) :=
  moveClause r 24806 (sparseMask 0x278027a027e3826) (by decide +kernel) fun h =>
  let h0 := pos h (eq7486 r) rfl
  let h1 := pos h (eq320 r) rfl
  let h2 := pos h (eq318 r) rfl
  let h3 := pos h (eq317 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24807 (r : Model) : Yes (asgn r) (seeds 24807) :=
  moveClause r 24807 (sparseMask 0x710071207163828) (by decide +kernel) fun h =>
  let h0 := pos h (eq7487 r) rfl
  let h1 := pos h (eq908 r) rfl
  let h2 := pos h (eq906 r) rfl
  let h3 := pos h (eq905 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24808 (r : Model) : Yes (asgn r) (seeds 24808) :=
  moveClause r 24808 (sparseMask 0x2920296382a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7488 r) rfl
  let h1 := pos h (eq332 r) rfl
  let h2 := pos h (eq330 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24809 (r : Model) : Yes (asgn r) (seeds 24809) :=
  moveClause r 24809 (sparseMask 0x7d607d807dc382c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7489 r) rfl
  let h1 := pos h (eq1007 r) rfl
  let h2 := pos h (eq1005 r) rfl
  let h3 := pos h (eq1004 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24810 (r : Model) : Yes (asgn r) (seeds 24810) :=
  moveClause r 24810 (sparseMask 0x918091a091c382e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7490 r) rfl
  let h1 := pos h (eq1167 r) rfl
  let h2 := pos h (eq1166 r) rfl
  let h3 := pos h (eq1165 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24822 (r : Model) : Yes (asgn r) (seeds 24822) :=
  moveClause r 24822 (sparseMask 0x45004520454045a3830) (by decide +kernel) fun h =>
  let h0 := pos h (eq7491 r) rfl
  let h1 := pos h (eq558 r) rfl
  let h2 := pos h (eq555 r) rfl
  let h3 := pos h (eq554 r) rfl
  let h4 := pos h (eq553 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24823 (r : Model) : Yes (asgn r) (seeds 24823) :=
  moveClause r 24823 (sparseMask 0x348034a034c03523832) (by decide +kernel) fun h =>
  let h0 := pos h (eq7492 r) rfl
  let h1 := pos h (eq426 r) rfl
  let h2 := pos h (eq423 r) rfl
  let h3 := pos h (eq422 r) rfl
  let h4 := pos h (eq421 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24825 (r : Model) : Yes (asgn r) (seeds 24825) :=
  moveClause r 24825 (sparseMask 0x558055a055c05623834) (by decide +kernel) fun h =>
  let h0 := pos h (eq7493 r) rfl
  let h1 := pos h (eq690 r) rfl
  let h2 := pos h (eq687 r) rfl
  let h3 := pos h (eq686 r) rfl
  let h4 := pos h (eq685 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24826 (r : Model) : Yes (asgn r) (seeds 24826) :=
  moveClause r 24826 (sparseMask 0x36a036c036e03743836) (by decide +kernel) fun h =>
  let h0 := pos h (eq7494 r) rfl
  let h1 := pos h (eq443 r) rfl
  let h2 := pos h (eq440 r) rfl
  let h3 := pos h (eq439 r) rfl
  let h4 := pos h (eq438 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24828 (r : Model) : Yes (asgn r) (seeds 24828) :=
  moveClause r 24828 (sparseMask 0x64c064e06543838) (by decide +kernel) fun h =>
  let h0 := pos h (eq7495 r) rfl
  let h1 := pos h (eq811 r) rfl
  let h2 := pos h (eq808 r) rfl
  let h3 := pos h (eq807 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24829 (r : Model) : Yes (asgn r) (seeds 24829) :=
  moveClause r 24829 (sparseMask 0x3860388038e383a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7496 r) rfl
  let h1 := pos h (eq456 r) rfl
  let h2 := pos h (eq453 r) rfl
  let h3 := pos h (eq452 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24830 (r : Model) : Yes (asgn r) (seeds 24830) :=
  moveClause r 24830 (sparseMask 0x7260728072e383c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7497 r) rfl
  let h1 := pos h (eq920 r) rfl
  let h2 := pos h (eq917 r) rfl
  let h3 := pos h (eq916 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24831 (r : Model) : Yes (asgn r) (seeds 24831) :=
  moveClause r 24831 (sparseMask 0x3a003a6383e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7498 r) rfl
  let h1 := pos h (eq468 r) rfl
  let h2 := pos h (eq465 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24832 (r : Model) : Yes (asgn r) (seeds 24832) :=
  moveClause r 24832 (sparseMask 0x7ea07ec07f23840) (by decide +kernel) fun h =>
  let h0 := pos h (eq7499 r) rfl
  let h1 := pos h (eq1018 r) rfl
  let h2 := pos h (eq1015 r) rfl
  let h3 := pos h (eq1014 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24833 (r : Model) : Yes (asgn r) (seeds 24833) :=
  moveClause r 24833 (sparseMask 0x994099609983842) (by decide +kernel) fun h =>
  let h0 := pos h (eq7500 r) rfl
  let h1 := pos h (eq1229 r) rfl
  let h2 := pos h (eq1228 r) rfl
  let h3 := pos h (eq1227 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24835 (r : Model) : Yes (asgn r) (seeds 24835) :=
  moveClause r 24835 (sparseMask 0x4500452045404583844) (by decide +kernel) fun h =>
  let h0 := pos h (eq7501 r) rfl
  let h1 := pos h (eq557 r) rfl
  let h2 := pos h (eq555 r) rfl
  let h3 := pos h (eq554 r) rfl
  let h4 := pos h (eq553 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24836 (r : Model) : Yes (asgn r) (seeds 24836) :=
  moveClause r 24836 (sparseMask 0x348034a034c03503846) (by decide +kernel) fun h =>
  let h0 := pos h (eq7502 r) rfl
  let h1 := pos h (eq425 r) rfl
  let h2 := pos h (eq423 r) rfl
  let h3 := pos h (eq422 r) rfl
  let h4 := pos h (eq421 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24837 (r : Model) : Yes (asgn r) (seeds 24837) :=
  moveClause r 24837 (sparseMask 0x558055a055c05603848) (by decide +kernel) fun h =>
  let h0 := pos h (eq7503 r) rfl
  let h1 := pos h (eq689 r) rfl
  let h2 := pos h (eq687 r) rfl
  let h3 := pos h (eq686 r) rfl
  let h4 := pos h (eq685 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24838 (r : Model) : Yes (asgn r) (seeds 24838) :=
  moveClause r 24838 (sparseMask 0x36a036c036e0372384a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7504 r) rfl
  let h1 := pos h (eq442 r) rfl
  let h2 := pos h (eq440 r) rfl
  let h3 := pos h (eq439 r) rfl
  let h4 := pos h (eq438 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24839 (r : Model) : Yes (asgn r) (seeds 24839) :=
  moveClause r 24839 (sparseMask 0x64c064e0652384c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7505 r) rfl
  let h1 := pos h (eq810 r) rfl
  let h2 := pos h (eq808 r) rfl
  let h3 := pos h (eq807 r) rfl
  h0 ⟨h1,h2,h3⟩

end ElevenFiveSAT
