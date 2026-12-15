import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed24840 (r : Model) : Yes (asgn r) (seeds 24840) :=
  moveClause r 24840 (sparseMask 0x3860388038c384e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7506 r) rfl
  let h1 := pos h (eq455 r) rfl
  let h2 := pos h (eq453 r) rfl
  let h3 := pos h (eq452 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24841 (r : Model) : Yes (asgn r) (seeds 24841) :=
  moveClause r 24841 (sparseMask 0x7260728072c3850) (by decide +kernel) fun h =>
  let h0 := pos h (eq7507 r) rfl
  let h1 := pos h (eq919 r) rfl
  let h2 := pos h (eq917 r) rfl
  let h3 := pos h (eq916 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24842 (r : Model) : Yes (asgn r) (seeds 24842) :=
  moveClause r 24842 (sparseMask 0x3a003a43852) (by decide +kernel) fun h =>
  let h0 := pos h (eq7508 r) rfl
  let h1 := pos h (eq467 r) rfl
  let h2 := pos h (eq465 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24843 (r : Model) : Yes (asgn r) (seeds 24843) :=
  moveClause r 24843 (sparseMask 0x7ea07ec07f03854) (by decide +kernel) fun h =>
  let h0 := pos h (eq7509 r) rfl
  let h1 := pos h (eq1017 r) rfl
  let h2 := pos h (eq1015 r) rfl
  let h3 := pos h (eq1014 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24844 (r : Model) : Yes (asgn r) (seeds 24844) :=
  moveClause r 24844 (sparseMask 0x9260928092a3856) (by decide +kernel) fun h =>
  let h0 := pos h (eq7510 r) rfl
  let h1 := pos h (eq1174 r) rfl
  let h2 := pos h (eq1173 r) rfl
  let h3 := pos h (eq1172 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24861 (r : Model) : Yes (asgn r) (seeds 24861) :=
  moveClause r 24861 (sparseMask 0x57405760578057e3858) (by decide +kernel) fun h =>
  let h0 := pos h (eq7511 r) rfl
  let h1 := pos h (eq704 r) rfl
  let h2 := pos h (eq701 r) rfl
  let h3 := pos h (eq700 r) rfl
  let h4 := pos h (eq699 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24862 (r : Model) : Yes (asgn r) (seeds 24862) :=
  moveClause r 24862 (sparseMask 0x47204740476047c385a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7512 r) rfl
  let h1 := pos h (eq575 r) rfl
  let h2 := pos h (eq572 r) rfl
  let h3 := pos h (eq571 r) rfl
  let h4 := pos h (eq570 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24864 (r : Model) : Yes (asgn r) (seeds 24864) :=
  moveClause r 24864 (sparseMask 0x6640666066c385c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7513 r) rfl
  let h1 := pos h (eq823 r) rfl
  let h2 := pos h (eq820 r) rfl
  let h3 := pos h (eq819 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24865 (r : Model) : Yes (asgn r) (seeds 24865) :=
  moveClause r 24865 (sparseMask 0x48e04900496385e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7514 r) rfl
  let h1 := pos h (eq588 r) rfl
  let h2 := pos h (eq585 r) rfl
  let h3 := pos h (eq584 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24866 (r : Model) : Yes (asgn r) (seeds 24866) :=
  moveClause r 24866 (sparseMask 0x73c073e07443860) (by decide +kernel) fun h =>
  let h0 := pos h (eq7515 r) rfl
  let h1 := pos h (eq931 r) rfl
  let h2 := pos h (eq928 r) rfl
  let h3 := pos h (eq927 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24867 (r : Model) : Yes (asgn r) (seeds 24867) :=
  moveClause r 24867 (sparseMask 0x4a804ae3862) (by decide +kernel) fun h =>
  let h0 := pos h (eq7516 r) rfl
  let h1 := pos h (eq600 r) rfl
  let h2 := pos h (eq597 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24868 (r : Model) : Yes (asgn r) (seeds 24868) :=
  moveClause r 24868 (sparseMask 0x7fe080008063864) (by decide +kernel) fun h =>
  let h0 := pos h (eq7517 r) rfl
  let h1 := pos h (eq1028 r) rfl
  let h2 := pos h (eq1025 r) rfl
  let h3 := pos h (eq1024 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24869 (r : Model) : Yes (asgn r) (seeds 24869) :=
  moveClause r 24869 (sparseMask 0x9a009a209a43866) (by decide +kernel) fun h =>
  let h0 := pos h (eq7518 r) rfl
  let h1 := pos h (eq1235 r) rfl
  let h2 := pos h (eq1234 r) rfl
  let h3 := pos h (eq1233 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24871 (r : Model) : Yes (asgn r) (seeds 24871) :=
  moveClause r 24871 (sparseMask 0x57405760578057c3868) (by decide +kernel) fun h =>
  let h0 := pos h (eq7519 r) rfl
  let h1 := pos h (eq703 r) rfl
  let h2 := pos h (eq701 r) rfl
  let h3 := pos h (eq700 r) rfl
  let h4 := pos h (eq699 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24872 (r : Model) : Yes (asgn r) (seeds 24872) :=
  moveClause r 24872 (sparseMask 0x47204740476047a386a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7520 r) rfl
  let h1 := pos h (eq574 r) rfl
  let h2 := pos h (eq572 r) rfl
  let h3 := pos h (eq571 r) rfl
  let h4 := pos h (eq570 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24874 (r : Model) : Yes (asgn r) (seeds 24874) :=
  moveClause r 24874 (sparseMask 0x6640666066a386c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7521 r) rfl
  let h1 := pos h (eq822 r) rfl
  let h2 := pos h (eq820 r) rfl
  let h3 := pos h (eq819 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24875 (r : Model) : Yes (asgn r) (seeds 24875) :=
  moveClause r 24875 (sparseMask 0x48e04900494386e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7522 r) rfl
  let h1 := pos h (eq587 r) rfl
  let h2 := pos h (eq585 r) rfl
  let h3 := pos h (eq584 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24877 (r : Model) : Yes (asgn r) (seeds 24877) :=
  moveClause r 24877 (sparseMask 0x73c073e07423870) (by decide +kernel) fun h =>
  let h0 := pos h (eq7523 r) rfl
  let h1 := pos h (eq930 r) rfl
  let h2 := pos h (eq928 r) rfl
  let h3 := pos h (eq927 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24878 (r : Model) : Yes (asgn r) (seeds 24878) :=
  moveClause r 24878 (sparseMask 0x4a804ac3872) (by decide +kernel) fun h =>
  let h0 := pos h (eq7524 r) rfl
  let h1 := pos h (eq599 r) rfl
  let h2 := pos h (eq597 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24879 (r : Model) : Yes (asgn r) (seeds 24879) :=
  moveClause r 24879 (sparseMask 0x7fe080008043874) (by decide +kernel) fun h =>
  let h0 := pos h (eq7525 r) rfl
  let h1 := pos h (eq1027 r) rfl
  let h2 := pos h (eq1025 r) rfl
  let h3 := pos h (eq1024 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24881 (r : Model) : Yes (asgn r) (seeds 24881) :=
  moveClause r 24881 (sparseMask 0x934093609383876) (by decide +kernel) fun h =>
  let h0 := pos h (eq7526 r) rfl
  let h1 := pos h (eq1181 r) rfl
  let h2 := pos h (eq1180 r) rfl
  let h3 := pos h (eq1179 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24904 (r : Model) : Yes (asgn r) (seeds 24904) :=
  moveClause r 24904 (sparseMask 0x67c067e06843878) (by decide +kernel) fun h =>
  let h0 := pos h (eq7527 r) rfl
  let h1 := pos h (eq835 r) rfl
  let h2 := pos h (eq832 r) rfl
  let h3 := pos h (eq831 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24905 (r : Model) : Yes (asgn r) (seeds 24905) :=
  moveClause r 24905 (sparseMask 0x59005920598387a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7528 r) rfl
  let h1 := pos h (eq717 r) rfl
  let h2 := pos h (eq714 r) rfl
  let h3 := pos h (eq713 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24907 (r : Model) : Yes (asgn r) (seeds 24907) :=
  moveClause r 24907 (sparseMask 0x7520754075a387c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7529 r) rfl
  let h1 := pos h (eq942 r) rfl
  let h2 := pos h (eq939 r) rfl
  let h3 := pos h (eq938 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24908 (r : Model) : Yes (asgn r) (seeds 24908) :=
  moveClause r 24908 (sparseMask 0x5aa05b0387e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7530 r) rfl
  let h1 := pos h (eq729 r) rfl
  let h2 := pos h (eq726 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24910 (r : Model) : Yes (asgn r) (seeds 24910) :=
  moveClause r 24910 (sparseMask 0x8120814081a3880) (by decide +kernel) fun h =>
  let h0 := pos h (eq7531 r) rfl
  let h1 := pos h (eq1038 r) rfl
  let h2 := pos h (eq1035 r) rfl
  let h3 := pos h (eq1034 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24912 (r : Model) : Yes (asgn r) (seeds 24912) :=
  moveClause r 24912 (sparseMask 0x9ac09ae09b03882) (by decide +kernel) fun h =>
  let h0 := pos h (eq7532 r) rfl
  let h1 := pos h (eq1241 r) rfl
  let h2 := pos h (eq1240 r) rfl
  let h3 := pos h (eq1239 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24916 (r : Model) : Yes (asgn r) (seeds 24916) :=
  moveClause r 24916 (sparseMask 0x67c067e06823884) (by decide +kernel) fun h =>
  let h0 := pos h (eq7533 r) rfl
  let h1 := pos h (eq834 r) rfl
  let h2 := pos h (eq832 r) rfl
  let h3 := pos h (eq831 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24917 (r : Model) : Yes (asgn r) (seeds 24917) :=
  moveClause r 24917 (sparseMask 0x590059205963886) (by decide +kernel) fun h =>
  let h0 := pos h (eq7534 r) rfl
  let h1 := pos h (eq716 r) rfl
  let h2 := pos h (eq714 r) rfl
  let h3 := pos h (eq713 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24918 (r : Model) : Yes (asgn r) (seeds 24918) :=
  moveClause r 24918 (sparseMask 0x752075407583888) (by decide +kernel) fun h =>
  let h0 := pos h (eq7535 r) rfl
  let h1 := pos h (eq941 r) rfl
  let h2 := pos h (eq939 r) rfl
  let h3 := pos h (eq938 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24919 (r : Model) : Yes (asgn r) (seeds 24919) :=
  moveClause r 24919 (sparseMask 0x5aa05ae388a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7536 r) rfl
  let h1 := pos h (eq728 r) rfl
  let h2 := pos h (eq726 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24921 (r : Model) : Yes (asgn r) (seeds 24921) :=
  moveClause r 24921 (sparseMask 0x81208140818388c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7537 r) rfl
  let h1 := pos h (eq1037 r) rfl
  let h2 := pos h (eq1035 r) rfl
  let h3 := pos h (eq1034 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24923 (r : Model) : Yes (asgn r) (seeds 24923) :=
  moveClause r 24923 (sparseMask 0x94209440946388e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7538 r) rfl
  let h1 := pos h (eq1188 r) rfl
  let h2 := pos h (eq1187 r) rfl
  let h3 := pos h (eq1186 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24945 (r : Model) : Yes (asgn r) (seeds 24945) :=
  moveClause r 24945 (sparseMask 0x768076e3890) (by decide +kernel) fun h =>
  let h0 := pos h (eq7539 r) rfl
  let h1 := pos h (eq952 r) rfl
  let h2 := pos h (eq949 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24946 (r : Model) : Yes (asgn r) (seeds 24946) :=
  moveClause r 24946 (sparseMask 0x694069a3892) (by decide +kernel) fun h =>
  let h0 := pos h (eq7540 r) rfl
  let h1 := pos h (eq846 r) rfl
  let h2 := pos h (eq843 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24948 (r : Model) : Yes (asgn r) (seeds 24948) :=
  moveClause r 24948 (sparseMask 0x826082c3894) (by decide +kernel) fun h =>
  let h0 := pos h (eq7541 r) rfl
  let h1 := pos h (eq1047 r) rfl
  let h2 := pos h (eq1044 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24950 (r : Model) : Yes (asgn r) (seeds 24950) :=
  moveClause r 24950 (sparseMask 0x9b809ba3896) (by decide +kernel) fun h =>
  let h0 := pos h (eq7542 r) rfl
  let h1 := pos h (eq1246 r) rfl
  let h2 := pos h (eq1245 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24952 (r : Model) : Yes (asgn r) (seeds 24952) :=
  moveClause r 24952 (sparseMask 0x768076c3898) (by decide +kernel) fun h =>
  let h0 := pos h (eq7543 r) rfl
  let h1 := pos h (eq951 r) rfl
  let h2 := pos h (eq949 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24953 (r : Model) : Yes (asgn r) (seeds 24953) :=
  moveClause r 24953 (sparseMask 0x6940698389a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7544 r) rfl
  let h1 := pos h (eq845 r) rfl
  let h2 := pos h (eq843 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24955 (r : Model) : Yes (asgn r) (seeds 24955) :=
  moveClause r 24955 (sparseMask 0x826082a389c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7545 r) rfl
  let h1 := pos h (eq1046 r) rfl
  let h2 := pos h (eq1044 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24957 (r : Model) : Yes (asgn r) (seeds 24957) :=
  moveClause r 24957 (sparseMask 0x9500952389e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7546 r) rfl
  let h1 := pos h (eq1194 r) rfl
  let h2 := pos h (eq1193 r) rfl
  h0 ⟨h1,h2⟩

end ElevenFiveSAT
