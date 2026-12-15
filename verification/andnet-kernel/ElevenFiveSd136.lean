import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed24480 (r : Model) : Yes (asgn r) (seeds 24480) :=
  moveClause r 24480 (sparseMask 0x558055a05600562375c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7385 r) rfl
  let h1 := pos h (eq690 r) rfl
  let h2 := pos h (eq689 r) rfl
  let h3 := pos h (eq686 r) rfl
  let h4 := pos h (eq685 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24481 (r : Model) : Yes (asgn r) (seeds 24481) :=
  moveClause r 24481 (sparseMask 0x36a036c03720374375e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7386 r) rfl
  let h1 := pos h (eq443 r) rfl
  let h2 := pos h (eq442 r) rfl
  let h3 := pos h (eq439 r) rfl
  let h4 := pos h (eq438 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24482 (r : Model) : Yes (asgn r) (seeds 24482) :=
  moveClause r 24482 (sparseMask 0x64c065206543760) (by decide +kernel) fun h =>
  let h0 := pos h (eq7387 r) rfl
  let h1 := pos h (eq811 r) rfl
  let h2 := pos h (eq810 r) rfl
  let h3 := pos h (eq807 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24483 (r : Model) : Yes (asgn r) (seeds 24483) :=
  moveClause r 24483 (sparseMask 0x386038c038e3762) (by decide +kernel) fun h =>
  let h0 := pos h (eq7388 r) rfl
  let h1 := pos h (eq456 r) rfl
  let h2 := pos h (eq455 r) rfl
  let h3 := pos h (eq452 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24484 (r : Model) : Yes (asgn r) (seeds 24484) :=
  moveClause r 24484 (sparseMask 0x726072c072e3764) (by decide +kernel) fun h =>
  let h0 := pos h (eq7389 r) rfl
  let h1 := pos h (eq920 r) rfl
  let h2 := pos h (eq919 r) rfl
  let h3 := pos h (eq916 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24485 (r : Model) : Yes (asgn r) (seeds 24485) :=
  moveClause r 24485 (sparseMask 0x3a403a63766) (by decide +kernel) fun h =>
  let h0 := pos h (eq7390 r) rfl
  let h1 := pos h (eq468 r) rfl
  let h2 := pos h (eq467 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24486 (r : Model) : Yes (asgn r) (seeds 24486) :=
  moveClause r 24486 (sparseMask 0x9260928092e3768) (by decide +kernel) fun h =>
  let h0 := pos h (eq7391 r) rfl
  let h1 := pos h (eq1176 r) rfl
  let h2 := pos h (eq1173 r) rfl
  let h3 := pos h (eq1172 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24488 (r : Model) : Yes (asgn r) (seeds 24488) :=
  moveClause r 24488 (sparseMask 0x9940996099c376a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7392 r) rfl
  let h1 := pos h (eq1231 r) rfl
  let h2 := pos h (eq1228 r) rfl
  let h3 := pos h (eq1227 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24490 (r : Model) : Yes (asgn r) (seeds 24490) :=
  moveClause r 24490 (sparseMask 0x45004520456045a376c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7393 r) rfl
  let h1 := pos h (eq558 r) rfl
  let h2 := pos h (eq556 r) rfl
  let h3 := pos h (eq554 r) rfl
  let h4 := pos h (eq553 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24491 (r : Model) : Yes (asgn r) (seeds 24491) :=
  moveClause r 24491 (sparseMask 0x348034a034e0352376e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7394 r) rfl
  let h1 := pos h (eq426 r) rfl
  let h2 := pos h (eq424 r) rfl
  let h3 := pos h (eq422 r) rfl
  let h4 := pos h (eq421 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24492 (r : Model) : Yes (asgn r) (seeds 24492) :=
  moveClause r 24492 (sparseMask 0x558055a055e05623770) (by decide +kernel) fun h =>
  let h0 := pos h (eq7395 r) rfl
  let h1 := pos h (eq690 r) rfl
  let h2 := pos h (eq688 r) rfl
  let h3 := pos h (eq686 r) rfl
  let h4 := pos h (eq685 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24493 (r : Model) : Yes (asgn r) (seeds 24493) :=
  moveClause r 24493 (sparseMask 0x36a036c037003743772) (by decide +kernel) fun h =>
  let h0 := pos h (eq7396 r) rfl
  let h1 := pos h (eq443 r) rfl
  let h2 := pos h (eq441 r) rfl
  let h3 := pos h (eq439 r) rfl
  let h4 := pos h (eq438 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24494 (r : Model) : Yes (asgn r) (seeds 24494) :=
  moveClause r 24494 (sparseMask 0x64c065006543774) (by decide +kernel) fun h =>
  let h0 := pos h (eq7397 r) rfl
  let h1 := pos h (eq811 r) rfl
  let h2 := pos h (eq809 r) rfl
  let h3 := pos h (eq807 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24495 (r : Model) : Yes (asgn r) (seeds 24495) :=
  moveClause r 24495 (sparseMask 0x386038a038e3776) (by decide +kernel) fun h =>
  let h0 := pos h (eq7398 r) rfl
  let h1 := pos h (eq456 r) rfl
  let h2 := pos h (eq454 r) rfl
  let h3 := pos h (eq452 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24496 (r : Model) : Yes (asgn r) (seeds 24496) :=
  moveClause r 24496 (sparseMask 0x726072a072e3778) (by decide +kernel) fun h =>
  let h0 := pos h (eq7399 r) rfl
  let h1 := pos h (eq920 r) rfl
  let h2 := pos h (eq918 r) rfl
  let h3 := pos h (eq916 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24497 (r : Model) : Yes (asgn r) (seeds 24497) :=
  moveClause r 24497 (sparseMask 0x3a203a6377a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7400 r) rfl
  let h1 := pos h (eq468 r) rfl
  let h2 := pos h (eq466 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24498 (r : Model) : Yes (asgn r) (seeds 24498) :=
  moveClause r 24498 (sparseMask 0x898089a08a0377c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7401 r) rfl
  let h1 := pos h (eq1105 r) rfl
  let h2 := pos h (eq1102 r) rfl
  let h3 := pos h (eq1101 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24499 (r : Model) : Yes (asgn r) (seeds 24499) :=
  moveClause r 24499 (sparseMask 0x9940996099a377e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7402 r) rfl
  let h1 := pos h (eq1230 r) rfl
  let h2 := pos h (eq1228 r) rfl
  let h3 := pos h (eq1227 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24501 (r : Model) : Yes (asgn r) (seeds 24501) :=
  moveClause r 24501 (sparseMask 0x4500452045604583780) (by decide +kernel) fun h =>
  let h0 := pos h (eq7403 r) rfl
  let h1 := pos h (eq557 r) rfl
  let h2 := pos h (eq556 r) rfl
  let h3 := pos h (eq554 r) rfl
  let h4 := pos h (eq553 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24502 (r : Model) : Yes (asgn r) (seeds 24502) :=
  moveClause r 24502 (sparseMask 0x348034a034e03503782) (by decide +kernel) fun h =>
  let h0 := pos h (eq7404 r) rfl
  let h1 := pos h (eq425 r) rfl
  let h2 := pos h (eq424 r) rfl
  let h3 := pos h (eq422 r) rfl
  let h4 := pos h (eq421 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24503 (r : Model) : Yes (asgn r) (seeds 24503) :=
  moveClause r 24503 (sparseMask 0x558055a055e05603784) (by decide +kernel) fun h =>
  let h0 := pos h (eq7405 r) rfl
  let h1 := pos h (eq689 r) rfl
  let h2 := pos h (eq688 r) rfl
  let h3 := pos h (eq686 r) rfl
  let h4 := pos h (eq685 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24504 (r : Model) : Yes (asgn r) (seeds 24504) :=
  moveClause r 24504 (sparseMask 0x36a036c037003723786) (by decide +kernel) fun h =>
  let h0 := pos h (eq7406 r) rfl
  let h1 := pos h (eq442 r) rfl
  let h2 := pos h (eq441 r) rfl
  let h3 := pos h (eq439 r) rfl
  let h4 := pos h (eq438 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24506 (r : Model) : Yes (asgn r) (seeds 24506) :=
  moveClause r 24506 (sparseMask 0x64c065006523788) (by decide +kernel) fun h =>
  let h0 := pos h (eq7407 r) rfl
  let h1 := pos h (eq810 r) rfl
  let h2 := pos h (eq809 r) rfl
  let h3 := pos h (eq807 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24507 (r : Model) : Yes (asgn r) (seeds 24507) :=
  moveClause r 24507 (sparseMask 0x386038a038c378a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7408 r) rfl
  let h1 := pos h (eq455 r) rfl
  let h2 := pos h (eq454 r) rfl
  let h3 := pos h (eq452 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24508 (r : Model) : Yes (asgn r) (seeds 24508) :=
  moveClause r 24508 (sparseMask 0x726072a072c378c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7409 r) rfl
  let h1 := pos h (eq919 r) rfl
  let h2 := pos h (eq918 r) rfl
  let h3 := pos h (eq916 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24509 (r : Model) : Yes (asgn r) (seeds 24509) :=
  moveClause r 24509 (sparseMask 0x3a203a4378e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7410 r) rfl
  let h1 := pos h (eq467 r) rfl
  let h2 := pos h (eq466 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24511 (r : Model) : Yes (asgn r) (seeds 24511) :=
  moveClause r 24511 (sparseMask 0x898089a089e3790) (by decide +kernel) fun h =>
  let h0 := pos h (eq7411 r) rfl
  let h1 := pos h (eq1104 r) rfl
  let h2 := pos h (eq1102 r) rfl
  let h3 := pos h (eq1101 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24512 (r : Model) : Yes (asgn r) (seeds 24512) :=
  moveClause r 24512 (sparseMask 0x9260928092c3792) (by decide +kernel) fun h =>
  let h0 := pos h (eq7412 r) rfl
  let h1 := pos h (eq1175 r) rfl
  let h2 := pos h (eq1173 r) rfl
  let h3 := pos h (eq1172 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24532 (r : Model) : Yes (asgn r) (seeds 24532) :=
  moveClause r 24532 (sparseMask 0x5740576057c057e3794) (by decide +kernel) fun h =>
  let h0 := pos h (eq7413 r) rfl
  let h1 := pos h (eq704 r) rfl
  let h2 := pos h (eq703 r) rfl
  let h3 := pos h (eq700 r) rfl
  let h4 := pos h (eq699 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24533 (r : Model) : Yes (asgn r) (seeds 24533) :=
  moveClause r 24533 (sparseMask 0x4720474047a047c3796) (by decide +kernel) fun h =>
  let h0 := pos h (eq7414 r) rfl
  let h1 := pos h (eq575 r) rfl
  let h2 := pos h (eq574 r) rfl
  let h3 := pos h (eq571 r) rfl
  let h4 := pos h (eq570 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24534 (r : Model) : Yes (asgn r) (seeds 24534) :=
  moveClause r 24534 (sparseMask 0x664066a066c3798) (by decide +kernel) fun h =>
  let h0 := pos h (eq7415 r) rfl
  let h1 := pos h (eq823 r) rfl
  let h2 := pos h (eq822 r) rfl
  let h3 := pos h (eq819 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24535 (r : Model) : Yes (asgn r) (seeds 24535) :=
  moveClause r 24535 (sparseMask 0x48e04940496379a) (by decide +kernel) fun h =>
  let h0 := pos h (eq7416 r) rfl
  let h1 := pos h (eq588 r) rfl
  let h2 := pos h (eq587 r) rfl
  let h3 := pos h (eq584 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24536 (r : Model) : Yes (asgn r) (seeds 24536) :=
  moveClause r 24536 (sparseMask 0x73c07420744379c) (by decide +kernel) fun h =>
  let h0 := pos h (eq7417 r) rfl
  let h1 := pos h (eq931 r) rfl
  let h2 := pos h (eq930 r) rfl
  let h3 := pos h (eq927 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24537 (r : Model) : Yes (asgn r) (seeds 24537) :=
  moveClause r 24537 (sparseMask 0x4ac04ae379e) (by decide +kernel) fun h =>
  let h0 := pos h (eq7418 r) rfl
  let h1 := pos h (eq600 r) rfl
  let h2 := pos h (eq599 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24538 (r : Model) : Yes (asgn r) (seeds 24538) :=
  moveClause r 24538 (sparseMask 0x9340936093c37a0) (by decide +kernel) fun h =>
  let h0 := pos h (eq7419 r) rfl
  let h1 := pos h (eq1183 r) rfl
  let h2 := pos h (eq1180 r) rfl
  let h3 := pos h (eq1179 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24540 (r : Model) : Yes (asgn r) (seeds 24540) :=
  moveClause r 24540 (sparseMask 0x9a009a209a837a2) (by decide +kernel) fun h =>
  let h0 := pos h (eq7420 r) rfl
  let h1 := pos h (eq1237 r) rfl
  let h2 := pos h (eq1234 r) rfl
  let h3 := pos h (eq1233 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24542 (r : Model) : Yes (asgn r) (seeds 24542) :=
  moveClause r 24542 (sparseMask 0x5740576057a057e37a4) (by decide +kernel) fun h =>
  let h0 := pos h (eq7421 r) rfl
  let h1 := pos h (eq704 r) rfl
  let h2 := pos h (eq702 r) rfl
  let h3 := pos h (eq700 r) rfl
  let h4 := pos h (eq699 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24543 (r : Model) : Yes (asgn r) (seeds 24543) :=
  moveClause r 24543 (sparseMask 0x47204740478047c37a6) (by decide +kernel) fun h =>
  let h0 := pos h (eq7422 r) rfl
  let h1 := pos h (eq575 r) rfl
  let h2 := pos h (eq573 r) rfl
  let h3 := pos h (eq571 r) rfl
  let h4 := pos h (eq570 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24545 (r : Model) : Yes (asgn r) (seeds 24545) :=
  moveClause r 24545 (sparseMask 0x6640668066c37a8) (by decide +kernel) fun h =>
  let h0 := pos h (eq7423 r) rfl
  let h1 := pos h (eq823 r) rfl
  let h2 := pos h (eq821 r) rfl
  let h3 := pos h (eq819 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24546 (r : Model) : Yes (asgn r) (seeds 24546) :=
  moveClause r 24546 (sparseMask 0x48e0492049637aa) (by decide +kernel) fun h =>
  let h0 := pos h (eq7424 r) rfl
  let h1 := pos h (eq588 r) rfl
  let h2 := pos h (eq586 r) rfl
  let h3 := pos h (eq584 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24547 (r : Model) : Yes (asgn r) (seeds 24547) :=
  moveClause r 24547 (sparseMask 0x73c0740074437ac) (by decide +kernel) fun h =>
  let h0 := pos h (eq7425 r) rfl
  let h1 := pos h (eq931 r) rfl
  let h2 := pos h (eq929 r) rfl
  let h3 := pos h (eq927 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24548 (r : Model) : Yes (asgn r) (seeds 24548) :=
  moveClause r 24548 (sparseMask 0x4aa04ae37ae) (by decide +kernel) fun h =>
  let h0 := pos h (eq7426 r) rfl
  let h1 := pos h (eq600 r) rfl
  let h2 := pos h (eq598 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24549 (r : Model) : Yes (asgn r) (seeds 24549) :=
  moveClause r 24549 (sparseMask 0x8b137af) (by decide +kernel) fun h =>
  let h0 := neg h (eq7427 r) rfl
  let h1 := neg h (eq1114 r) rfl
  h0.1 h1

theorem seed24550 (r : Model) : Yes (asgn r) (seeds 24550) :=
  moveClause r 24550 (sparseMask 0x8aa08ac08b237b0) (by decide +kernel) fun h =>
  let h0 := pos h (eq7427 r) rfl
  let h1 := pos h (eq1114 r) rfl
  let h2 := pos h (eq1111 r) rfl
  let h3 := pos h (eq1110 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24551 (r : Model) : Yes (asgn r) (seeds 24551) :=
  moveClause r 24551 (sparseMask 0x9a009a209a637b2) (by decide +kernel) fun h =>
  let h0 := pos h (eq7428 r) rfl
  let h1 := pos h (eq1236 r) rfl
  let h2 := pos h (eq1234 r) rfl
  let h3 := pos h (eq1233 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24553 (r : Model) : Yes (asgn r) (seeds 24553) :=
  moveClause r 24553 (sparseMask 0x5740576057a057c37b4) (by decide +kernel) fun h =>
  let h0 := pos h (eq7429 r) rfl
  let h1 := pos h (eq703 r) rfl
  let h2 := pos h (eq702 r) rfl
  let h3 := pos h (eq700 r) rfl
  let h4 := pos h (eq699 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24554 (r : Model) : Yes (asgn r) (seeds 24554) :=
  moveClause r 24554 (sparseMask 0x47204740478047a37b6) (by decide +kernel) fun h =>
  let h0 := pos h (eq7430 r) rfl
  let h1 := pos h (eq574 r) rfl
  let h2 := pos h (eq573 r) rfl
  let h3 := pos h (eq571 r) rfl
  let h4 := pos h (eq570 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed24555 (r : Model) : Yes (asgn r) (seeds 24555) :=
  moveClause r 24555 (sparseMask 0x6640668066a37b8) (by decide +kernel) fun h =>
  let h0 := pos h (eq7431 r) rfl
  let h1 := pos h (eq822 r) rfl
  let h2 := pos h (eq821 r) rfl
  let h3 := pos h (eq819 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24556 (r : Model) : Yes (asgn r) (seeds 24556) :=
  moveClause r 24556 (sparseMask 0x48e0492049437ba) (by decide +kernel) fun h =>
  let h0 := pos h (eq7432 r) rfl
  let h1 := pos h (eq587 r) rfl
  let h2 := pos h (eq586 r) rfl
  let h3 := pos h (eq584 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24558 (r : Model) : Yes (asgn r) (seeds 24558) :=
  moveClause r 24558 (sparseMask 0x73c0740074237bc) (by decide +kernel) fun h =>
  let h0 := pos h (eq7433 r) rfl
  let h1 := pos h (eq930 r) rfl
  let h2 := pos h (eq929 r) rfl
  let h3 := pos h (eq927 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24559 (r : Model) : Yes (asgn r) (seeds 24559) :=
  moveClause r 24559 (sparseMask 0x4aa04ac37be) (by decide +kernel) fun h =>
  let h0 := pos h (eq7434 r) rfl
  let h1 := pos h (eq599 r) rfl
  let h2 := pos h (eq598 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24561 (r : Model) : Yes (asgn r) (seeds 24561) :=
  moveClause r 24561 (sparseMask 0x8aa08ac08b037c0) (by decide +kernel) fun h =>
  let h0 := pos h (eq7435 r) rfl
  let h1 := pos h (eq1113 r) rfl
  let h2 := pos h (eq1111 r) rfl
  let h3 := pos h (eq1110 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24562 (r : Model) : Yes (asgn r) (seeds 24562) :=
  moveClause r 24562 (sparseMask 0x9340936093a37c2) (by decide +kernel) fun h =>
  let h0 := pos h (eq7436 r) rfl
  let h1 := pos h (eq1182 r) rfl
  let h2 := pos h (eq1180 r) rfl
  let h3 := pos h (eq1179 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24584 (r : Model) : Yes (asgn r) (seeds 24584) :=
  moveClause r 24584 (sparseMask 0x67c0682068437c4) (by decide +kernel) fun h =>
  let h0 := pos h (eq7437 r) rfl
  let h1 := pos h (eq835 r) rfl
  let h2 := pos h (eq834 r) rfl
  let h3 := pos h (eq831 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24585 (r : Model) : Yes (asgn r) (seeds 24585) :=
  moveClause r 24585 (sparseMask 0x5900596059837c6) (by decide +kernel) fun h =>
  let h0 := pos h (eq7438 r) rfl
  let h1 := pos h (eq717 r) rfl
  let h2 := pos h (eq716 r) rfl
  let h3 := pos h (eq713 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24587 (r : Model) : Yes (asgn r) (seeds 24587) :=
  moveClause r 24587 (sparseMask 0x7520758075a37c8) (by decide +kernel) fun h =>
  let h0 := pos h (eq7439 r) rfl
  let h1 := pos h (eq942 r) rfl
  let h2 := pos h (eq941 r) rfl
  let h3 := pos h (eq938 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24588 (r : Model) : Yes (asgn r) (seeds 24588) :=
  moveClause r 24588 (sparseMask 0x5ae05b037ca) (by decide +kernel) fun h =>
  let h0 := pos h (eq7440 r) rfl
  let h1 := pos h (eq729 r) rfl
  let h2 := pos h (eq728 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24590 (r : Model) : Yes (asgn r) (seeds 24590) :=
  moveClause r 24590 (sparseMask 0x9420944094a37cc) (by decide +kernel) fun h =>
  let h0 := pos h (eq7441 r) rfl
  let h1 := pos h (eq1190 r) rfl
  let h2 := pos h (eq1187 r) rfl
  let h3 := pos h (eq1186 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24592 (r : Model) : Yes (asgn r) (seeds 24592) :=
  moveClause r 24592 (sparseMask 0x9ac09ae09b437ce) (by decide +kernel) fun h =>
  let h0 := pos h (eq7442 r) rfl
  let h1 := pos h (eq1243 r) rfl
  let h2 := pos h (eq1240 r) rfl
  let h3 := pos h (eq1239 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24596 (r : Model) : Yes (asgn r) (seeds 24596) :=
  moveClause r 24596 (sparseMask 0x67c0680068437d0) (by decide +kernel) fun h =>
  let h0 := pos h (eq7443 r) rfl
  let h1 := pos h (eq835 r) rfl
  let h2 := pos h (eq833 r) rfl
  let h3 := pos h (eq831 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24597 (r : Model) : Yes (asgn r) (seeds 24597) :=
  moveClause r 24597 (sparseMask 0x5900594059837d2) (by decide +kernel) fun h =>
  let h0 := pos h (eq7444 r) rfl
  let h1 := pos h (eq717 r) rfl
  let h2 := pos h (eq715 r) rfl
  let h3 := pos h (eq713 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24598 (r : Model) : Yes (asgn r) (seeds 24598) :=
  moveClause r 24598 (sparseMask 0x7520756075a37d4) (by decide +kernel) fun h =>
  let h0 := pos h (eq7445 r) rfl
  let h1 := pos h (eq942 r) rfl
  let h2 := pos h (eq940 r) rfl
  let h3 := pos h (eq938 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24599 (r : Model) : Yes (asgn r) (seeds 24599) :=
  moveClause r 24599 (sparseMask 0x5ac05b037d6) (by decide +kernel) fun h =>
  let h0 := pos h (eq7446 r) rfl
  let h1 := pos h (eq729 r) rfl
  let h2 := pos h (eq727 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24601 (r : Model) : Yes (asgn r) (seeds 24601) :=
  moveClause r 24601 (sparseMask 0x8bc08be08c437d8) (by decide +kernel) fun h =>
  let h0 := pos h (eq7447 r) rfl
  let h1 := pos h (eq1123 r) rfl
  let h2 := pos h (eq1120 r) rfl
  let h3 := pos h (eq1119 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24603 (r : Model) : Yes (asgn r) (seeds 24603) :=
  moveClause r 24603 (sparseMask 0x9ac09ae09b237da) (by decide +kernel) fun h =>
  let h0 := pos h (eq7448 r) rfl
  let h1 := pos h (eq1242 r) rfl
  let h2 := pos h (eq1240 r) rfl
  let h3 := pos h (eq1239 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24606 (r : Model) : Yes (asgn r) (seeds 24606) :=
  moveClause r 24606 (sparseMask 0x67c0680068237dc) (by decide +kernel) fun h =>
  let h0 := pos h (eq7449 r) rfl
  let h1 := pos h (eq834 r) rfl
  let h2 := pos h (eq833 r) rfl
  let h3 := pos h (eq831 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24607 (r : Model) : Yes (asgn r) (seeds 24607) :=
  moveClause r 24607 (sparseMask 0x5900594059637de) (by decide +kernel) fun h =>
  let h0 := pos h (eq7450 r) rfl
  let h1 := pos h (eq716 r) rfl
  let h2 := pos h (eq715 r) rfl
  let h3 := pos h (eq713 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24608 (r : Model) : Yes (asgn r) (seeds 24608) :=
  moveClause r 24608 (sparseMask 0x7520756075837e0) (by decide +kernel) fun h =>
  let h0 := pos h (eq7451 r) rfl
  let h1 := pos h (eq941 r) rfl
  let h2 := pos h (eq940 r) rfl
  let h3 := pos h (eq938 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24609 (r : Model) : Yes (asgn r) (seeds 24609) :=
  moveClause r 24609 (sparseMask 0x5ac05ae37e2) (by decide +kernel) fun h =>
  let h0 := pos h (eq7452 r) rfl
  let h1 := pos h (eq728 r) rfl
  let h2 := pos h (eq727 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24611 (r : Model) : Yes (asgn r) (seeds 24611) :=
  moveClause r 24611 (sparseMask 0x8bc08be08c237e4) (by decide +kernel) fun h =>
  let h0 := pos h (eq7453 r) rfl
  let h1 := pos h (eq1122 r) rfl
  let h2 := pos h (eq1120 r) rfl
  let h3 := pos h (eq1119 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24613 (r : Model) : Yes (asgn r) (seeds 24613) :=
  moveClause r 24613 (sparseMask 0x9420944094837e6) (by decide +kernel) fun h =>
  let h0 := pos h (eq7454 r) rfl
  let h1 := pos h (eq1189 r) rfl
  let h2 := pos h (eq1187 r) rfl
  let h3 := pos h (eq1186 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed24634 (r : Model) : Yes (asgn r) (seeds 24634) :=
  moveClause r 24634 (sparseMask 0x76c076e37e8) (by decide +kernel) fun h =>
  let h0 := pos h (eq7455 r) rfl
  let h1 := pos h (eq952 r) rfl
  let h2 := pos h (eq951 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24635 (r : Model) : Yes (asgn r) (seeds 24635) :=
  moveClause r 24635 (sparseMask 0x698069a37ea) (by decide +kernel) fun h =>
  let h0 := pos h (eq7456 r) rfl
  let h1 := pos h (eq846 r) rfl
  let h2 := pos h (eq845 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24637 (r : Model) : Yes (asgn r) (seeds 24637) :=
  moveClause r 24637 (sparseMask 0x950095637ec) (by decide +kernel) fun h =>
  let h0 := pos h (eq7457 r) rfl
  let h1 := pos h (eq1196 r) rfl
  let h2 := pos h (eq1193 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24639 (r : Model) : Yes (asgn r) (seeds 24639) :=
  moveClause r 24639 (sparseMask 0x9b809be37ee) (by decide +kernel) fun h =>
  let h0 := pos h (eq7458 r) rfl
  let h1 := pos h (eq1248 r) rfl
  let h2 := pos h (eq1245 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24643 (r : Model) : Yes (asgn r) (seeds 24643) :=
  moveClause r 24643 (sparseMask 0x76a076e37f0) (by decide +kernel) fun h =>
  let h0 := pos h (eq7459 r) rfl
  let h1 := pos h (eq952 r) rfl
  let h2 := pos h (eq950 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24644 (r : Model) : Yes (asgn r) (seeds 24644) :=
  moveClause r 24644 (sparseMask 0x696069a37f2) (by decide +kernel) fun h =>
  let h0 := pos h (eq7460 r) rfl
  let h1 := pos h (eq846 r) rfl
  let h2 := pos h (eq844 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24646 (r : Model) : Yes (asgn r) (seeds 24646) :=
  moveClause r 24646 (sparseMask 0x8ce08d437f4) (by decide +kernel) fun h =>
  let h0 := pos h (eq7461 r) rfl
  let h1 := pos h (eq1131 r) rfl
  let h2 := pos h (eq1128 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24648 (r : Model) : Yes (asgn r) (seeds 24648) :=
  moveClause r 24648 (sparseMask 0x9b809bc37f6) (by decide +kernel) fun h =>
  let h0 := pos h (eq7462 r) rfl
  let h1 := pos h (eq1247 r) rfl
  let h2 := pos h (eq1245 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24650 (r : Model) : Yes (asgn r) (seeds 24650) :=
  moveClause r 24650 (sparseMask 0x76a076c37f8) (by decide +kernel) fun h =>
  let h0 := pos h (eq7463 r) rfl
  let h1 := pos h (eq951 r) rfl
  let h2 := pos h (eq950 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24651 (r : Model) : Yes (asgn r) (seeds 24651) :=
  moveClause r 24651 (sparseMask 0x696069837fa) (by decide +kernel) fun h =>
  let h0 := pos h (eq7464 r) rfl
  let h1 := pos h (eq845 r) rfl
  let h2 := pos h (eq844 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24653 (r : Model) : Yes (asgn r) (seeds 24653) :=
  moveClause r 24653 (sparseMask 0x8ce08d237fc) (by decide +kernel) fun h =>
  let h0 := pos h (eq7465 r) rfl
  let h1 := pos h (eq1130 r) rfl
  let h2 := pos h (eq1128 r) rfl
  h0 ⟨h1,h2⟩

theorem seed24655 (r : Model) : Yes (asgn r) (seeds 24655) :=
  moveClause r 24655 (sparseMask 0x950095437fe) (by decide +kernel) fun h =>
  let h0 := pos h (eq7466 r) rfl
  let h1 := pos h (eq1195 r) rfl
  let h2 := pos h (eq1193 r) rfl
  h0 ⟨h1,h2⟩

end ElevenFiveSAT
