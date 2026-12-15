import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed22680 (r : Model) : Yes (asgn r) (seeds 22680) :=
  moveClause r 22680 (sparseMask 0x8bb32ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq6827 r) rfl
  let h1 := neg h (eq1119 r) rfl
  h0.2.2.2 h1

theorem seed22681 (r : Model) : Yes (asgn r) (seeds 22681) :=
  moveClause r 22681 (sparseMask 0x8bc08be08c008c23300) (by decide +kernel) fun h =>
  let h0 := pos h (eq6827 r) rfl
  let h1 := pos h (eq1122 r) rfl
  let h2 := pos h (eq1121 r) rfl
  let h3 := pos h (eq1120 r) rfl
  let h4 := pos h (eq1119 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22683 (r : Model) : Yes (asgn r) (seeds 22683) :=
  moveClause r 22683 (sparseMask 0x9473301) (by decide +kernel) fun h =>
  let h0 := neg h (eq6828 r) rfl
  let h1 := neg h (eq1189 r) rfl
  h0.1 h1

theorem seed22684 (r : Model) : Yes (asgn r) (seeds 22684) :=
  moveClause r 22684 (sparseMask 0x9433301) (by decide +kernel) fun h =>
  let h0 := neg h (eq6828 r) rfl
  let h1 := neg h (eq1187 r) rfl
  h0.2.2.1 h1

theorem seed22685 (r : Model) : Yes (asgn r) (seeds 22685) :=
  moveClause r 22685 (sparseMask 0x9420944094609483302) (by decide +kernel) fun h =>
  let h0 := pos h (eq6828 r) rfl
  let h1 := pos h (eq1189 r) rfl
  let h2 := pos h (eq1188 r) rfl
  let h3 := pos h (eq1187 r) rfl
  let h4 := pos h (eq1186 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22687 (r : Model) : Yes (asgn r) (seeds 22687) :=
  moveClause r 22687 (sparseMask 0x3020308030e03143304) (by decide +kernel) fun h =>
  let h0 := pos h (eq6829 r) rfl
  let h1 := pos h (eq395 r) rfl
  let h2 := pos h (eq392 r) rfl
  let h3 := pos h (eq389 r) rfl
  let h4 := pos h (eq386 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22688 (r : Model) : Yes (asgn r) (seeds 22688) :=
  moveClause r 22688 (sparseMask 0x96009a009e00a23306) (by decide +kernel) fun h =>
  let h0 := pos h (eq6830 r) rfl
  let h1 := pos h (eq82 r) rfl
  let h2 := pos h (eq80 r) rfl
  let h3 := pos h (eq78 r) rfl
  let h4 := pos h (eq76 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22689 (r : Model) : Yes (asgn r) (seeds 22689) :=
  moveClause r 22689 (sparseMask 0x2fc0308030e03143308) (by decide +kernel) fun h =>
  let h0 := pos h (eq6831 r) rfl
  let h1 := pos h (eq395 r) rfl
  let h2 := pos h (eq392 r) rfl
  let h3 := pos h (eq389 r) rfl
  let h4 := pos h (eq383 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22690 (r : Model) : Yes (asgn r) (seeds 22690) :=
  moveClause r 22690 (sparseMask 0x92009a009e00a2330a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6832 r) rfl
  let h1 := pos h (eq82 r) rfl
  let h2 := pos h (eq80 r) rfl
  let h3 := pos h (eq78 r) rfl
  let h4 := pos h (eq74 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22691 (r : Model) : Yes (asgn r) (seeds 22691) :=
  moveClause r 22691 (sparseMask 0x2fc0302030e0314330c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6833 r) rfl
  let h1 := pos h (eq395 r) rfl
  let h2 := pos h (eq392 r) rfl
  let h3 := pos h (eq386 r) rfl
  let h4 := pos h (eq383 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22692 (r : Model) : Yes (asgn r) (seeds 22692) :=
  moveClause r 22692 (sparseMask 0x920096009e00a2330e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6834 r) rfl
  let h1 := pos h (eq82 r) rfl
  let h2 := pos h (eq80 r) rfl
  let h3 := pos h (eq76 r) rfl
  let h4 := pos h (eq74 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22693 (r : Model) : Yes (asgn r) (seeds 22693) :=
  moveClause r 22693 (sparseMask 0x2fc0302030803143310) (by decide +kernel) fun h =>
  let h0 := pos h (eq6835 r) rfl
  let h1 := pos h (eq395 r) rfl
  let h2 := pos h (eq389 r) rfl
  let h3 := pos h (eq386 r) rfl
  let h4 := pos h (eq383 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22694 (r : Model) : Yes (asgn r) (seeds 22694) :=
  moveClause r 22694 (sparseMask 0x920096009a00a23312) (by decide +kernel) fun h =>
  let h0 := pos h (eq6836 r) rfl
  let h1 := pos h (eq82 r) rfl
  let h2 := pos h (eq78 r) rfl
  let h3 := pos h (eq76 r) rfl
  let h4 := pos h (eq74 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22695 (r : Model) : Yes (asgn r) (seeds 22695) :=
  moveClause r 22695 (sparseMask 0x2fc03020308030e3314) (by decide +kernel) fun h =>
  let h0 := pos h (eq6837 r) rfl
  let h1 := pos h (eq392 r) rfl
  let h2 := pos h (eq389 r) rfl
  let h3 := pos h (eq386 r) rfl
  let h4 := pos h (eq383 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22696 (r : Model) : Yes (asgn r) (seeds 22696) :=
  moveClause r 22696 (sparseMask 0x920096009a009e3316) (by decide +kernel) fun h =>
  let h0 := pos h (eq6838 r) rfl
  let h1 := pos h (eq80 r) rfl
  let h2 := pos h (eq78 r) rfl
  let h3 := pos h (eq76 r) rfl
  let h4 := pos h (eq74 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22697 (r : Model) : Yes (asgn r) (seeds 22697) :=
  moveClause r 22697 (sparseMask 0x4100416041c04223318) (by decide +kernel) fun h =>
  let h0 := pos h (eq6839 r) rfl
  let h1 := pos h (eq530 r) rfl
  let h2 := pos h (eq527 r) rfl
  let h3 := pos h (eq524 r) rfl
  let h4 := pos h (eq521 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22698 (r : Model) : Yes (asgn r) (seeds 22698) :=
  moveClause r 22698 (sparseMask 0xd000d400d800dc331a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6840 r) rfl
  let h1 := pos h (eq111 r) rfl
  let h2 := pos h (eq109 r) rfl
  let h3 := pos h (eq107 r) rfl
  let h4 := pos h (eq105 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22699 (r : Model) : Yes (asgn r) (seeds 22699) :=
  moveClause r 22699 (sparseMask 0x40a0416041c0422331c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6841 r) rfl
  let h1 := pos h (eq530 r) rfl
  let h2 := pos h (eq527 r) rfl
  let h3 := pos h (eq524 r) rfl
  let h4 := pos h (eq518 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22700 (r : Model) : Yes (asgn r) (seeds 22700) :=
  moveClause r 22700 (sparseMask 0xcc00d400d800dc331e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6842 r) rfl
  let h1 := pos h (eq111 r) rfl
  let h2 := pos h (eq109 r) rfl
  let h3 := pos h (eq107 r) rfl
  let h4 := pos h (eq103 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22701 (r : Model) : Yes (asgn r) (seeds 22701) :=
  moveClause r 22701 (sparseMask 0x40a0410041c04223320) (by decide +kernel) fun h =>
  let h0 := pos h (eq6843 r) rfl
  let h1 := pos h (eq530 r) rfl
  let h2 := pos h (eq527 r) rfl
  let h3 := pos h (eq521 r) rfl
  let h4 := pos h (eq518 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22702 (r : Model) : Yes (asgn r) (seeds 22702) :=
  moveClause r 22702 (sparseMask 0xcc00d000d800dc3322) (by decide +kernel) fun h =>
  let h0 := pos h (eq6844 r) rfl
  let h1 := pos h (eq111 r) rfl
  let h2 := pos h (eq109 r) rfl
  let h3 := pos h (eq105 r) rfl
  let h4 := pos h (eq103 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22703 (r : Model) : Yes (asgn r) (seeds 22703) :=
  moveClause r 22703 (sparseMask 0x40a0410041604223324) (by decide +kernel) fun h =>
  let h0 := pos h (eq6845 r) rfl
  let h1 := pos h (eq530 r) rfl
  let h2 := pos h (eq524 r) rfl
  let h3 := pos h (eq521 r) rfl
  let h4 := pos h (eq518 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22704 (r : Model) : Yes (asgn r) (seeds 22704) :=
  moveClause r 22704 (sparseMask 0xcc00d000d400dc3326) (by decide +kernel) fun h =>
  let h0 := pos h (eq6846 r) rfl
  let h1 := pos h (eq111 r) rfl
  let h2 := pos h (eq107 r) rfl
  let h3 := pos h (eq105 r) rfl
  let h4 := pos h (eq103 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22705 (r : Model) : Yes (asgn r) (seeds 22705) :=
  moveClause r 22705 (sparseMask 0x40a04100416041c3328) (by decide +kernel) fun h =>
  let h0 := pos h (eq6847 r) rfl
  let h1 := pos h (eq527 r) rfl
  let h2 := pos h (eq524 r) rfl
  let h3 := pos h (eq521 r) rfl
  let h4 := pos h (eq518 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22706 (r : Model) : Yes (asgn r) (seeds 22706) :=
  moveClause r 22706 (sparseMask 0xcf3329) (by decide +kernel) fun h =>
  let h0 := neg h (eq6848 r) rfl
  let h1 := neg h (eq105 r) rfl
  h0.2.2.1 h1

theorem seed22707 (r : Model) : Yes (asgn r) (seeds 22707) :=
  moveClause r 22707 (sparseMask 0xcc00d000d400d8332a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6848 r) rfl
  let h1 := pos h (eq109 r) rfl
  let h2 := pos h (eq107 r) rfl
  let h3 := pos h (eq105 r) rfl
  let h4 := pos h (eq103 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22710 (r : Model) : Yes (asgn r) (seeds 22710) :=
  moveClause r 22710 (sparseMask 0x518051e0524052a332c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6849 r) rfl
  let h1 := pos h (eq662 r) rfl
  let h2 := pos h (eq659 r) rfl
  let h3 := pos h (eq656 r) rfl
  let h4 := pos h (eq653 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22711 (r : Model) : Yes (asgn r) (seeds 22711) :=
  moveClause r 22711 (sparseMask 0x10a010e01120116332e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6850 r) rfl
  let h1 := pos h (eq140 r) rfl
  let h2 := pos h (eq138 r) rfl
  let h3 := pos h (eq136 r) rfl
  let h4 := pos h (eq134 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22713 (r : Model) : Yes (asgn r) (seeds 22713) :=
  moveClause r 22713 (sparseMask 0x529332f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6851 r) rfl
  let h1 := neg h (eq662 r) rfl
  h0.1 h1

theorem seed22714 (r : Model) : Yes (asgn r) (seeds 22714) :=
  moveClause r 22714 (sparseMask 0x523332f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6851 r) rfl
  let h1 := neg h (eq659 r) rfl
  h0.2.1 h1

theorem seed22715 (r : Model) : Yes (asgn r) (seeds 22715) :=
  moveClause r 22715 (sparseMask 0x51d332f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6851 r) rfl
  let h1 := neg h (eq656 r) rfl
  h0.2.2.1 h1

theorem seed22716 (r : Model) : Yes (asgn r) (seeds 22716) :=
  moveClause r 22716 (sparseMask 0x512051e0524052a3330) (by decide +kernel) fun h =>
  let h0 := pos h (eq6851 r) rfl
  let h1 := pos h (eq662 r) rfl
  let h2 := pos h (eq659 r) rfl
  let h3 := pos h (eq656 r) rfl
  let h4 := pos h (eq650 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22717 (r : Model) : Yes (asgn r) (seeds 22717) :=
  moveClause r 22717 (sparseMask 0x106010e011201163332) (by decide +kernel) fun h =>
  let h0 := pos h (eq6852 r) rfl
  let h1 := pos h (eq140 r) rfl
  let h2 := pos h (eq138 r) rfl
  let h3 := pos h (eq136 r) rfl
  let h4 := pos h (eq132 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22719 (r : Model) : Yes (asgn r) (seeds 22719) :=
  moveClause r 22719 (sparseMask 0x51205180524052a3334) (by decide +kernel) fun h =>
  let h0 := pos h (eq6853 r) rfl
  let h1 := pos h (eq662 r) rfl
  let h2 := pos h (eq659 r) rfl
  let h3 := pos h (eq653 r) rfl
  let h4 := pos h (eq650 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22720 (r : Model) : Yes (asgn r) (seeds 22720) :=
  moveClause r 22720 (sparseMask 0x106010a011201163336) (by decide +kernel) fun h =>
  let h0 := pos h (eq6854 r) rfl
  let h1 := pos h (eq140 r) rfl
  let h2 := pos h (eq138 r) rfl
  let h3 := pos h (eq134 r) rfl
  let h4 := pos h (eq132 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22721 (r : Model) : Yes (asgn r) (seeds 22721) :=
  moveClause r 22721 (sparseMask 0x5120518051e052a3338) (by decide +kernel) fun h =>
  let h0 := pos h (eq6855 r) rfl
  let h1 := pos h (eq662 r) rfl
  let h2 := pos h (eq656 r) rfl
  let h3 := pos h (eq653 r) rfl
  let h4 := pos h (eq650 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22722 (r : Model) : Yes (asgn r) (seeds 22722) :=
  moveClause r 22722 (sparseMask 0x106010a010e0116333a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6856 r) rfl
  let h1 := pos h (eq140 r) rfl
  let h2 := pos h (eq136 r) rfl
  let h3 := pos h (eq134 r) rfl
  let h4 := pos h (eq132 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22723 (r : Model) : Yes (asgn r) (seeds 22723) :=
  moveClause r 22723 (sparseMask 0x5120518051e0524333c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6857 r) rfl
  let h1 := pos h (eq659 r) rfl
  let h2 := pos h (eq656 r) rfl
  let h3 := pos h (eq653 r) rfl
  let h4 := pos h (eq650 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22724 (r : Model) : Yes (asgn r) (seeds 22724) :=
  moveClause r 22724 (sparseMask 0x106010a010e0112333e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6858 r) rfl
  let h1 := pos h (eq138 r) rfl
  let h2 := pos h (eq136 r) rfl
  let h3 := pos h (eq134 r) rfl
  let h4 := pos h (eq132 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22727 (r : Model) : Yes (asgn r) (seeds 22727) :=
  moveClause r 22727 (sparseMask 0x701333f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6859 r) rfl
  let h1 := neg h (eq898 r) rfl
  h0.1 h1

theorem seed22728 (r : Model) : Yes (asgn r) (seeds 22728) :=
  moveClause r 22728 (sparseMask 0x6fb333f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6859 r) rfl
  let h1 := neg h (eq895 r) rfl
  h0.2.1 h1

theorem seed22729 (r : Model) : Yes (asgn r) (seeds 22729) :=
  moveClause r 22729 (sparseMask 0x6f606fc07023340) (by decide +kernel) fun h =>
  let h0 := pos h (eq6859 r) rfl
  let h1 := pos h (eq898 r) rfl
  let h2 := pos h (eq895 r) rfl
  let h3 := pos h (eq892 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22730 (r : Model) : Yes (asgn r) (seeds 22730) :=
  moveClause r 22730 (sparseMask 0x828082a082c3342) (by decide +kernel) fun h =>
  let h0 := pos h (eq6860 r) rfl
  let h1 := pos h (eq1047 r) rfl
  let h2 := pos h (eq1046 r) rfl
  let h3 := pos h (eq1045 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22732 (r : Model) : Yes (asgn r) (seeds 22732) :=
  moveClause r 22732 (sparseMask 0x6f006fc07023344) (by decide +kernel) fun h =>
  let h0 := pos h (eq6861 r) rfl
  let h1 := pos h (eq898 r) rfl
  let h2 := pos h (eq895 r) rfl
  let h3 := pos h (eq889 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22733 (r : Model) : Yes (asgn r) (seeds 22733) :=
  moveClause r 22733 (sparseMask 0x8d008d208d43346) (by decide +kernel) fun h =>
  let h0 := pos h (eq6862 r) rfl
  let h1 := pos h (eq1131 r) rfl
  let h2 := pos h (eq1130 r) rfl
  let h3 := pos h (eq1129 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22735 (r : Model) : Yes (asgn r) (seeds 22735) :=
  moveClause r 22735 (sparseMask 0x6f006f607023348) (by decide +kernel) fun h =>
  let h0 := pos h (eq6863 r) rfl
  let h1 := pos h (eq898 r) rfl
  let h2 := pos h (eq892 r) rfl
  let h3 := pos h (eq889 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22736 (r : Model) : Yes (asgn r) (seeds 22736) :=
  moveClause r 22736 (sparseMask 0x95209540956334a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6864 r) rfl
  let h1 := pos h (eq1196 r) rfl
  let h2 := pos h (eq1195 r) rfl
  let h3 := pos h (eq1194 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22737 (r : Model) : Yes (asgn r) (seeds 22737) :=
  moveClause r 22737 (sparseMask 0x6f006f606fc334c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6865 r) rfl
  let h1 := pos h (eq895 r) rfl
  let h2 := pos h (eq892 r) rfl
  let h3 := pos h (eq889 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22738 (r : Model) : Yes (asgn r) (seeds 22738) :=
  moveClause r 22738 (sparseMask 0x9ba09bc09be334e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6866 r) rfl
  let h1 := pos h (eq1248 r) rfl
  let h2 := pos h (eq1247 r) rfl
  let h3 := pos h (eq1246 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22743 (r : Model) : Yes (asgn r) (seeds 22743) :=
  moveClause r 22743 (sparseMask 0x7be07c407ca3350) (by decide +kernel) fun h =>
  let h0 := pos h (eq6867 r) rfl
  let h1 := pos h (eq998 r) rfl
  let h2 := pos h (eq995 r) rfl
  let h3 := pos h (eq992 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22744 (r : Model) : Yes (asgn r) (seeds 22744) :=
  moveClause r 22744 (sparseMask 0x76a076c076e3352) (by decide +kernel) fun h =>
  let h0 := pos h (eq6868 r) rfl
  let h1 := pos h (eq952 r) rfl
  let h2 := pos h (eq951 r) rfl
  let h3 := pos h (eq950 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22745 (r : Model) : Yes (asgn r) (seeds 22745) :=
  moveClause r 22745 (sparseMask 0x6960698069a3354) (by decide +kernel) fun h =>
  let h0 := pos h (eq6869 r) rfl
  let h1 := pos h (eq846 r) rfl
  let h2 := pos h (eq845 r) rfl
  let h3 := pos h (eq844 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22747 (r : Model) : Yes (asgn r) (seeds 22747) :=
  moveClause r 22747 (sparseMask 0x7b807c407ca3356) (by decide +kernel) fun h =>
  let h0 := pos h (eq6870 r) rfl
  let h1 := pos h (eq998 r) rfl
  let h2 := pos h (eq995 r) rfl
  let h3 := pos h (eq989 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22748 (r : Model) : Yes (asgn r) (seeds 22748) :=
  moveClause r 22748 (sparseMask 0x8ce08d208d43358) (by decide +kernel) fun h =>
  let h0 := pos h (eq6871 r) rfl
  let h1 := pos h (eq1131 r) rfl
  let h2 := pos h (eq1130 r) rfl
  let h3 := pos h (eq1128 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22750 (r : Model) : Yes (asgn r) (seeds 22750) :=
  moveClause r 22750 (sparseMask 0x7b807be07ca335a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6872 r) rfl
  let h1 := pos h (eq998 r) rfl
  let h2 := pos h (eq992 r) rfl
  let h3 := pos h (eq989 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22751 (r : Model) : Yes (asgn r) (seeds 22751) :=
  moveClause r 22751 (sparseMask 0x95009540956335c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6873 r) rfl
  let h1 := pos h (eq1196 r) rfl
  let h2 := pos h (eq1195 r) rfl
  let h3 := pos h (eq1193 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22752 (r : Model) : Yes (asgn r) (seeds 22752) :=
  moveClause r 22752 (sparseMask 0x7b807be07c4335e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6874 r) rfl
  let h1 := pos h (eq995 r) rfl
  let h2 := pos h (eq992 r) rfl
  let h3 := pos h (eq989 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22753 (r : Model) : Yes (asgn r) (seeds 22753) :=
  moveClause r 22753 (sparseMask 0x9b809bc09be3360) (by decide +kernel) fun h =>
  let h0 := pos h (eq6875 r) rfl
  let h1 := pos h (eq1248 r) rfl
  let h2 := pos h (eq1247 r) rfl
  let h3 := pos h (eq1245 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22757 (r : Model) : Yes (asgn r) (seeds 22757) :=
  moveClause r 22757 (sparseMask 0x8700876087c3362) (by decide +kernel) fun h =>
  let h0 := pos h (eq6876 r) rfl
  let h1 := pos h (eq1087 r) rfl
  let h2 := pos h (eq1084 r) rfl
  let h3 := pos h (eq1081 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22758 (r : Model) : Yes (asgn r) (seeds 22758) :=
  moveClause r 22758 (sparseMask 0x768076c076e3364) (by decide +kernel) fun h =>
  let h0 := pos h (eq6877 r) rfl
  let h1 := pos h (eq952 r) rfl
  let h2 := pos h (eq951 r) rfl
  let h3 := pos h (eq949 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22759 (r : Model) : Yes (asgn r) (seeds 22759) :=
  moveClause r 22759 (sparseMask 0x6940698069a3366) (by decide +kernel) fun h =>
  let h0 := pos h (eq6878 r) rfl
  let h1 := pos h (eq846 r) rfl
  let h2 := pos h (eq845 r) rfl
  let h3 := pos h (eq843 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22761 (r : Model) : Yes (asgn r) (seeds 22761) :=
  moveClause r 22761 (sparseMask 0x86c0876087c3368) (by decide +kernel) fun h =>
  let h0 := pos h (eq6879 r) rfl
  let h1 := pos h (eq1087 r) rfl
  let h2 := pos h (eq1084 r) rfl
  let h3 := pos h (eq1079 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22762 (r : Model) : Yes (asgn r) (seeds 22762) :=
  moveClause r 22762 (sparseMask 0x826082a082c336a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6880 r) rfl
  let h1 := pos h (eq1047 r) rfl
  let h2 := pos h (eq1046 r) rfl
  let h3 := pos h (eq1044 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22763 (r : Model) : Yes (asgn r) (seeds 22763) :=
  moveClause r 22763 (sparseMask 0x6ab336b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6881 r) rfl
  let h1 := neg h (eq855 r) rfl
  h0.2 h1

theorem seed22764 (r : Model) : Yes (asgn r) (seeds 22764) :=
  moveClause r 22764 (sparseMask 0x6ac06ae336c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6881 r) rfl
  let h1 := pos h (eq856 r) rfl
  let h2 := pos h (eq855 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22766 (r : Model) : Yes (asgn r) (seeds 22766) :=
  moveClause r 22766 (sparseMask 0x86c0870087c336e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6882 r) rfl
  let h1 := pos h (eq1087 r) rfl
  let h2 := pos h (eq1081 r) rfl
  let h3 := pos h (eq1079 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22767 (r : Model) : Yes (asgn r) (seeds 22767) :=
  moveClause r 22767 (sparseMask 0x94f336f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6883 r) rfl
  let h1 := neg h (eq1193 r) rfl
  h0.2.2 h1

theorem seed22768 (r : Model) : Yes (asgn r) (seeds 22768) :=
  moveClause r 22768 (sparseMask 0x950095209563370) (by decide +kernel) fun h =>
  let h0 := pos h (eq6883 r) rfl
  let h1 := pos h (eq1196 r) rfl
  let h2 := pos h (eq1194 r) rfl
  let h3 := pos h (eq1193 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22769 (r : Model) : Yes (asgn r) (seeds 22769) :=
  moveClause r 22769 (sparseMask 0x86c087008763372) (by decide +kernel) fun h =>
  let h0 := pos h (eq6884 r) rfl
  let h1 := pos h (eq1084 r) rfl
  let h2 := pos h (eq1081 r) rfl
  let h3 := pos h (eq1079 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22770 (r : Model) : Yes (asgn r) (seeds 22770) :=
  moveClause r 22770 (sparseMask 0x9b809ba09be3374) (by decide +kernel) fun h =>
  let h0 := pos h (eq6885 r) rfl
  let h1 := pos h (eq1248 r) rfl
  let h2 := pos h (eq1246 r) rfl
  let h3 := pos h (eq1245 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22771 (r : Model) : Yes (asgn r) (seeds 22771) :=
  moveClause r 22771 (sparseMask 0x908090c09123376) (by decide +kernel) fun h =>
  let h0 := pos h (eq6886 r) rfl
  let h1 := pos h (eq1162 r) rfl
  let h2 := pos h (eq1159 r) rfl
  let h3 := pos h (eq1157 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22772 (r : Model) : Yes (asgn r) (seeds 22772) :=
  moveClause r 22772 (sparseMask 0x768076a076e3378) (by decide +kernel) fun h =>
  let h0 := pos h (eq6887 r) rfl
  let h1 := pos h (eq952 r) rfl
  let h2 := pos h (eq950 r) rfl
  let h3 := pos h (eq949 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22773 (r : Model) : Yes (asgn r) (seeds 22773) :=
  moveClause r 22773 (sparseMask 0x6940696069a337a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6888 r) rfl
  let h1 := pos h (eq846 r) rfl
  let h2 := pos h (eq844 r) rfl
  let h3 := pos h (eq843 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22775 (r : Model) : Yes (asgn r) (seeds 22775) :=
  moveClause r 22775 (sparseMask 0x904090c0912337c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6889 r) rfl
  let h1 := pos h (eq1162 r) rfl
  let h2 := pos h (eq1159 r) rfl
  let h3 := pos h (eq1155 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22776 (r : Model) : Yes (asgn r) (seeds 22776) :=
  moveClause r 22776 (sparseMask 0x8260828082c337e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6890 r) rfl
  let h1 := pos h (eq1047 r) rfl
  let h2 := pos h (eq1045 r) rfl
  let h3 := pos h (eq1044 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22777 (r : Model) : Yes (asgn r) (seeds 22777) :=
  moveClause r 22777 (sparseMask 0x6aa06ae3380) (by decide +kernel) fun h =>
  let h0 := pos h (eq6891 r) rfl
  let h1 := pos h (eq856 r) rfl
  let h2 := pos h (eq854 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22779 (r : Model) : Yes (asgn r) (seeds 22779) :=
  moveClause r 22779 (sparseMask 0x904090809123382) (by decide +kernel) fun h =>
  let h0 := pos h (eq6892 r) rfl
  let h1 := pos h (eq1162 r) rfl
  let h2 := pos h (eq1157 r) rfl
  let h3 := pos h (eq1155 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22780 (r : Model) : Yes (asgn r) (seeds 22780) :=
  moveClause r 22780 (sparseMask 0x8ce08d008d43384) (by decide +kernel) fun h =>
  let h0 := pos h (eq6893 r) rfl
  let h1 := pos h (eq1131 r) rfl
  let h2 := pos h (eq1129 r) rfl
  let h3 := pos h (eq1128 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22782 (r : Model) : Yes (asgn r) (seeds 22782) :=
  moveClause r 22782 (sparseMask 0x9040908090c3386) (by decide +kernel) fun h =>
  let h0 := pos h (eq6894 r) rfl
  let h1 := pos h (eq1159 r) rfl
  let h2 := pos h (eq1157 r) rfl
  let h3 := pos h (eq1155 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22783 (r : Model) : Yes (asgn r) (seeds 22783) :=
  moveClause r 22783 (sparseMask 0x9b809ba09bc3388) (by decide +kernel) fun h =>
  let h0 := pos h (eq6895 r) rfl
  let h1 := pos h (eq1247 r) rfl
  let h2 := pos h (eq1246 r) rfl
  let h3 := pos h (eq1245 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22784 (r : Model) : Yes (asgn r) (seeds 22784) :=
  moveClause r 22784 (sparseMask 0x97c09800984338a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6896 r) rfl
  let h1 := pos h (eq1219 r) rfl
  let h2 := pos h (eq1217 r) rfl
  let h3 := pos h (eq1215 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22785 (r : Model) : Yes (asgn r) (seeds 22785) :=
  moveClause r 22785 (sparseMask 0x768076a076c338c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6897 r) rfl
  let h1 := pos h (eq951 r) rfl
  let h2 := pos h (eq950 r) rfl
  let h3 := pos h (eq949 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22786 (r : Model) : Yes (asgn r) (seeds 22786) :=
  moveClause r 22786 (sparseMask 0x69406960698338e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6898 r) rfl
  let h1 := pos h (eq845 r) rfl
  let h2 := pos h (eq844 r) rfl
  let h3 := pos h (eq843 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22788 (r : Model) : Yes (asgn r) (seeds 22788) :=
  moveClause r 22788 (sparseMask 0x978098009843390) (by decide +kernel) fun h =>
  let h0 := pos h (eq6899 r) rfl
  let h1 := pos h (eq1219 r) rfl
  let h2 := pos h (eq1217 r) rfl
  let h3 := pos h (eq1213 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22789 (r : Model) : Yes (asgn r) (seeds 22789) :=
  moveClause r 22789 (sparseMask 0x8260828082a3392) (by decide +kernel) fun h =>
  let h0 := pos h (eq6900 r) rfl
  let h1 := pos h (eq1046 r) rfl
  let h2 := pos h (eq1045 r) rfl
  let h3 := pos h (eq1044 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22790 (r : Model) : Yes (asgn r) (seeds 22790) :=
  moveClause r 22790 (sparseMask 0x6aa06ac3394) (by decide +kernel) fun h =>
  let h0 := pos h (eq6901 r) rfl
  let h1 := pos h (eq855 r) rfl
  let h2 := pos h (eq854 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22792 (r : Model) : Yes (asgn r) (seeds 22792) :=
  moveClause r 22792 (sparseMask 0x978097c09843396) (by decide +kernel) fun h =>
  let h0 := pos h (eq6902 r) rfl
  let h1 := pos h (eq1219 r) rfl
  let h2 := pos h (eq1215 r) rfl
  let h3 := pos h (eq1213 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22793 (r : Model) : Yes (asgn r) (seeds 22793) :=
  moveClause r 22793 (sparseMask 0x8ce08d008d23398) (by decide +kernel) fun h =>
  let h0 := pos h (eq6903 r) rfl
  let h1 := pos h (eq1130 r) rfl
  let h2 := pos h (eq1129 r) rfl
  let h3 := pos h (eq1128 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22795 (r : Model) : Yes (asgn r) (seeds 22795) :=
  moveClause r 22795 (sparseMask 0x978097c0980339a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6904 r) rfl
  let h1 := pos h (eq1217 r) rfl
  let h2 := pos h (eq1215 r) rfl
  let h3 := pos h (eq1213 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22796 (r : Model) : Yes (asgn r) (seeds 22796) :=
  moveClause r 22796 (sparseMask 0x953339b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6905 r) rfl
  let h1 := neg h (eq1195 r) rfl
  h0.1 h1

theorem seed22797 (r : Model) : Yes (asgn r) (seeds 22797) :=
  moveClause r 22797 (sparseMask 0x951339b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6905 r) rfl
  let h1 := neg h (eq1194 r) rfl
  h0.2.1 h1

theorem seed22798 (r : Model) : Yes (asgn r) (seeds 22798) :=
  moveClause r 22798 (sparseMask 0x94f339b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6905 r) rfl
  let h1 := neg h (eq1193 r) rfl
  h0.2.2 h1

theorem seed22799 (r : Model) : Yes (asgn r) (seeds 22799) :=
  moveClause r 22799 (sparseMask 0x95009520954339c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6905 r) rfl
  let h1 := pos h (eq1195 r) rfl
  let h2 := pos h (eq1194 r) rfl
  let h3 := pos h (eq1193 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22801 (r : Model) : Yes (asgn r) (seeds 22801) :=
  moveClause r 22801 (sparseMask 0x2f60308030e0314339e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6906 r) rfl
  let h1 := pos h (eq395 r) rfl
  let h2 := pos h (eq392 r) rfl
  let h3 := pos h (eq389 r) rfl
  let h4 := pos h (eq380 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22802 (r : Model) : Yes (asgn r) (seeds 22802) :=
  moveClause r 22802 (sparseMask 0x8e009a009e00a233a0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6907 r) rfl
  let h1 := pos h (eq82 r) rfl
  let h2 := pos h (eq80 r) rfl
  let h3 := pos h (eq78 r) rfl
  let h4 := pos h (eq72 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22803 (r : Model) : Yes (asgn r) (seeds 22803) :=
  moveClause r 22803 (sparseMask 0x2f60302030e031433a2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6908 r) rfl
  let h1 := pos h (eq395 r) rfl
  let h2 := pos h (eq392 r) rfl
  let h3 := pos h (eq386 r) rfl
  let h4 := pos h (eq380 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22804 (r : Model) : Yes (asgn r) (seeds 22804) :=
  moveClause r 22804 (sparseMask 0x8e0096009e00a233a4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6909 r) rfl
  let h1 := pos h (eq82 r) rfl
  let h2 := pos h (eq80 r) rfl
  let h3 := pos h (eq76 r) rfl
  let h4 := pos h (eq72 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22805 (r : Model) : Yes (asgn r) (seeds 22805) :=
  moveClause r 22805 (sparseMask 0x2f603020308031433a6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6910 r) rfl
  let h1 := pos h (eq395 r) rfl
  let h2 := pos h (eq389 r) rfl
  let h3 := pos h (eq386 r) rfl
  let h4 := pos h (eq380 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22806 (r : Model) : Yes (asgn r) (seeds 22806) :=
  moveClause r 22806 (sparseMask 0x8e0096009a00a233a8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6911 r) rfl
  let h1 := pos h (eq82 r) rfl
  let h2 := pos h (eq78 r) rfl
  let h3 := pos h (eq76 r) rfl
  let h4 := pos h (eq72 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22807 (r : Model) : Yes (asgn r) (seeds 22807) :=
  moveClause r 22807 (sparseMask 0x2f603020308030e33aa) (by decide +kernel) fun h =>
  let h0 := pos h (eq6912 r) rfl
  let h1 := pos h (eq392 r) rfl
  let h2 := pos h (eq389 r) rfl
  let h3 := pos h (eq386 r) rfl
  let h4 := pos h (eq380 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22808 (r : Model) : Yes (asgn r) (seeds 22808) :=
  moveClause r 22808 (sparseMask 0x8e0096009a009e33ac) (by decide +kernel) fun h =>
  let h0 := pos h (eq6913 r) rfl
  let h1 := pos h (eq80 r) rfl
  let h2 := pos h (eq78 r) rfl
  let h3 := pos h (eq76 r) rfl
  let h4 := pos h (eq72 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22809 (r : Model) : Yes (asgn r) (seeds 22809) :=
  moveClause r 22809 (sparseMask 0x4040416041c042233ae) (by decide +kernel) fun h =>
  let h0 := pos h (eq6914 r) rfl
  let h1 := pos h (eq530 r) rfl
  let h2 := pos h (eq527 r) rfl
  let h3 := pos h (eq524 r) rfl
  let h4 := pos h (eq515 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22810 (r : Model) : Yes (asgn r) (seeds 22810) :=
  moveClause r 22810 (sparseMask 0xc800d400d800dc33b0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6915 r) rfl
  let h1 := pos h (eq111 r) rfl
  let h2 := pos h (eq109 r) rfl
  let h3 := pos h (eq107 r) rfl
  let h4 := pos h (eq101 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22811 (r : Model) : Yes (asgn r) (seeds 22811) :=
  moveClause r 22811 (sparseMask 0x4040410041c042233b2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6916 r) rfl
  let h1 := pos h (eq530 r) rfl
  let h2 := pos h (eq527 r) rfl
  let h3 := pos h (eq521 r) rfl
  let h4 := pos h (eq515 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22812 (r : Model) : Yes (asgn r) (seeds 22812) :=
  moveClause r 22812 (sparseMask 0xc800d000d800dc33b4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6917 r) rfl
  let h1 := pos h (eq111 r) rfl
  let h2 := pos h (eq109 r) rfl
  let h3 := pos h (eq105 r) rfl
  let h4 := pos h (eq101 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22813 (r : Model) : Yes (asgn r) (seeds 22813) :=
  moveClause r 22813 (sparseMask 0x40404100416042233b6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6918 r) rfl
  let h1 := pos h (eq530 r) rfl
  let h2 := pos h (eq524 r) rfl
  let h3 := pos h (eq521 r) rfl
  let h4 := pos h (eq515 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22814 (r : Model) : Yes (asgn r) (seeds 22814) :=
  moveClause r 22814 (sparseMask 0xc800d000d400dc33b8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6919 r) rfl
  let h1 := pos h (eq111 r) rfl
  let h2 := pos h (eq107 r) rfl
  let h3 := pos h (eq105 r) rfl
  let h4 := pos h (eq101 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22815 (r : Model) : Yes (asgn r) (seeds 22815) :=
  moveClause r 22815 (sparseMask 0x40404100416041c33ba) (by decide +kernel) fun h =>
  let h0 := pos h (eq6920 r) rfl
  let h1 := pos h (eq527 r) rfl
  let h2 := pos h (eq524 r) rfl
  let h3 := pos h (eq521 r) rfl
  let h4 := pos h (eq515 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22816 (r : Model) : Yes (asgn r) (seeds 22816) :=
  moveClause r 22816 (sparseMask 0xd333bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq6921 r) rfl
  let h1 := neg h (eq107 r) rfl
  h0.2.1 h1

theorem seed22817 (r : Model) : Yes (asgn r) (seeds 22817) :=
  moveClause r 22817 (sparseMask 0xc800d000d400d833bc) (by decide +kernel) fun h =>
  let h0 := pos h (eq6921 r) rfl
  let h1 := pos h (eq109 r) rfl
  let h2 := pos h (eq107 r) rfl
  let h3 := pos h (eq105 r) rfl
  let h4 := pos h (eq101 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22820 (r : Model) : Yes (asgn r) (seeds 22820) :=
  moveClause r 22820 (sparseMask 0x50c051e0524052a33be) (by decide +kernel) fun h =>
  let h0 := pos h (eq6922 r) rfl
  let h1 := pos h (eq662 r) rfl
  let h2 := pos h (eq659 r) rfl
  let h3 := pos h (eq656 r) rfl
  let h4 := pos h (eq647 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22821 (r : Model) : Yes (asgn r) (seeds 22821) :=
  moveClause r 22821 (sparseMask 0x102010e0112011633c0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6923 r) rfl
  let h1 := pos h (eq140 r) rfl
  let h2 := pos h (eq138 r) rfl
  let h3 := pos h (eq136 r) rfl
  let h4 := pos h (eq130 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22823 (r : Model) : Yes (asgn r) (seeds 22823) :=
  moveClause r 22823 (sparseMask 0x50c05180524052a33c2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6924 r) rfl
  let h1 := pos h (eq662 r) rfl
  let h2 := pos h (eq659 r) rfl
  let h3 := pos h (eq653 r) rfl
  let h4 := pos h (eq647 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22824 (r : Model) : Yes (asgn r) (seeds 22824) :=
  moveClause r 22824 (sparseMask 0x102010a0112011633c4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6925 r) rfl
  let h1 := pos h (eq140 r) rfl
  let h2 := pos h (eq138 r) rfl
  let h3 := pos h (eq134 r) rfl
  let h4 := pos h (eq130 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22825 (r : Model) : Yes (asgn r) (seeds 22825) :=
  moveClause r 22825 (sparseMask 0x50c0518051e052a33c6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6926 r) rfl
  let h1 := pos h (eq662 r) rfl
  let h2 := pos h (eq656 r) rfl
  let h3 := pos h (eq653 r) rfl
  let h4 := pos h (eq647 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22826 (r : Model) : Yes (asgn r) (seeds 22826) :=
  moveClause r 22826 (sparseMask 0x102010a010e011633c8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6927 r) rfl
  let h1 := pos h (eq140 r) rfl
  let h2 := pos h (eq136 r) rfl
  let h3 := pos h (eq134 r) rfl
  let h4 := pos h (eq130 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22828 (r : Model) : Yes (asgn r) (seeds 22828) :=
  moveClause r 22828 (sparseMask 0x50c0518051e052433ca) (by decide +kernel) fun h =>
  let h0 := pos h (eq6928 r) rfl
  let h1 := pos h (eq659 r) rfl
  let h2 := pos h (eq656 r) rfl
  let h3 := pos h (eq653 r) rfl
  let h4 := pos h (eq647 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22829 (r : Model) : Yes (asgn r) (seeds 22829) :=
  moveClause r 22829 (sparseMask 0x102010a010e011233cc) (by decide +kernel) fun h =>
  let h0 := pos h (eq6929 r) rfl
  let h1 := pos h (eq138 r) rfl
  let h2 := pos h (eq136 r) rfl
  let h3 := pos h (eq134 r) rfl
  let h4 := pos h (eq130 r) rfl
  h0 ⟨h1,h2,h3,h4⟩

theorem seed22831 (r : Model) : Yes (asgn r) (seeds 22831) :=
  moveClause r 22831 (sparseMask 0x618061e062433ce) (by decide +kernel) fun h =>
  let h0 := pos h (eq6930 r) rfl
  let h1 := pos h (eq787 r) rfl
  let h2 := pos h (eq784 r) rfl
  let h3 := pos h (eq781 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22832 (r : Model) : Yes (asgn r) (seeds 22832) :=
  moveClause r 22832 (sparseMask 0x13c0140014433d0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6931 r) rfl
  let h1 := pos h (eq163 r) rfl
  let h2 := pos h (eq161 r) rfl
  let h3 := pos h (eq159 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22834 (r : Model) : Yes (asgn r) (seeds 22834) :=
  moveClause r 22834 (sparseMask 0x612061e062433d2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6932 r) rfl
  let h1 := pos h (eq787 r) rfl
  let h2 := pos h (eq784 r) rfl
  let h3 := pos h (eq778 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22835 (r : Model) : Yes (asgn r) (seeds 22835) :=
  moveClause r 22835 (sparseMask 0x1380140014433d4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6933 r) rfl
  let h1 := pos h (eq163 r) rfl
  let h2 := pos h (eq161 r) rfl
  let h3 := pos h (eq157 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22837 (r : Model) : Yes (asgn r) (seeds 22837) :=
  moveClause r 22837 (sparseMask 0x6120618062433d6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6934 r) rfl
  let h1 := pos h (eq787 r) rfl
  let h2 := pos h (eq781 r) rfl
  let h3 := pos h (eq778 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22838 (r : Model) : Yes (asgn r) (seeds 22838) :=
  moveClause r 22838 (sparseMask 0x138013c014433d8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6935 r) rfl
  let h1 := pos h (eq163 r) rfl
  let h2 := pos h (eq159 r) rfl
  let h3 := pos h (eq157 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22840 (r : Model) : Yes (asgn r) (seeds 22840) :=
  moveClause r 22840 (sparseMask 0x6120618061e33da) (by decide +kernel) fun h =>
  let h0 := pos h (eq6936 r) rfl
  let h1 := pos h (eq784 r) rfl
  let h2 := pos h (eq781 r) rfl
  let h3 := pos h (eq778 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22841 (r : Model) : Yes (asgn r) (seeds 22841) :=
  moveClause r 22841 (sparseMask 0x138013c014033dc) (by decide +kernel) fun h =>
  let h0 := pos h (eq6937 r) rfl
  let h1 := pos h (eq161 r) rfl
  let h2 := pos h (eq159 r) rfl
  let h3 := pos h (eq157 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22846 (r : Model) : Yes (asgn r) (seeds 22846) :=
  moveClause r 22846 (sparseMask 0x7b407c407ca33de) (by decide +kernel) fun h =>
  let h0 := pos h (eq6938 r) rfl
  let h1 := pos h (eq998 r) rfl
  let h2 := pos h (eq995 r) rfl
  let h3 := pos h (eq987 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22847 (r : Model) : Yes (asgn r) (seeds 22847) :=
  moveClause r 22847 (sparseMask 0x8e008e233e0) (by decide +kernel) fun h =>
  let h0 := pos h (eq6939 r) rfl
  let h1 := pos h (eq1138 r) rfl
  let h2 := pos h (eq1137 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22849 (r : Model) : Yes (asgn r) (seeds 22849) :=
  moveClause r 22849 (sparseMask 0x7b407be07ca33e2) (by decide +kernel) fun h =>
  let h0 := pos h (eq6940 r) rfl
  let h1 := pos h (eq998 r) rfl
  let h2 := pos h (eq992 r) rfl
  let h3 := pos h (eq987 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22850 (r : Model) : Yes (asgn r) (seeds 22850) :=
  moveClause r 22850 (sparseMask 0x95e096033e4) (by decide +kernel) fun h =>
  let h0 := pos h (eq6941 r) rfl
  let h1 := pos h (eq1201 r) rfl
  let h2 := pos h (eq1200 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22852 (r : Model) : Yes (asgn r) (seeds 22852) :=
  moveClause r 22852 (sparseMask 0x7b407be07c433e6) (by decide +kernel) fun h =>
  let h0 := pos h (eq6942 r) rfl
  let h1 := pos h (eq995 r) rfl
  let h2 := pos h (eq992 r) rfl
  let h3 := pos h (eq987 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed22853 (r : Model) : Yes (asgn r) (seeds 22853) :=
  moveClause r 22853 (sparseMask 0x9c409c633e8) (by decide +kernel) fun h =>
  let h0 := pos h (eq6943 r) rfl
  let h1 := pos h (eq1252 r) rfl
  let h2 := pos h (eq1251 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22859 (r : Model) : Yes (asgn r) (seeds 22859) :=
  moveClause r 22859 (sparseMask 0x8680876087c33ea) (by decide +kernel) fun h =>
  let h0 := pos h (eq6944 r) rfl
  let h1 := pos h (eq1087 r) rfl
  let h2 := pos h (eq1084 r) rfl
  let h3 := pos h (eq1077 r) rfl
  h0 ⟨h1,h2,h3⟩

end ElevenFiveSAT
