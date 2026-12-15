import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed16740 (r : Model) : Yes (asgn r) (seeds 16740) :=
  moveClause r 16740 (sparseMask 0x2f922e5230e) (by decide +kernel) fun h =>
  let h0 := pos h (eq4730 r) rfl
  let h1 := neg h (eq382 r) rfl
  let h2 := neg h (eq4710 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16741 (r : Model) : Yes (asgn r) (seeds 16741) :=
  moveClause r 16741 (sparseMask 0x300230f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4731 r) rfl
  let h1 := pos h (eq385 r) rfl
  h1 h0.1

theorem seed16742 (r : Model) : Yes (asgn r) (seeds 16742) :=
  moveClause r 16742 (sparseMask 0x22e8230f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4731 r) rfl
  let h1 := pos h (eq4711 r) rfl
  h1 h0.2

theorem seed16743 (r : Model) : Yes (asgn r) (seeds 16743) :=
  moveClause r 16743 (sparseMask 0x2ff22e72310) (by decide +kernel) fun h =>
  let h0 := pos h (eq4731 r) rfl
  let h1 := neg h (eq385 r) rfl
  let h2 := neg h (eq4711 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16744 (r : Model) : Yes (asgn r) (seeds 16744) :=
  moveClause r 16744 (sparseMask 0x3062311) (by decide +kernel) fun h =>
  let h0 := neg h (eq4732 r) rfl
  let h1 := pos h (eq388 r) rfl
  h1 h0.1

theorem seed16745 (r : Model) : Yes (asgn r) (seeds 16745) :=
  moveClause r 16745 (sparseMask 0x22ea2311) (by decide +kernel) fun h =>
  let h0 := neg h (eq4732 r) rfl
  let h1 := pos h (eq4712 r) rfl
  h1 h0.2

theorem seed16746 (r : Model) : Yes (asgn r) (seeds 16746) :=
  moveClause r 16746 (sparseMask 0x30522e92312) (by decide +kernel) fun h =>
  let h0 := pos h (eq4732 r) rfl
  let h1 := neg h (eq388 r) rfl
  let h2 := neg h (eq4712 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16747 (r : Model) : Yes (asgn r) (seeds 16747) :=
  moveClause r 16747 (sparseMask 0x30c2313) (by decide +kernel) fun h =>
  let h0 := neg h (eq4733 r) rfl
  let h1 := pos h (eq391 r) rfl
  h1 h0.1

theorem seed16748 (r : Model) : Yes (asgn r) (seeds 16748) :=
  moveClause r 16748 (sparseMask 0x22ec2313) (by decide +kernel) fun h =>
  let h0 := neg h (eq4733 r) rfl
  let h1 := pos h (eq4713 r) rfl
  h1 h0.2

theorem seed16749 (r : Model) : Yes (asgn r) (seeds 16749) :=
  moveClause r 16749 (sparseMask 0x30b22eb2314) (by decide +kernel) fun h =>
  let h0 := pos h (eq4733 r) rfl
  let h1 := neg h (eq391 r) rfl
  let h2 := neg h (eq4713 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16750 (r : Model) : Yes (asgn r) (seeds 16750) :=
  moveClause r 16750 (sparseMask 0x3122315) (by decide +kernel) fun h =>
  let h0 := neg h (eq4734 r) rfl
  let h1 := pos h (eq394 r) rfl
  h1 h0.1

theorem seed16751 (r : Model) : Yes (asgn r) (seeds 16751) :=
  moveClause r 16751 (sparseMask 0x22ee2315) (by decide +kernel) fun h =>
  let h0 := neg h (eq4734 r) rfl
  let h1 := pos h (eq4714 r) rfl
  h1 h0.2

theorem seed16752 (r : Model) : Yes (asgn r) (seeds 16752) :=
  moveClause r 16752 (sparseMask 0x31122ed2316) (by decide +kernel) fun h =>
  let h0 := pos h (eq4734 r) rfl
  let h1 := neg h (eq394 r) rfl
  let h2 := neg h (eq4714 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16753 (r : Model) : Yes (asgn r) (seeds 16753) :=
  moveClause r 16753 (sparseMask 0x22de230423062308230a230c230e2310231223142316) (by decide +kernel) fun h =>
  let h0 := pos h (eq4706 r) rfl
  let h1 := pos h (eq4725 r) rfl
  let h2 := pos h (eq4726 r) rfl
  let h3 := pos h (eq4727 r) rfl
  let h4 := pos h (eq4728 r) rfl
  let h5 := pos h (eq4729 r) rfl
  let h6 := pos h (eq4730 r) rfl
  let h7 := pos h (eq4731 r) rfl
  let h8 := pos h (eq4732 r) rfl
  let h9 := pos h (eq4733 r) rfl
  let h10 := pos h (eq4734 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 1 (by decide)).2.2.2.2 2 (by decide) h0
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1 ⟨⟨b.2,b.1⟩,t⟩
    · exact h2 ⟨⟨b.2,b.1⟩,t⟩
    · exact r.q.gir 2 b.1
    · exact h3 ⟨⟨b.2,(swap r 3 2 b.1)⟩,t⟩
    · exact h4 ⟨⟨b.2,(swap r 4 2 b.1)⟩,t⟩
    · exact h5 ⟨⟨b.2,(swap r 5 2 b.1)⟩,t⟩
    · exact h6 ⟨⟨b.2,(swap r 6 2 b.1)⟩,t⟩
    · exact h7 ⟨⟨b.2,(swap r 7 2 b.1)⟩,t⟩
    · exact h8 ⟨⟨b.2,(swap r 8 2 b.1)⟩,t⟩
    · exact h9 ⟨⟨b.2,(swap r 9 2 b.1)⟩,t⟩
    · exact h10 ⟨⟨b.2,(swap r 10 2 b.1)⟩,t⟩

theorem seed16754 (r : Model) : Yes (asgn r) (seeds 16754) :=
  moveClause r 16754 (sparseMask 0x6d22d922dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4706 r) rfl
  let h1 := neg h (eq4704 r) rfl
  let h2 := neg h (eq56 r) rfl
  (r.wit 1 (by decide)).1 2 0 h0 h1 (swap r 0 2 h2)

theorem seed16755 (r : Model) : Yes (asgn r) (seeds 16755) :=
  moveClause r 16755 (sparseMask 0xac322df) (by decide +kernel) fun h =>
  let h0 := neg h (eq4707 r) rfl
  let h1 := neg h (eq1379 r) rfl
  (r.wit 1 (by decide)).2.2.2.1 3 h0 ⟨(swap r 1 3 h1.2),h1.1⟩

theorem seed16756 (r : Model) : Yes (asgn r) (seeds 16756) :=
  moveClause r 16756 (sparseMask 0xac22317) (by decide +kernel) fun h =>
  let h0 := neg h (eq4735 r) rfl
  let h1 := pos h (eq1378 r) rfl
  h1 h0.1

theorem seed16757 (r : Model) : Yes (asgn r) (seeds 16757) :=
  moveClause r 16757 (sparseMask 0x22da2317) (by decide +kernel) fun h =>
  let h0 := neg h (eq4735 r) rfl
  let h1 := pos h (eq4704 r) rfl
  h1 h0.2

theorem seed16758 (r : Model) : Yes (asgn r) (seeds 16758) :=
  moveClause r 16758 (sparseMask 0xac122d92318) (by decide +kernel) fun h =>
  let h0 := pos h (eq4735 r) rfl
  let h1 := neg h (eq1378 r) rfl
  let h2 := neg h (eq4704 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16759 (r : Model) : Yes (asgn r) (seeds 16759) :=
  moveClause r 16759 (sparseMask 0x22dc2319) (by decide +kernel) fun h =>
  let h0 := neg h (eq4736 r) rfl
  let h1 := pos h (eq4705 r) rfl
  h1 h0.2

theorem seed16760 (r : Model) : Yes (asgn r) (seeds 16760) :=
  moveClause r 16760 (sparseMask 0xa6e231b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4737 r) rfl
  let h1 := pos h (eq1336 r) rfl
  h1 h0.1

theorem seed16761 (r : Model) : Yes (asgn r) (seeds 16761) :=
  moveClause r 16761 (sparseMask 0x22de231b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4737 r) rfl
  let h1 := pos h (eq4706 r) rfl
  h1 h0.2

theorem seed16762 (r : Model) : Yes (asgn r) (seeds 16762) :=
  moveClause r 16762 (sparseMask 0xa6d22dd231c) (by decide +kernel) fun h =>
  let h0 := pos h (eq4737 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq4706 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16763 (r : Model) : Yes (asgn r) (seeds 16763) :=
  moveClause r 16763 (sparseMask 0xb42231d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4738 r) rfl
  let h1 := pos h (eq1442 r) rfl
  h1 h0.1

theorem seed16764 (r : Model) : Yes (asgn r) (seeds 16764) :=
  moveClause r 16764 (sparseMask 0x22e2231d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4738 r) rfl
  let h1 := pos h (eq4708 r) rfl
  h1 h0.2

theorem seed16765 (r : Model) : Yes (asgn r) (seeds 16765) :=
  moveClause r 16765 (sparseMask 0xb4122e1231e) (by decide +kernel) fun h =>
  let h0 := pos h (eq4738 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq4708 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16766 (r : Model) : Yes (asgn r) (seeds 16766) :=
  moveClause r 16766 (sparseMask 0x402231f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4739 r) rfl
  let h1 := pos h (eq514 r) rfl
  h1 h0.1

theorem seed16767 (r : Model) : Yes (asgn r) (seeds 16767) :=
  moveClause r 16767 (sparseMask 0x22e4231f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4739 r) rfl
  let h1 := pos h (eq4709 r) rfl
  h1 h0.2

theorem seed16768 (r : Model) : Yes (asgn r) (seeds 16768) :=
  moveClause r 16768 (sparseMask 0x40122e32320) (by decide +kernel) fun h =>
  let h0 := pos h (eq4739 r) rfl
  let h1 := neg h (eq514 r) rfl
  let h2 := neg h (eq4709 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16769 (r : Model) : Yes (asgn r) (seeds 16769) :=
  moveClause r 16769 (sparseMask 0x4082321) (by decide +kernel) fun h =>
  let h0 := neg h (eq4740 r) rfl
  let h1 := pos h (eq517 r) rfl
  h1 h0.1

theorem seed16770 (r : Model) : Yes (asgn r) (seeds 16770) :=
  moveClause r 16770 (sparseMask 0x22e62321) (by decide +kernel) fun h =>
  let h0 := neg h (eq4740 r) rfl
  let h1 := pos h (eq4710 r) rfl
  h1 h0.2

theorem seed16771 (r : Model) : Yes (asgn r) (seeds 16771) :=
  moveClause r 16771 (sparseMask 0x40722e52322) (by decide +kernel) fun h =>
  let h0 := pos h (eq4740 r) rfl
  let h1 := neg h (eq517 r) rfl
  let h2 := neg h (eq4710 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16772 (r : Model) : Yes (asgn r) (seeds 16772) :=
  moveClause r 16772 (sparseMask 0x40e2323) (by decide +kernel) fun h =>
  let h0 := neg h (eq4741 r) rfl
  let h1 := pos h (eq520 r) rfl
  h1 h0.1

theorem seed16773 (r : Model) : Yes (asgn r) (seeds 16773) :=
  moveClause r 16773 (sparseMask 0x22e82323) (by decide +kernel) fun h =>
  let h0 := neg h (eq4741 r) rfl
  let h1 := pos h (eq4711 r) rfl
  h1 h0.2

theorem seed16774 (r : Model) : Yes (asgn r) (seeds 16774) :=
  moveClause r 16774 (sparseMask 0x40d22e72324) (by decide +kernel) fun h =>
  let h0 := pos h (eq4741 r) rfl
  let h1 := neg h (eq520 r) rfl
  let h2 := neg h (eq4711 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16775 (r : Model) : Yes (asgn r) (seeds 16775) :=
  moveClause r 16775 (sparseMask 0x4142325) (by decide +kernel) fun h =>
  let h0 := neg h (eq4742 r) rfl
  let h1 := pos h (eq523 r) rfl
  h1 h0.1

theorem seed16776 (r : Model) : Yes (asgn r) (seeds 16776) :=
  moveClause r 16776 (sparseMask 0x22ea2325) (by decide +kernel) fun h =>
  let h0 := neg h (eq4742 r) rfl
  let h1 := pos h (eq4712 r) rfl
  h1 h0.2

theorem seed16777 (r : Model) : Yes (asgn r) (seeds 16777) :=
  moveClause r 16777 (sparseMask 0x41322e92326) (by decide +kernel) fun h =>
  let h0 := pos h (eq4742 r) rfl
  let h1 := neg h (eq523 r) rfl
  let h2 := neg h (eq4712 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16778 (r : Model) : Yes (asgn r) (seeds 16778) :=
  moveClause r 16778 (sparseMask 0x41a2327) (by decide +kernel) fun h =>
  let h0 := neg h (eq4743 r) rfl
  let h1 := pos h (eq526 r) rfl
  h1 h0.1

theorem seed16779 (r : Model) : Yes (asgn r) (seeds 16779) :=
  moveClause r 16779 (sparseMask 0x22ec2327) (by decide +kernel) fun h =>
  let h0 := neg h (eq4743 r) rfl
  let h1 := pos h (eq4713 r) rfl
  h1 h0.2

theorem seed16780 (r : Model) : Yes (asgn r) (seeds 16780) :=
  moveClause r 16780 (sparseMask 0x41922eb2328) (by decide +kernel) fun h =>
  let h0 := pos h (eq4743 r) rfl
  let h1 := neg h (eq526 r) rfl
  let h2 := neg h (eq4713 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16781 (r : Model) : Yes (asgn r) (seeds 16781) :=
  moveClause r 16781 (sparseMask 0x4202329) (by decide +kernel) fun h =>
  let h0 := neg h (eq4744 r) rfl
  let h1 := pos h (eq529 r) rfl
  h1 h0.1

theorem seed16782 (r : Model) : Yes (asgn r) (seeds 16782) :=
  moveClause r 16782 (sparseMask 0x22ee2329) (by decide +kernel) fun h =>
  let h0 := neg h (eq4744 r) rfl
  let h1 := pos h (eq4714 r) rfl
  h1 h0.2

theorem seed16783 (r : Model) : Yes (asgn r) (seeds 16783) :=
  moveClause r 16783 (sparseMask 0x41f22ed232a) (by decide +kernel) fun h =>
  let h0 := pos h (eq4744 r) rfl
  let h1 := neg h (eq529 r) rfl
  let h2 := neg h (eq4714 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16784 (r : Model) : Yes (asgn r) (seeds 16784) :=
  moveClause r 16784 (sparseMask 0x22e02318231a231c231e23202322232423262328232a) (by decide +kernel) fun h =>
  let h0 := pos h (eq4707 r) rfl
  let h1 := pos h (eq4735 r) rfl
  let h2 := pos h (eq4736 r) rfl
  let h3 := pos h (eq4737 r) rfl
  let h4 := pos h (eq4738 r) rfl
  let h5 := pos h (eq4739 r) rfl
  let h6 := pos h (eq4740 r) rfl
  let h7 := pos h (eq4741 r) rfl
  let h8 := pos h (eq4742 r) rfl
  let h9 := pos h (eq4743 r) rfl
  let h10 := pos h (eq4744 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 1 (by decide)).2.2.2.2 3 (by decide) h0
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1 ⟨⟨b.2,b.1⟩,t⟩
    · exact h2 ⟨⟨b.2,b.1⟩,t⟩
    · exact h3 ⟨⟨b.2,b.1⟩,t⟩
    · exact r.q.gir 3 b.1
    · exact h4 ⟨⟨b.2,(swap r 4 3 b.1)⟩,t⟩
    · exact h5 ⟨⟨b.2,(swap r 5 3 b.1)⟩,t⟩
    · exact h6 ⟨⟨b.2,(swap r 6 3 b.1)⟩,t⟩
    · exact h7 ⟨⟨b.2,(swap r 7 3 b.1)⟩,t⟩
    · exact h8 ⟨⟨b.2,(swap r 8 3 b.1)⟩,t⟩
    · exact h9 ⟨⟨b.2,(swap r 9 3 b.1)⟩,t⟩
    · exact h10 ⟨⟨b.2,(swap r 10 3 b.1)⟩,t⟩

theorem seed16785 (r : Model) : Yes (asgn r) (seeds 16785) :=
  moveClause r 16785 (sparseMask 0xa722d922df) (by decide +kernel) fun h =>
  let h0 := neg h (eq4707 r) rfl
  let h1 := neg h (eq4704 r) rfl
  let h2 := neg h (eq85 r) rfl
  (r.wit 1 (by decide)).1 3 0 h0 h1 (swap r 0 3 h2)

theorem seed16786 (r : Model) : Yes (asgn r) (seeds 16786) :=
  moveClause r 16786 (sparseMask 0x33522dd22df) (by decide +kernel) fun h =>
  let h0 := neg h (eq4707 r) rfl
  let h1 := neg h (eq4706 r) rfl
  let h2 := neg h (eq412 r) rfl
  (r.wit 1 (by decide)).1 3 2 h0 h1 (swap r 2 3 h2)

theorem seed16787 (r : Model) : Yes (asgn r) (seeds 16787) :=
  moveClause r 16787 (sparseMask 0xb2522e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4708 r) rfl
  let h1 := neg h (eq1428 r) rfl
  (r.wit 1 (by decide)).2.2.2.1 4 h0 ⟨(swap r 1 4 h1.2),h1.1⟩

theorem seed16788 (r : Model) : Yes (asgn r) (seeds 16788) :=
  moveClause r 16788 (sparseMask 0xb24232b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4745 r) rfl
  let h1 := pos h (eq1427 r) rfl
  h1 h0.1

theorem seed16789 (r : Model) : Yes (asgn r) (seeds 16789) :=
  moveClause r 16789 (sparseMask 0x22da232b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4745 r) rfl
  let h1 := pos h (eq4704 r) rfl
  h1 h0.2

theorem seed16790 (r : Model) : Yes (asgn r) (seeds 16790) :=
  moveClause r 16790 (sparseMask 0xb2322d9232c) (by decide +kernel) fun h =>
  let h0 := pos h (eq4745 r) rfl
  let h1 := neg h (eq1427 r) rfl
  let h2 := neg h (eq4704 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16791 (r : Model) : Yes (asgn r) (seeds 16791) :=
  moveClause r 16791 (sparseMask 0x22dc232d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4746 r) rfl
  let h1 := pos h (eq4705 r) rfl
  h1 h0.2

theorem seed16792 (r : Model) : Yes (asgn r) (seeds 16792) :=
  moveClause r 16792 (sparseMask 0xa7e232f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4747 r) rfl
  let h1 := pos h (eq1344 r) rfl
  h1 h0.1

theorem seed16793 (r : Model) : Yes (asgn r) (seeds 16793) :=
  moveClause r 16793 (sparseMask 0x22de232f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4747 r) rfl
  let h1 := pos h (eq4706 r) rfl
  h1 h0.2

theorem seed16794 (r : Model) : Yes (asgn r) (seeds 16794) :=
  moveClause r 16794 (sparseMask 0xa7d22dd2330) (by decide +kernel) fun h =>
  let h0 := pos h (eq4747 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq4706 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16795 (r : Model) : Yes (asgn r) (seeds 16795) :=
  moveClause r 16795 (sparseMask 0xae02331) (by decide +kernel) fun h =>
  let h0 := neg h (eq4748 r) rfl
  let h1 := pos h (eq1393 r) rfl
  h1 h0.1

theorem seed16796 (r : Model) : Yes (asgn r) (seeds 16796) :=
  moveClause r 16796 (sparseMask 0x22e02331) (by decide +kernel) fun h =>
  let h0 := neg h (eq4748 r) rfl
  let h1 := pos h (eq4707 r) rfl
  h1 h0.2

theorem seed16797 (r : Model) : Yes (asgn r) (seeds 16797) :=
  moveClause r 16797 (sparseMask 0xadf22df2332) (by decide +kernel) fun h =>
  let h0 := pos h (eq4748 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq4707 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16798 (r : Model) : Yes (asgn r) (seeds 16798) :=
  moveClause r 16798 (sparseMask 0x50a2333) (by decide +kernel) fun h =>
  let h0 := neg h (eq4749 r) rfl
  let h1 := pos h (eq646 r) rfl
  h1 h0.1

theorem seed16799 (r : Model) : Yes (asgn r) (seeds 16799) :=
  moveClause r 16799 (sparseMask 0x22e42333) (by decide +kernel) fun h =>
  let h0 := neg h (eq4749 r) rfl
  let h1 := pos h (eq4709 r) rfl
  h1 h0.2

theorem seed16800 (r : Model) : Yes (asgn r) (seeds 16800) :=
  moveClause r 16800 (sparseMask 0x50922e32334) (by decide +kernel) fun h =>
  let h0 := pos h (eq4749 r) rfl
  let h1 := neg h (eq646 r) rfl
  let h2 := neg h (eq4709 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16801 (r : Model) : Yes (asgn r) (seeds 16801) :=
  moveClause r 16801 (sparseMask 0x5102335) (by decide +kernel) fun h =>
  let h0 := neg h (eq4750 r) rfl
  let h1 := pos h (eq649 r) rfl
  h1 h0.1

theorem seed16802 (r : Model) : Yes (asgn r) (seeds 16802) :=
  moveClause r 16802 (sparseMask 0x22e62335) (by decide +kernel) fun h =>
  let h0 := neg h (eq4750 r) rfl
  let h1 := pos h (eq4710 r) rfl
  h1 h0.2

theorem seed16803 (r : Model) : Yes (asgn r) (seeds 16803) :=
  moveClause r 16803 (sparseMask 0x50f22e52336) (by decide +kernel) fun h =>
  let h0 := pos h (eq4750 r) rfl
  let h1 := neg h (eq649 r) rfl
  let h2 := neg h (eq4710 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16804 (r : Model) : Yes (asgn r) (seeds 16804) :=
  moveClause r 16804 (sparseMask 0x5162337) (by decide +kernel) fun h =>
  let h0 := neg h (eq4751 r) rfl
  let h1 := pos h (eq652 r) rfl
  h1 h0.1

theorem seed16805 (r : Model) : Yes (asgn r) (seeds 16805) :=
  moveClause r 16805 (sparseMask 0x22e82337) (by decide +kernel) fun h =>
  let h0 := neg h (eq4751 r) rfl
  let h1 := pos h (eq4711 r) rfl
  h1 h0.2

theorem seed16806 (r : Model) : Yes (asgn r) (seeds 16806) :=
  moveClause r 16806 (sparseMask 0x51522e72338) (by decide +kernel) fun h =>
  let h0 := pos h (eq4751 r) rfl
  let h1 := neg h (eq652 r) rfl
  let h2 := neg h (eq4711 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16807 (r : Model) : Yes (asgn r) (seeds 16807) :=
  moveClause r 16807 (sparseMask 0x51c2339) (by decide +kernel) fun h =>
  let h0 := neg h (eq4752 r) rfl
  let h1 := pos h (eq655 r) rfl
  h1 h0.1

theorem seed16808 (r : Model) : Yes (asgn r) (seeds 16808) :=
  moveClause r 16808 (sparseMask 0x22ea2339) (by decide +kernel) fun h =>
  let h0 := neg h (eq4752 r) rfl
  let h1 := pos h (eq4712 r) rfl
  h1 h0.2

theorem seed16809 (r : Model) : Yes (asgn r) (seeds 16809) :=
  moveClause r 16809 (sparseMask 0x51b22e9233a) (by decide +kernel) fun h =>
  let h0 := pos h (eq4752 r) rfl
  let h1 := neg h (eq655 r) rfl
  let h2 := neg h (eq4712 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16810 (r : Model) : Yes (asgn r) (seeds 16810) :=
  moveClause r 16810 (sparseMask 0x522233b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4753 r) rfl
  let h1 := pos h (eq658 r) rfl
  h1 h0.1

theorem seed16811 (r : Model) : Yes (asgn r) (seeds 16811) :=
  moveClause r 16811 (sparseMask 0x22ec233b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4753 r) rfl
  let h1 := pos h (eq4713 r) rfl
  h1 h0.2

theorem seed16812 (r : Model) : Yes (asgn r) (seeds 16812) :=
  moveClause r 16812 (sparseMask 0x52122eb233c) (by decide +kernel) fun h =>
  let h0 := pos h (eq4753 r) rfl
  let h1 := neg h (eq658 r) rfl
  let h2 := neg h (eq4713 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16813 (r : Model) : Yes (asgn r) (seeds 16813) :=
  moveClause r 16813 (sparseMask 0x528233d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4754 r) rfl
  let h1 := pos h (eq661 r) rfl
  h1 h0.1

theorem seed16814 (r : Model) : Yes (asgn r) (seeds 16814) :=
  moveClause r 16814 (sparseMask 0x22ee233d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4754 r) rfl
  let h1 := pos h (eq4714 r) rfl
  h1 h0.2

theorem seed16815 (r : Model) : Yes (asgn r) (seeds 16815) :=
  moveClause r 16815 (sparseMask 0x52722ed233e) (by decide +kernel) fun h =>
  let h0 := pos h (eq4754 r) rfl
  let h1 := neg h (eq661 r) rfl
  let h2 := neg h (eq4714 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16816 (r : Model) : Yes (asgn r) (seeds 16816) :=
  moveClause r 16816 (sparseMask 0x22e2232c232e23302332233423362338233a233c233e) (by decide +kernel) fun h =>
  let h0 := pos h (eq4708 r) rfl
  let h1 := pos h (eq4745 r) rfl
  let h2 := pos h (eq4746 r) rfl
  let h3 := pos h (eq4747 r) rfl
  let h4 := pos h (eq4748 r) rfl
  let h5 := pos h (eq4749 r) rfl
  let h6 := pos h (eq4750 r) rfl
  let h7 := pos h (eq4751 r) rfl
  let h8 := pos h (eq4752 r) rfl
  let h9 := pos h (eq4753 r) rfl
  let h10 := pos h (eq4754 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 1 (by decide)).2.2.2.2 4 (by decide) h0
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1 ⟨⟨b.2,b.1⟩,t⟩
    · exact h2 ⟨⟨b.2,b.1⟩,t⟩
    · exact h3 ⟨⟨b.2,b.1⟩,t⟩
    · exact h4 ⟨⟨b.2,b.1⟩,t⟩
    · exact r.q.gir 4 b.1
    · exact h5 ⟨⟨b.2,(swap r 5 4 b.1)⟩,t⟩
    · exact h6 ⟨⟨b.2,(swap r 6 4 b.1)⟩,t⟩
    · exact h7 ⟨⟨b.2,(swap r 7 4 b.1)⟩,t⟩
    · exact h8 ⟨⟨b.2,(swap r 8 4 b.1)⟩,t⟩
    · exact h9 ⟨⟨b.2,(swap r 9 4 b.1)⟩,t⟩
    · exact h10 ⟨⟨b.2,(swap r 10 4 b.1)⟩,t⟩

theorem seed16817 (r : Model) : Yes (asgn r) (seeds 16817) :=
  moveClause r 16817 (sparseMask 0xe122d922e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4708 r) rfl
  let h1 := neg h (eq4704 r) rfl
  let h2 := neg h (eq114 r) rfl
  (r.wit 1 (by decide)).1 4 0 h0 h1 (swap r 0 4 h2)

theorem seed16818 (r : Model) : Yes (asgn r) (seeds 16818) :=
  moveClause r 16818 (sparseMask 0x35722dd22e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4708 r) rfl
  let h1 := neg h (eq4706 r) rfl
  let h2 := neg h (eq429 r) rfl
  (r.wit 1 (by decide)).1 4 2 h0 h1 (swap r 2 4 h2)

theorem seed16819 (r : Model) : Yes (asgn r) (seeds 16819) :=
  moveClause r 16819 (sparseMask 0x45f22df22e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4708 r) rfl
  let h1 := neg h (eq4707 r) rfl
  let h2 := neg h (eq561 r) rfl
  (r.wit 1 (by decide)).1 4 3 h0 h1 (swap r 3 4 h2)

theorem seed16820 (r : Model) : Yes (asgn r) (seeds 16820) :=
  moveClause r 16820 (sparseMask 0x1df22e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4709 r) rfl
  let h1 := neg h (eq241 r) rfl
  (r.wit 1 (by decide)).2.2.2.1 5 h0 ⟨(swap r 1 5 h1.2),h1.1⟩

theorem seed16821 (r : Model) : Yes (asgn r) (seeds 16821) :=
  moveClause r 16821 (sparseMask 0x2d22e4) (by decide +kernel) fun h =>
  let h0 := neg h (eq24 r) rfl
  let h1 := pos h (eq4709 r) rfl
  h1 ((r.wit 1 (by decide)).2.2.1 5 h0)

theorem seed16822 (r : Model) : Yes (asgn r) (seeds 16822) :=
  moveClause r 16822 (sparseMask 0xb82233f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4755 r) rfl
  let h1 := pos h (eq1474 r) rfl
  h1 h0.1

theorem seed16823 (r : Model) : Yes (asgn r) (seeds 16823) :=
  moveClause r 16823 (sparseMask 0x22da233f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4755 r) rfl
  let h1 := pos h (eq4704 r) rfl
  h1 h0.2

theorem seed16824 (r : Model) : Yes (asgn r) (seeds 16824) :=
  moveClause r 16824 (sparseMask 0xb8122d92340) (by decide +kernel) fun h =>
  let h0 := pos h (eq4755 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq4704 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16825 (r : Model) : Yes (asgn r) (seeds 16825) :=
  moveClause r 16825 (sparseMask 0x22dc2341) (by decide +kernel) fun h =>
  let h0 := neg h (eq4756 r) rfl
  let h1 := pos h (eq4705 r) rfl
  h1 h0.2

theorem seed16826 (r : Model) : Yes (asgn r) (seeds 16826) :=
  moveClause r 16826 (sparseMask 0xa8c2343) (by decide +kernel) fun h =>
  let h0 := neg h (eq4757 r) rfl
  let h1 := pos h (eq1351 r) rfl
  h1 h0.1

theorem seed16827 (r : Model) : Yes (asgn r) (seeds 16827) :=
  moveClause r 16827 (sparseMask 0x22de2343) (by decide +kernel) fun h =>
  let h0 := neg h (eq4757 r) rfl
  let h1 := pos h (eq4706 r) rfl
  h1 h0.2

theorem seed16828 (r : Model) : Yes (asgn r) (seeds 16828) :=
  moveClause r 16828 (sparseMask 0xa8b22dd2344) (by decide +kernel) fun h =>
  let h0 := pos h (eq4757 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq4706 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16829 (r : Model) : Yes (asgn r) (seeds 16829) :=
  moveClause r 16829 (sparseMask 0xaee2345) (by decide +kernel) fun h =>
  let h0 := neg h (eq4758 r) rfl
  let h1 := pos h (eq1400 r) rfl
  h1 h0.1

theorem seed16830 (r : Model) : Yes (asgn r) (seeds 16830) :=
  moveClause r 16830 (sparseMask 0x22e02345) (by decide +kernel) fun h =>
  let h0 := neg h (eq4758 r) rfl
  let h1 := pos h (eq4707 r) rfl
  h1 h0.2

theorem seed16831 (r : Model) : Yes (asgn r) (seeds 16831) :=
  moveClause r 16831 (sparseMask 0xaed22df2346) (by decide +kernel) fun h =>
  let h0 := pos h (eq4758 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq4707 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16832 (r : Model) : Yes (asgn r) (seeds 16832) :=
  moveClause r 16832 (sparseMask 0xb4e2347) (by decide +kernel) fun h =>
  let h0 := neg h (eq4759 r) rfl
  let h1 := pos h (eq1448 r) rfl
  h1 h0.1

theorem seed16833 (r : Model) : Yes (asgn r) (seeds 16833) :=
  moveClause r 16833 (sparseMask 0x22e22347) (by decide +kernel) fun h =>
  let h0 := neg h (eq4759 r) rfl
  let h1 := pos h (eq4708 r) rfl
  h1 h0.2

theorem seed16834 (r : Model) : Yes (asgn r) (seeds 16834) :=
  moveClause r 16834 (sparseMask 0xb4d22e12348) (by decide +kernel) fun h =>
  let h0 := pos h (eq4759 r) rfl
  let h1 := neg h (eq1448 r) rfl
  let h2 := neg h (eq4708 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16835 (r : Model) : Yes (asgn r) (seeds 16835) :=
  moveClause r 16835 (sparseMask 0x60a2349) (by decide +kernel) fun h =>
  let h0 := neg h (eq4760 r) rfl
  let h1 := pos h (eq774 r) rfl
  h1 h0.1

theorem seed16836 (r : Model) : Yes (asgn r) (seeds 16836) :=
  moveClause r 16836 (sparseMask 0x22e62349) (by decide +kernel) fun h =>
  let h0 := neg h (eq4760 r) rfl
  let h1 := pos h (eq4710 r) rfl
  h1 h0.2

theorem seed16837 (r : Model) : Yes (asgn r) (seeds 16837) :=
  moveClause r 16837 (sparseMask 0x60922e5234a) (by decide +kernel) fun h =>
  let h0 := pos h (eq4760 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq4710 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16838 (r : Model) : Yes (asgn r) (seeds 16838) :=
  moveClause r 16838 (sparseMask 0x610234b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4761 r) rfl
  let h1 := pos h (eq777 r) rfl
  h1 h0.1

theorem seed16839 (r : Model) : Yes (asgn r) (seeds 16839) :=
  moveClause r 16839 (sparseMask 0x22e8234b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4761 r) rfl
  let h1 := pos h (eq4711 r) rfl
  h1 h0.2

theorem seed16840 (r : Model) : Yes (asgn r) (seeds 16840) :=
  moveClause r 16840 (sparseMask 0x60f22e7234c) (by decide +kernel) fun h =>
  let h0 := pos h (eq4761 r) rfl
  let h1 := neg h (eq777 r) rfl
  let h2 := neg h (eq4711 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16841 (r : Model) : Yes (asgn r) (seeds 16841) :=
  moveClause r 16841 (sparseMask 0x616234d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4762 r) rfl
  let h1 := pos h (eq780 r) rfl
  h1 h0.1

theorem seed16842 (r : Model) : Yes (asgn r) (seeds 16842) :=
  moveClause r 16842 (sparseMask 0x22ea234d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4762 r) rfl
  let h1 := pos h (eq4712 r) rfl
  h1 h0.2

theorem seed16843 (r : Model) : Yes (asgn r) (seeds 16843) :=
  moveClause r 16843 (sparseMask 0x61522e9234e) (by decide +kernel) fun h =>
  let h0 := pos h (eq4762 r) rfl
  let h1 := neg h (eq780 r) rfl
  let h2 := neg h (eq4712 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16844 (r : Model) : Yes (asgn r) (seeds 16844) :=
  moveClause r 16844 (sparseMask 0x61c234f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4763 r) rfl
  let h1 := pos h (eq783 r) rfl
  h1 h0.1

theorem seed16845 (r : Model) : Yes (asgn r) (seeds 16845) :=
  moveClause r 16845 (sparseMask 0x22ec234f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4763 r) rfl
  let h1 := pos h (eq4713 r) rfl
  h1 h0.2

theorem seed16846 (r : Model) : Yes (asgn r) (seeds 16846) :=
  moveClause r 16846 (sparseMask 0x61b22eb2350) (by decide +kernel) fun h =>
  let h0 := pos h (eq4763 r) rfl
  let h1 := neg h (eq783 r) rfl
  let h2 := neg h (eq4713 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16847 (r : Model) : Yes (asgn r) (seeds 16847) :=
  moveClause r 16847 (sparseMask 0x6222351) (by decide +kernel) fun h =>
  let h0 := neg h (eq4764 r) rfl
  let h1 := pos h (eq786 r) rfl
  h1 h0.1

theorem seed16848 (r : Model) : Yes (asgn r) (seeds 16848) :=
  moveClause r 16848 (sparseMask 0x22ee2351) (by decide +kernel) fun h =>
  let h0 := neg h (eq4764 r) rfl
  let h1 := pos h (eq4714 r) rfl
  h1 h0.2

theorem seed16849 (r : Model) : Yes (asgn r) (seeds 16849) :=
  moveClause r 16849 (sparseMask 0x62122ed2352) (by decide +kernel) fun h =>
  let h0 := pos h (eq4764 r) rfl
  let h1 := neg h (eq786 r) rfl
  let h2 := neg h (eq4714 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16850 (r : Model) : Yes (asgn r) (seeds 16850) :=
  moveClause r 16850 (sparseMask 0x22e423402342234423462348234a234c234e23502352) (by decide +kernel) fun h =>
  let h0 := pos h (eq4709 r) rfl
  let h1 := pos h (eq4755 r) rfl
  let h2 := pos h (eq4756 r) rfl
  let h3 := pos h (eq4757 r) rfl
  let h4 := pos h (eq4758 r) rfl
  let h5 := pos h (eq4759 r) rfl
  let h6 := pos h (eq4760 r) rfl
  let h7 := pos h (eq4761 r) rfl
  let h8 := pos h (eq4762 r) rfl
  let h9 := pos h (eq4763 r) rfl
  let h10 := pos h (eq4764 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 1 (by decide)).2.2.2.2 5 (by decide) h0
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1 ⟨⟨b.2,b.1⟩,t⟩
    · exact h2 ⟨⟨b.2,b.1⟩,t⟩
    · exact h3 ⟨⟨b.2,b.1⟩,t⟩
    · exact h4 ⟨⟨b.2,b.1⟩,t⟩
    · exact h5 ⟨⟨b.2,b.1⟩,t⟩
    · exact r.q.gir 5 b.1
    · exact h6 ⟨⟨b.2,(swap r 6 5 b.1)⟩,t⟩
    · exact h7 ⟨⟨b.2,(swap r 7 5 b.1)⟩,t⟩
    · exact h8 ⟨⟨b.2,(swap r 8 5 b.1)⟩,t⟩
    · exact h9 ⟨⟨b.2,(swap r 9 5 b.1)⟩,t⟩
    · exact h10 ⟨⟨b.2,(swap r 10 5 b.1)⟩,t⟩

theorem seed16851 (r : Model) : Yes (asgn r) (seeds 16851) :=
  moveClause r 16851 (sparseMask 0x2f22d922e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4709 r) rfl
  let h1 := neg h (eq4704 r) rfl
  let h2 := neg h (eq25 r) rfl
  (r.wit 1 (by decide)).1 5 0 h0 h1 (swap r 0 5 h2)

theorem seed16852 (r : Model) : Yes (asgn r) (seeds 16852) :=
  moveClause r 16852 (sparseMask 0x7122dd22e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4709 r) rfl
  let h1 := neg h (eq4706 r) rfl
  let h2 := neg h (eq58 r) rfl
  (r.wit 1 (by decide)).1 5 2 h0 h1 (swap r 2 5 h2)

theorem seed16853 (r : Model) : Yes (asgn r) (seeds 16853) :=
  moveClause r 16853 (sparseMask 0xab22df22e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4709 r) rfl
  let h1 := neg h (eq4707 r) rfl
  let h2 := neg h (eq87 r) rfl
  (r.wit 1 (by decide)).1 5 3 h0 h1 (swap r 3 5 h2)

theorem seed16854 (r : Model) : Yes (asgn r) (seeds 16854) :=
  moveClause r 16854 (sparseMask 0xe522e122e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4709 r) rfl
  let h1 := neg h (eq4708 r) rfl
  let h2 := neg h (eq116 r) rfl
  (r.wit 1 (by decide)).1 5 4 h0 h1 (swap r 4 5 h2)

theorem seed16855 (r : Model) : Yes (asgn r) (seeds 16855) :=
  moveClause r 16855 (sparseMask 0x1e522e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4710 r) rfl
  let h1 := neg h (eq244 r) rfl
  (r.wit 1 (by decide)).2.2.2.1 6 h0 ⟨(swap r 1 6 h1.2),h1.1⟩

theorem seed16856 (r : Model) : Yes (asgn r) (seeds 16856) :=
  moveClause r 16856 (sparseMask 0x3722e6) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := pos h (eq4710 r) rfl
  h1 ((r.wit 1 (by decide)).2.2.1 6 h0)

theorem seed16857 (r : Model) : Yes (asgn r) (seeds 16857) :=
  moveClause r 16857 (sparseMask 0xbc82353) (by decide +kernel) fun h =>
  let h0 := neg h (eq4765 r) rfl
  let h1 := pos h (eq1509 r) rfl
  h1 h0.1

theorem seed16858 (r : Model) : Yes (asgn r) (seeds 16858) :=
  moveClause r 16858 (sparseMask 0x22da2353) (by decide +kernel) fun h =>
  let h0 := neg h (eq4765 r) rfl
  let h1 := pos h (eq4704 r) rfl
  h1 h0.2

theorem seed16859 (r : Model) : Yes (asgn r) (seeds 16859) :=
  moveClause r 16859 (sparseMask 0xbc722d92354) (by decide +kernel) fun h =>
  let h0 := pos h (eq4765 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq4704 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16860 (r : Model) : Yes (asgn r) (seeds 16860) :=
  moveClause r 16860 (sparseMask 0x22dc2355) (by decide +kernel) fun h =>
  let h0 := neg h (eq4766 r) rfl
  let h1 := pos h (eq4705 r) rfl
  h1 h0.2

theorem seed16861 (r : Model) : Yes (asgn r) (seeds 16861) :=
  moveClause r 16861 (sparseMask 0xa982357) (by decide +kernel) fun h =>
  let h0 := neg h (eq4767 r) rfl
  let h1 := pos h (eq1357 r) rfl
  h1 h0.1

theorem seed16862 (r : Model) : Yes (asgn r) (seeds 16862) :=
  moveClause r 16862 (sparseMask 0x22de2357) (by decide +kernel) fun h =>
  let h0 := neg h (eq4767 r) rfl
  let h1 := pos h (eq4706 r) rfl
  h1 h0.2

theorem seed16863 (r : Model) : Yes (asgn r) (seeds 16863) :=
  moveClause r 16863 (sparseMask 0xa9722dd2358) (by decide +kernel) fun h =>
  let h0 := pos h (eq4767 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq4706 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16864 (r : Model) : Yes (asgn r) (seeds 16864) :=
  moveClause r 16864 (sparseMask 0xafa2359) (by decide +kernel) fun h =>
  let h0 := neg h (eq4768 r) rfl
  let h1 := pos h (eq1406 r) rfl
  h1 h0.1

theorem seed16865 (r : Model) : Yes (asgn r) (seeds 16865) :=
  moveClause r 16865 (sparseMask 0x22e02359) (by decide +kernel) fun h =>
  let h0 := neg h (eq4768 r) rfl
  let h1 := pos h (eq4707 r) rfl
  h1 h0.2

theorem seed16866 (r : Model) : Yes (asgn r) (seeds 16866) :=
  moveClause r 16866 (sparseMask 0xaf922df235a) (by decide +kernel) fun h =>
  let h0 := pos h (eq4768 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq4707 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16867 (r : Model) : Yes (asgn r) (seeds 16867) :=
  moveClause r 16867 (sparseMask 0xb5a235b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4769 r) rfl
  let h1 := pos h (eq1454 r) rfl
  h1 h0.1

theorem seed16868 (r : Model) : Yes (asgn r) (seeds 16868) :=
  moveClause r 16868 (sparseMask 0x22e2235b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4769 r) rfl
  let h1 := pos h (eq4708 r) rfl
  h1 h0.2

theorem seed16869 (r : Model) : Yes (asgn r) (seeds 16869) :=
  moveClause r 16869 (sparseMask 0xb5922e1235c) (by decide +kernel) fun h =>
  let h0 := pos h (eq4769 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq4708 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16870 (r : Model) : Yes (asgn r) (seeds 16870) :=
  moveClause r 16870 (sparseMask 0x6e8235d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4770 r) rfl
  let h1 := pos h (eq885 r) rfl
  h1 h0.1

theorem seed16871 (r : Model) : Yes (asgn r) (seeds 16871) :=
  moveClause r 16871 (sparseMask 0x22e4235d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4770 r) rfl
  let h1 := pos h (eq4709 r) rfl
  h1 h0.2

theorem seed16872 (r : Model) : Yes (asgn r) (seeds 16872) :=
  moveClause r 16872 (sparseMask 0x6e722e3235e) (by decide +kernel) fun h =>
  let h0 := pos h (eq4770 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq4709 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16873 (r : Model) : Yes (asgn r) (seeds 16873) :=
  moveClause r 16873 (sparseMask 0x6ee235f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4771 r) rfl
  let h1 := pos h (eq888 r) rfl
  h1 h0.1

theorem seed16874 (r : Model) : Yes (asgn r) (seeds 16874) :=
  moveClause r 16874 (sparseMask 0x22e8235f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4771 r) rfl
  let h1 := pos h (eq4711 r) rfl
  h1 h0.2

theorem seed16875 (r : Model) : Yes (asgn r) (seeds 16875) :=
  moveClause r 16875 (sparseMask 0x6ed22e72360) (by decide +kernel) fun h =>
  let h0 := pos h (eq4771 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq4711 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16876 (r : Model) : Yes (asgn r) (seeds 16876) :=
  moveClause r 16876 (sparseMask 0x6f42361) (by decide +kernel) fun h =>
  let h0 := neg h (eq4772 r) rfl
  let h1 := pos h (eq891 r) rfl
  h1 h0.1

theorem seed16877 (r : Model) : Yes (asgn r) (seeds 16877) :=
  moveClause r 16877 (sparseMask 0x22ea2361) (by decide +kernel) fun h =>
  let h0 := neg h (eq4772 r) rfl
  let h1 := pos h (eq4712 r) rfl
  h1 h0.2

theorem seed16878 (r : Model) : Yes (asgn r) (seeds 16878) :=
  moveClause r 16878 (sparseMask 0x6f322e92362) (by decide +kernel) fun h =>
  let h0 := pos h (eq4772 r) rfl
  let h1 := neg h (eq891 r) rfl
  let h2 := neg h (eq4712 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16879 (r : Model) : Yes (asgn r) (seeds 16879) :=
  moveClause r 16879 (sparseMask 0x6fa2363) (by decide +kernel) fun h =>
  let h0 := neg h (eq4773 r) rfl
  let h1 := pos h (eq894 r) rfl
  h1 h0.1

theorem seed16880 (r : Model) : Yes (asgn r) (seeds 16880) :=
  moveClause r 16880 (sparseMask 0x22ec2363) (by decide +kernel) fun h =>
  let h0 := neg h (eq4773 r) rfl
  let h1 := pos h (eq4713 r) rfl
  h1 h0.2

theorem seed16881 (r : Model) : Yes (asgn r) (seeds 16881) :=
  moveClause r 16881 (sparseMask 0x6f922eb2364) (by decide +kernel) fun h =>
  let h0 := pos h (eq4773 r) rfl
  let h1 := neg h (eq894 r) rfl
  let h2 := neg h (eq4713 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16882 (r : Model) : Yes (asgn r) (seeds 16882) :=
  moveClause r 16882 (sparseMask 0x7002365) (by decide +kernel) fun h =>
  let h0 := neg h (eq4774 r) rfl
  let h1 := pos h (eq897 r) rfl
  h1 h0.1

theorem seed16883 (r : Model) : Yes (asgn r) (seeds 16883) :=
  moveClause r 16883 (sparseMask 0x22ee2365) (by decide +kernel) fun h =>
  let h0 := neg h (eq4774 r) rfl
  let h1 := pos h (eq4714 r) rfl
  h1 h0.2

theorem seed16884 (r : Model) : Yes (asgn r) (seeds 16884) :=
  moveClause r 16884 (sparseMask 0x6ff22ed2366) (by decide +kernel) fun h =>
  let h0 := pos h (eq4774 r) rfl
  let h1 := neg h (eq897 r) rfl
  let h2 := neg h (eq4714 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16885 (r : Model) : Yes (asgn r) (seeds 16885) :=
  moveClause r 16885 (sparseMask 0x22e6235423562358235a235c235e2360236223642366) (by decide +kernel) fun h =>
  let h0 := pos h (eq4710 r) rfl
  let h1 := pos h (eq4765 r) rfl
  let h2 := pos h (eq4766 r) rfl
  let h3 := pos h (eq4767 r) rfl
  let h4 := pos h (eq4768 r) rfl
  let h5 := pos h (eq4769 r) rfl
  let h6 := pos h (eq4770 r) rfl
  let h7 := pos h (eq4771 r) rfl
  let h8 := pos h (eq4772 r) rfl
  let h9 := pos h (eq4773 r) rfl
  let h10 := pos h (eq4774 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 1 (by decide)).2.2.2.2 6 (by decide) h0
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1 ⟨⟨b.2,b.1⟩,t⟩
    · exact h2 ⟨⟨b.2,b.1⟩,t⟩
    · exact h3 ⟨⟨b.2,b.1⟩,t⟩
    · exact h4 ⟨⟨b.2,b.1⟩,t⟩
    · exact h5 ⟨⟨b.2,b.1⟩,t⟩
    · exact h6 ⟨⟨b.2,b.1⟩,t⟩
    · exact r.q.gir 6 b.1
    · exact h7 ⟨⟨b.2,(swap r 7 6 b.1)⟩,t⟩
    · exact h8 ⟨⟨b.2,(swap r 8 6 b.1)⟩,t⟩
    · exact h9 ⟨⟨b.2,(swap r 9 6 b.1)⟩,t⟩
    · exact h10 ⟨⟨b.2,(swap r 10 6 b.1)⟩,t⟩

theorem seed16886 (r : Model) : Yes (asgn r) (seeds 16886) :=
  moveClause r 16886 (sparseMask 0x3922d922e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4710 r) rfl
  let h1 := neg h (eq4704 r) rfl
  let h2 := neg h (eq30 r) rfl
  (r.wit 1 (by decide)).1 6 0 h0 h1 (swap r 0 6 h2)

theorem seed16887 (r : Model) : Yes (asgn r) (seeds 16887) :=
  moveClause r 16887 (sparseMask 0x7522dd22e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4710 r) rfl
  let h1 := neg h (eq4706 r) rfl
  let h2 := neg h (eq60 r) rfl
  (r.wit 1 (by decide)).1 6 2 h0 h1 (swap r 2 6 h2)

theorem seed16888 (r : Model) : Yes (asgn r) (seeds 16888) :=
  moveClause r 16888 (sparseMask 0xaf22df22e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4710 r) rfl
  let h1 := neg h (eq4707 r) rfl
  let h2 := neg h (eq89 r) rfl
  (r.wit 1 (by decide)).1 6 3 h0 h1 (swap r 3 6 h2)

theorem seed16889 (r : Model) : Yes (asgn r) (seeds 16889) :=
  moveClause r 16889 (sparseMask 0xe922e122e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4710 r) rfl
  let h1 := neg h (eq4708 r) rfl
  let h2 := neg h (eq118 r) rfl
  (r.wit 1 (by decide)).1 6 4 h0 h1 (swap r 4 6 h2)

theorem seed16890 (r : Model) : Yes (asgn r) (seeds 16890) :=
  moveClause r 16890 (sparseMask 0x11b22e322e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4710 r) rfl
  let h1 := neg h (eq4709 r) rfl
  let h2 := neg h (eq143 r) rfl
  (r.wit 1 (by decide)).1 6 5 h0 h1 (swap r 5 6 h2)

theorem seed16891 (r : Model) : Yes (asgn r) (seeds 16891) :=
  moveClause r 16891 (sparseMask 0x1eb22e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4711 r) rfl
  let h1 := neg h (eq247 r) rfl
  (r.wit 1 (by decide)).2.2.2.1 7 h0 ⟨(swap r 1 7 h1.2),h1.1⟩

theorem seed16892 (r : Model) : Yes (asgn r) (seeds 16892) :=
  moveClause r 16892 (sparseMask 0x4122e8) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := pos h (eq4711 r) rfl
  h1 ((r.wit 1 (by decide)).2.2.1 7 h0)

theorem seed16893 (r : Model) : Yes (asgn r) (seeds 16893) :=
  moveClause r 16893 (sparseMask 0xc0c2367) (by decide +kernel) fun h =>
  let h0 := neg h (eq4775 r) rfl
  let h1 := pos h (eq1543 r) rfl
  h1 h0.1

theorem seed16894 (r : Model) : Yes (asgn r) (seeds 16894) :=
  moveClause r 16894 (sparseMask 0x22da2367) (by decide +kernel) fun h =>
  let h0 := neg h (eq4775 r) rfl
  let h1 := pos h (eq4704 r) rfl
  h1 h0.2

theorem seed16895 (r : Model) : Yes (asgn r) (seeds 16895) :=
  moveClause r 16895 (sparseMask 0xc0b22d92368) (by decide +kernel) fun h =>
  let h0 := pos h (eq4775 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq4704 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16896 (r : Model) : Yes (asgn r) (seeds 16896) :=
  moveClause r 16896 (sparseMask 0x22dc2369) (by decide +kernel) fun h =>
  let h0 := neg h (eq4776 r) rfl
  let h1 := pos h (eq4705 r) rfl
  h1 h0.2

theorem seed16897 (r : Model) : Yes (asgn r) (seeds 16897) :=
  moveClause r 16897 (sparseMask 0xaa2236b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4777 r) rfl
  let h1 := pos h (eq1362 r) rfl
  h1 h0.1

theorem seed16898 (r : Model) : Yes (asgn r) (seeds 16898) :=
  moveClause r 16898 (sparseMask 0x22de236b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4777 r) rfl
  let h1 := pos h (eq4706 r) rfl
  h1 h0.2

theorem seed16899 (r : Model) : Yes (asgn r) (seeds 16899) :=
  moveClause r 16899 (sparseMask 0xaa122dd236c) (by decide +kernel) fun h =>
  let h0 := pos h (eq4777 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq4706 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16900 (r : Model) : Yes (asgn r) (seeds 16900) :=
  moveClause r 16900 (sparseMask 0xb04236d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4778 r) rfl
  let h1 := pos h (eq1411 r) rfl
  h1 h0.1

theorem seed16901 (r : Model) : Yes (asgn r) (seeds 16901) :=
  moveClause r 16901 (sparseMask 0x22e0236d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4778 r) rfl
  let h1 := pos h (eq4707 r) rfl
  h1 h0.2

theorem seed16902 (r : Model) : Yes (asgn r) (seeds 16902) :=
  moveClause r 16902 (sparseMask 0xb0322df236e) (by decide +kernel) fun h =>
  let h0 := pos h (eq4778 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq4707 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16903 (r : Model) : Yes (asgn r) (seeds 16903) :=
  moveClause r 16903 (sparseMask 0xb64236f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4779 r) rfl
  let h1 := pos h (eq1459 r) rfl
  h1 h0.1

theorem seed16904 (r : Model) : Yes (asgn r) (seeds 16904) :=
  moveClause r 16904 (sparseMask 0x22e2236f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4779 r) rfl
  let h1 := pos h (eq4708 r) rfl
  h1 h0.2

theorem seed16905 (r : Model) : Yes (asgn r) (seeds 16905) :=
  moveClause r 16905 (sparseMask 0xb6322e12370) (by decide +kernel) fun h =>
  let h0 := pos h (eq4779 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq4708 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16906 (r : Model) : Yes (asgn r) (seeds 16906) :=
  moveClause r 16906 (sparseMask 0x7b22371) (by decide +kernel) fun h =>
  let h0 := neg h (eq4780 r) rfl
  let h1 := pos h (eq986 r) rfl
  h1 h0.1

theorem seed16907 (r : Model) : Yes (asgn r) (seeds 16907) :=
  moveClause r 16907 (sparseMask 0x22e42371) (by decide +kernel) fun h =>
  let h0 := neg h (eq4780 r) rfl
  let h1 := pos h (eq4709 r) rfl
  h1 h0.2

theorem seed16908 (r : Model) : Yes (asgn r) (seeds 16908) :=
  moveClause r 16908 (sparseMask 0x7b122e32372) (by decide +kernel) fun h =>
  let h0 := pos h (eq4780 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq4709 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16909 (r : Model) : Yes (asgn r) (seeds 16909) :=
  moveClause r 16909 (sparseMask 0x7b62373) (by decide +kernel) fun h =>
  let h0 := neg h (eq4781 r) rfl
  let h1 := pos h (eq988 r) rfl
  h1 h0.1

theorem seed16910 (r : Model) : Yes (asgn r) (seeds 16910) :=
  moveClause r 16910 (sparseMask 0x22e62373) (by decide +kernel) fun h =>
  let h0 := neg h (eq4781 r) rfl
  let h1 := pos h (eq4710 r) rfl
  h1 h0.2

theorem seed16911 (r : Model) : Yes (asgn r) (seeds 16911) :=
  moveClause r 16911 (sparseMask 0x7b522e52374) (by decide +kernel) fun h =>
  let h0 := pos h (eq4781 r) rfl
  let h1 := neg h (eq988 r) rfl
  let h2 := neg h (eq4710 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16912 (r : Model) : Yes (asgn r) (seeds 16912) :=
  moveClause r 16912 (sparseMask 0x7bc2375) (by decide +kernel) fun h =>
  let h0 := neg h (eq4782 r) rfl
  let h1 := pos h (eq991 r) rfl
  h1 h0.1

theorem seed16913 (r : Model) : Yes (asgn r) (seeds 16913) :=
  moveClause r 16913 (sparseMask 0x22ea2375) (by decide +kernel) fun h =>
  let h0 := neg h (eq4782 r) rfl
  let h1 := pos h (eq4712 r) rfl
  h1 h0.2

theorem seed16914 (r : Model) : Yes (asgn r) (seeds 16914) :=
  moveClause r 16914 (sparseMask 0x7bb22e92376) (by decide +kernel) fun h =>
  let h0 := pos h (eq4782 r) rfl
  let h1 := neg h (eq991 r) rfl
  let h2 := neg h (eq4712 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16915 (r : Model) : Yes (asgn r) (seeds 16915) :=
  moveClause r 16915 (sparseMask 0x7c22377) (by decide +kernel) fun h =>
  let h0 := neg h (eq4783 r) rfl
  let h1 := pos h (eq994 r) rfl
  h1 h0.1

theorem seed16916 (r : Model) : Yes (asgn r) (seeds 16916) :=
  moveClause r 16916 (sparseMask 0x22ec2377) (by decide +kernel) fun h =>
  let h0 := neg h (eq4783 r) rfl
  let h1 := pos h (eq4713 r) rfl
  h1 h0.2

theorem seed16917 (r : Model) : Yes (asgn r) (seeds 16917) :=
  moveClause r 16917 (sparseMask 0x7c122eb2378) (by decide +kernel) fun h =>
  let h0 := pos h (eq4783 r) rfl
  let h1 := neg h (eq994 r) rfl
  let h2 := neg h (eq4713 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16918 (r : Model) : Yes (asgn r) (seeds 16918) :=
  moveClause r 16918 (sparseMask 0x7c82379) (by decide +kernel) fun h =>
  let h0 := neg h (eq4784 r) rfl
  let h1 := pos h (eq997 r) rfl
  h1 h0.1

theorem seed16919 (r : Model) : Yes (asgn r) (seeds 16919) :=
  moveClause r 16919 (sparseMask 0x22ee2379) (by decide +kernel) fun h =>
  let h0 := neg h (eq4784 r) rfl
  let h1 := pos h (eq4714 r) rfl
  h1 h0.2

end ElevenFiveSAT
