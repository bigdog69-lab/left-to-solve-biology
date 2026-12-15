import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed16920 (r : Model) : Yes (asgn r) (seeds 16920) :=
  moveClause r 16920 (sparseMask 0x7c722ed237a) (by decide +kernel) fun h =>
  let h0 := pos h (eq4784 r) rfl
  let h1 := neg h (eq997 r) rfl
  let h2 := neg h (eq4714 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16921 (r : Model) : Yes (asgn r) (seeds 16921) :=
  moveClause r 16921 (sparseMask 0x22e82368236a236c236e23702372237423762378237a) (by decide +kernel) fun h =>
  let h0 := pos h (eq4711 r) rfl
  let h1 := pos h (eq4775 r) rfl
  let h2 := pos h (eq4776 r) rfl
  let h3 := pos h (eq4777 r) rfl
  let h4 := pos h (eq4778 r) rfl
  let h5 := pos h (eq4779 r) rfl
  let h6 := pos h (eq4780 r) rfl
  let h7 := pos h (eq4781 r) rfl
  let h8 := pos h (eq4782 r) rfl
  let h9 := pos h (eq4783 r) rfl
  let h10 := pos h (eq4784 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 1 (by decide)).2.2.2.2 7 (by decide) h0
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1 ⟨⟨b.2,b.1⟩,t⟩
    · exact h2 ⟨⟨b.2,b.1⟩,t⟩
    · exact h3 ⟨⟨b.2,b.1⟩,t⟩
    · exact h4 ⟨⟨b.2,b.1⟩,t⟩
    · exact h5 ⟨⟨b.2,b.1⟩,t⟩
    · exact h6 ⟨⟨b.2,b.1⟩,t⟩
    · exact h7 ⟨⟨b.2,b.1⟩,t⟩
    · exact r.q.gir 7 b.1
    · exact h8 ⟨⟨b.2,(swap r 8 7 b.1)⟩,t⟩
    · exact h9 ⟨⟨b.2,(swap r 9 7 b.1)⟩,t⟩
    · exact h10 ⟨⟨b.2,(swap r 10 7 b.1)⟩,t⟩

theorem seed16922 (r : Model) : Yes (asgn r) (seeds 16922) :=
  moveClause r 16922 (sparseMask 0x4322d922e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4711 r) rfl
  let h1 := neg h (eq4704 r) rfl
  let h2 := neg h (eq35 r) rfl
  (r.wit 1 (by decide)).1 7 0 h0 h1 (swap r 0 7 h2)

theorem seed16923 (r : Model) : Yes (asgn r) (seeds 16923) :=
  moveClause r 16923 (sparseMask 0x7922dd22e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4711 r) rfl
  let h1 := neg h (eq4706 r) rfl
  let h2 := neg h (eq62 r) rfl
  (r.wit 1 (by decide)).1 7 2 h0 h1 (swap r 2 7 h2)

theorem seed16924 (r : Model) : Yes (asgn r) (seeds 16924) :=
  moveClause r 16924 (sparseMask 0xb322df22e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4711 r) rfl
  let h1 := neg h (eq4707 r) rfl
  let h2 := neg h (eq91 r) rfl
  (r.wit 1 (by decide)).1 7 3 h0 h1 (swap r 3 7 h2)

theorem seed16925 (r : Model) : Yes (asgn r) (seeds 16925) :=
  moveClause r 16925 (sparseMask 0xed22e122e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4711 r) rfl
  let h1 := neg h (eq4708 r) rfl
  let h2 := neg h (eq120 r) rfl
  (r.wit 1 (by decide)).1 7 4 h0 h1 (swap r 4 7 h2)

theorem seed16926 (r : Model) : Yes (asgn r) (seeds 16926) :=
  moveClause r 16926 (sparseMask 0x11f22e322e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4711 r) rfl
  let h1 := neg h (eq4709 r) rfl
  let h2 := neg h (eq145 r) rfl
  (r.wit 1 (by decide)).1 7 5 h0 h1 (swap r 5 7 h2)

theorem seed16927 (r : Model) : Yes (asgn r) (seeds 16927) :=
  moveClause r 16927 (sparseMask 0x14b22e522e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4711 r) rfl
  let h1 := neg h (eq4710 r) rfl
  let h2 := neg h (eq167 r) rfl
  (r.wit 1 (by decide)).1 7 6 h0 h1 (swap r 6 7 h2)

theorem seed16928 (r : Model) : Yes (asgn r) (seeds 16928) :=
  moveClause r 16928 (sparseMask 0x1f122e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4712 r) rfl
  let h1 := neg h (eq250 r) rfl
  (r.wit 1 (by decide)).2.2.2.1 8 h0 ⟨(swap r 1 8 h1.2),h1.1⟩

theorem seed16929 (r : Model) : Yes (asgn r) (seeds 16929) :=
  moveClause r 16929 (sparseMask 0x4b22ea) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := pos h (eq4712 r) rfl
  h1 ((r.wit 1 (by decide)).2.2.1 8 h0)

theorem seed16930 (r : Model) : Yes (asgn r) (seeds 16930) :=
  moveClause r 16930 (sparseMask 0xc4e237b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4785 r) rfl
  let h1 := pos h (eq1576 r) rfl
  h1 h0.1

theorem seed16931 (r : Model) : Yes (asgn r) (seeds 16931) :=
  moveClause r 16931 (sparseMask 0x22da237b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4785 r) rfl
  let h1 := pos h (eq4704 r) rfl
  h1 h0.2

theorem seed16932 (r : Model) : Yes (asgn r) (seeds 16932) :=
  moveClause r 16932 (sparseMask 0xc4d22d9237c) (by decide +kernel) fun h =>
  let h0 := pos h (eq4785 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq4704 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16933 (r : Model) : Yes (asgn r) (seeds 16933) :=
  moveClause r 16933 (sparseMask 0x22dc237d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4786 r) rfl
  let h1 := pos h (eq4705 r) rfl
  h1 h0.2

theorem seed16934 (r : Model) : Yes (asgn r) (seeds 16934) :=
  moveClause r 16934 (sparseMask 0xaaa237f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4787 r) rfl
  let h1 := pos h (eq1366 r) rfl
  h1 h0.1

theorem seed16935 (r : Model) : Yes (asgn r) (seeds 16935) :=
  moveClause r 16935 (sparseMask 0x22de237f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4787 r) rfl
  let h1 := pos h (eq4706 r) rfl
  h1 h0.2

theorem seed16936 (r : Model) : Yes (asgn r) (seeds 16936) :=
  moveClause r 16936 (sparseMask 0xaa922dd2380) (by decide +kernel) fun h =>
  let h0 := pos h (eq4787 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq4706 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16937 (r : Model) : Yes (asgn r) (seeds 16937) :=
  moveClause r 16937 (sparseMask 0xb0c2381) (by decide +kernel) fun h =>
  let h0 := neg h (eq4788 r) rfl
  let h1 := pos h (eq1415 r) rfl
  h1 h0.1

theorem seed16938 (r : Model) : Yes (asgn r) (seeds 16938) :=
  moveClause r 16938 (sparseMask 0x22e02381) (by decide +kernel) fun h =>
  let h0 := neg h (eq4788 r) rfl
  let h1 := pos h (eq4707 r) rfl
  h1 h0.2

theorem seed16939 (r : Model) : Yes (asgn r) (seeds 16939) :=
  moveClause r 16939 (sparseMask 0xb0b22df2382) (by decide +kernel) fun h =>
  let h0 := pos h (eq4788 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq4707 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16940 (r : Model) : Yes (asgn r) (seeds 16940) :=
  moveClause r 16940 (sparseMask 0xb6c2383) (by decide +kernel) fun h =>
  let h0 := neg h (eq4789 r) rfl
  let h1 := pos h (eq1463 r) rfl
  h1 h0.1

theorem seed16941 (r : Model) : Yes (asgn r) (seeds 16941) :=
  moveClause r 16941 (sparseMask 0x22e22383) (by decide +kernel) fun h =>
  let h0 := neg h (eq4789 r) rfl
  let h1 := pos h (eq4708 r) rfl
  h1 h0.2

theorem seed16942 (r : Model) : Yes (asgn r) (seeds 16942) :=
  moveClause r 16942 (sparseMask 0xb6b22e12384) (by decide +kernel) fun h =>
  let h0 := pos h (eq4789 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq4708 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16943 (r : Model) : Yes (asgn r) (seeds 16943) :=
  moveClause r 16943 (sparseMask 0x8662385) (by decide +kernel) fun h =>
  let h0 := neg h (eq4790 r) rfl
  let h1 := pos h (eq1076 r) rfl
  h1 h0.1

theorem seed16944 (r : Model) : Yes (asgn r) (seeds 16944) :=
  moveClause r 16944 (sparseMask 0x22e42385) (by decide +kernel) fun h =>
  let h0 := neg h (eq4790 r) rfl
  let h1 := pos h (eq4709 r) rfl
  h1 h0.2

theorem seed16945 (r : Model) : Yes (asgn r) (seeds 16945) :=
  moveClause r 16945 (sparseMask 0x86522e32386) (by decide +kernel) fun h =>
  let h0 := pos h (eq4790 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq4709 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16946 (r : Model) : Yes (asgn r) (seeds 16946) :=
  moveClause r 16946 (sparseMask 0x86a2387) (by decide +kernel) fun h =>
  let h0 := neg h (eq4791 r) rfl
  let h1 := pos h (eq1078 r) rfl
  h1 h0.1

theorem seed16947 (r : Model) : Yes (asgn r) (seeds 16947) :=
  moveClause r 16947 (sparseMask 0x22e62387) (by decide +kernel) fun h =>
  let h0 := neg h (eq4791 r) rfl
  let h1 := pos h (eq4710 r) rfl
  h1 h0.2

theorem seed16948 (r : Model) : Yes (asgn r) (seeds 16948) :=
  moveClause r 16948 (sparseMask 0x86922e52388) (by decide +kernel) fun h =>
  let h0 := pos h (eq4791 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq4710 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16949 (r : Model) : Yes (asgn r) (seeds 16949) :=
  moveClause r 16949 (sparseMask 0x86e2389) (by decide +kernel) fun h =>
  let h0 := neg h (eq4792 r) rfl
  let h1 := pos h (eq1080 r) rfl
  h1 h0.1

theorem seed16950 (r : Model) : Yes (asgn r) (seeds 16950) :=
  moveClause r 16950 (sparseMask 0x22e82389) (by decide +kernel) fun h =>
  let h0 := neg h (eq4792 r) rfl
  let h1 := pos h (eq4711 r) rfl
  h1 h0.2

theorem seed16951 (r : Model) : Yes (asgn r) (seeds 16951) :=
  moveClause r 16951 (sparseMask 0x86d22e7238a) (by decide +kernel) fun h =>
  let h0 := pos h (eq4792 r) rfl
  let h1 := neg h (eq1080 r) rfl
  let h2 := neg h (eq4711 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16952 (r : Model) : Yes (asgn r) (seeds 16952) :=
  moveClause r 16952 (sparseMask 0x874238b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4793 r) rfl
  let h1 := pos h (eq1083 r) rfl
  h1 h0.1

theorem seed16953 (r : Model) : Yes (asgn r) (seeds 16953) :=
  moveClause r 16953 (sparseMask 0x22ec238b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4793 r) rfl
  let h1 := pos h (eq4713 r) rfl
  h1 h0.2

theorem seed16954 (r : Model) : Yes (asgn r) (seeds 16954) :=
  moveClause r 16954 (sparseMask 0x87322eb238c) (by decide +kernel) fun h =>
  let h0 := pos h (eq4793 r) rfl
  let h1 := neg h (eq1083 r) rfl
  let h2 := neg h (eq4713 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16955 (r : Model) : Yes (asgn r) (seeds 16955) :=
  moveClause r 16955 (sparseMask 0x87a238d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4794 r) rfl
  let h1 := pos h (eq1086 r) rfl
  h1 h0.1

theorem seed16956 (r : Model) : Yes (asgn r) (seeds 16956) :=
  moveClause r 16956 (sparseMask 0x22ee238d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4794 r) rfl
  let h1 := pos h (eq4714 r) rfl
  h1 h0.2

theorem seed16957 (r : Model) : Yes (asgn r) (seeds 16957) :=
  moveClause r 16957 (sparseMask 0x87922ed238e) (by decide +kernel) fun h =>
  let h0 := pos h (eq4794 r) rfl
  let h1 := neg h (eq1086 r) rfl
  let h2 := neg h (eq4714 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16958 (r : Model) : Yes (asgn r) (seeds 16958) :=
  moveClause r 16958 (sparseMask 0x22ea237c237e23802382238423862388238a238c238e) (by decide +kernel) fun h =>
  let h0 := pos h (eq4712 r) rfl
  let h1 := pos h (eq4785 r) rfl
  let h2 := pos h (eq4786 r) rfl
  let h3 := pos h (eq4787 r) rfl
  let h4 := pos h (eq4788 r) rfl
  let h5 := pos h (eq4789 r) rfl
  let h6 := pos h (eq4790 r) rfl
  let h7 := pos h (eq4791 r) rfl
  let h8 := pos h (eq4792 r) rfl
  let h9 := pos h (eq4793 r) rfl
  let h10 := pos h (eq4794 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 1 (by decide)).2.2.2.2 8 (by decide) h0
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1 ⟨⟨b.2,b.1⟩,t⟩
    · exact h2 ⟨⟨b.2,b.1⟩,t⟩
    · exact h3 ⟨⟨b.2,b.1⟩,t⟩
    · exact h4 ⟨⟨b.2,b.1⟩,t⟩
    · exact h5 ⟨⟨b.2,b.1⟩,t⟩
    · exact h6 ⟨⟨b.2,b.1⟩,t⟩
    · exact h7 ⟨⟨b.2,b.1⟩,t⟩
    · exact h8 ⟨⟨b.2,b.1⟩,t⟩
    · exact r.q.gir 8 b.1
    · exact h9 ⟨⟨b.2,(swap r 9 8 b.1)⟩,t⟩
    · exact h10 ⟨⟨b.2,(swap r 10 8 b.1)⟩,t⟩

theorem seed16959 (r : Model) : Yes (asgn r) (seeds 16959) :=
  moveClause r 16959 (sparseMask 0x4d22d922e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4712 r) rfl
  let h1 := neg h (eq4704 r) rfl
  let h2 := neg h (eq40 r) rfl
  (r.wit 1 (by decide)).1 8 0 h0 h1 (swap r 0 8 h2)

theorem seed16960 (r : Model) : Yes (asgn r) (seeds 16960) :=
  moveClause r 16960 (sparseMask 0x7d22dd22e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4712 r) rfl
  let h1 := neg h (eq4706 r) rfl
  let h2 := neg h (eq64 r) rfl
  (r.wit 1 (by decide)).1 8 2 h0 h1 (swap r 2 8 h2)

theorem seed16961 (r : Model) : Yes (asgn r) (seeds 16961) :=
  moveClause r 16961 (sparseMask 0xb722df22e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4712 r) rfl
  let h1 := neg h (eq4707 r) rfl
  let h2 := neg h (eq93 r) rfl
  (r.wit 1 (by decide)).1 8 3 h0 h1 (swap r 3 8 h2)

theorem seed16962 (r : Model) : Yes (asgn r) (seeds 16962) :=
  moveClause r 16962 (sparseMask 0xf122e122e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4712 r) rfl
  let h1 := neg h (eq4708 r) rfl
  let h2 := neg h (eq122 r) rfl
  (r.wit 1 (by decide)).1 8 4 h0 h1 (swap r 4 8 h2)

theorem seed16963 (r : Model) : Yes (asgn r) (seeds 16963) :=
  moveClause r 16963 (sparseMask 0x12322e322e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4712 r) rfl
  let h1 := neg h (eq4709 r) rfl
  let h2 := neg h (eq147 r) rfl
  (r.wit 1 (by decide)).1 8 5 h0 h1 (swap r 5 8 h2)

theorem seed16964 (r : Model) : Yes (asgn r) (seeds 16964) :=
  moveClause r 16964 (sparseMask 0x14f22e522e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4712 r) rfl
  let h1 := neg h (eq4710 r) rfl
  let h2 := neg h (eq169 r) rfl
  (r.wit 1 (by decide)).1 8 6 h0 h1 (swap r 6 8 h2)

theorem seed16965 (r : Model) : Yes (asgn r) (seeds 16965) :=
  moveClause r 16965 (sparseMask 0x17522e722e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4712 r) rfl
  let h1 := neg h (eq4711 r) rfl
  let h2 := neg h (eq188 r) rfl
  (r.wit 1 (by decide)).1 8 7 h0 h1 (swap r 7 8 h2)

theorem seed16966 (r : Model) : Yes (asgn r) (seeds 16966) :=
  moveClause r 16966 (sparseMask 0x1f722eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4713 r) rfl
  let h1 := neg h (eq253 r) rfl
  (r.wit 1 (by decide)).2.2.2.1 9 h0 ⟨(swap r 1 9 h1.2),h1.1⟩

theorem seed16967 (r : Model) : Yes (asgn r) (seeds 16967) :=
  moveClause r 16967 (sparseMask 0x5522ec) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := pos h (eq4713 r) rfl
  h1 ((r.wit 1 (by decide)).2.2.1 9 h0)

theorem seed16968 (r : Model) : Yes (asgn r) (seeds 16968) :=
  moveClause r 16968 (sparseMask 0xc8e238f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4795 r) rfl
  let h1 := pos h (eq1608 r) rfl
  h1 h0.1

theorem seed16969 (r : Model) : Yes (asgn r) (seeds 16969) :=
  moveClause r 16969 (sparseMask 0x22da238f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4795 r) rfl
  let h1 := pos h (eq4704 r) rfl
  h1 h0.2

theorem seed16970 (r : Model) : Yes (asgn r) (seeds 16970) :=
  moveClause r 16970 (sparseMask 0xc8d22d92390) (by decide +kernel) fun h =>
  let h0 := pos h (eq4795 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq4704 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16971 (r : Model) : Yes (asgn r) (seeds 16971) :=
  moveClause r 16971 (sparseMask 0x22dc2391) (by decide +kernel) fun h =>
  let h0 := neg h (eq4796 r) rfl
  let h1 := pos h (eq4705 r) rfl
  h1 h0.2

theorem seed16972 (r : Model) : Yes (asgn r) (seeds 16972) :=
  moveClause r 16972 (sparseMask 0xab02393) (by decide +kernel) fun h =>
  let h0 := neg h (eq4797 r) rfl
  let h1 := pos h (eq1369 r) rfl
  h1 h0.1

theorem seed16973 (r : Model) : Yes (asgn r) (seeds 16973) :=
  moveClause r 16973 (sparseMask 0x22de2393) (by decide +kernel) fun h =>
  let h0 := neg h (eq4797 r) rfl
  let h1 := pos h (eq4706 r) rfl
  h1 h0.2

theorem seed16974 (r : Model) : Yes (asgn r) (seeds 16974) :=
  moveClause r 16974 (sparseMask 0xaaf22dd2394) (by decide +kernel) fun h =>
  let h0 := pos h (eq4797 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq4706 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16975 (r : Model) : Yes (asgn r) (seeds 16975) :=
  moveClause r 16975 (sparseMask 0xb122395) (by decide +kernel) fun h =>
  let h0 := neg h (eq4798 r) rfl
  let h1 := pos h (eq1418 r) rfl
  h1 h0.1

theorem seed16976 (r : Model) : Yes (asgn r) (seeds 16976) :=
  moveClause r 16976 (sparseMask 0x22e02395) (by decide +kernel) fun h =>
  let h0 := neg h (eq4798 r) rfl
  let h1 := pos h (eq4707 r) rfl
  h1 h0.2

theorem seed16977 (r : Model) : Yes (asgn r) (seeds 16977) :=
  moveClause r 16977 (sparseMask 0xb1122df2396) (by decide +kernel) fun h =>
  let h0 := pos h (eq4798 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq4707 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16978 (r : Model) : Yes (asgn r) (seeds 16978) :=
  moveClause r 16978 (sparseMask 0xb722397) (by decide +kernel) fun h =>
  let h0 := neg h (eq4799 r) rfl
  let h1 := pos h (eq1466 r) rfl
  h1 h0.1

theorem seed16979 (r : Model) : Yes (asgn r) (seeds 16979) :=
  moveClause r 16979 (sparseMask 0x22e22397) (by decide +kernel) fun h =>
  let h0 := neg h (eq4799 r) rfl
  let h1 := pos h (eq4708 r) rfl
  h1 h0.2

theorem seed16980 (r : Model) : Yes (asgn r) (seeds 16980) :=
  moveClause r 16980 (sparseMask 0xb7122e12398) (by decide +kernel) fun h =>
  let h0 := pos h (eq4799 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq4708 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16981 (r : Model) : Yes (asgn r) (seeds 16981) :=
  moveClause r 16981 (sparseMask 0x8fe2399) (by decide +kernel) fun h =>
  let h0 := neg h (eq4800 r) rfl
  let h1 := pos h (eq1152 r) rfl
  h1 h0.1

theorem seed16982 (r : Model) : Yes (asgn r) (seeds 16982) :=
  moveClause r 16982 (sparseMask 0x22e42399) (by decide +kernel) fun h =>
  let h0 := neg h (eq4800 r) rfl
  let h1 := pos h (eq4709 r) rfl
  h1 h0.2

theorem seed16983 (r : Model) : Yes (asgn r) (seeds 16983) :=
  moveClause r 16983 (sparseMask 0x8fd22e3239a) (by decide +kernel) fun h =>
  let h0 := pos h (eq4800 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq4709 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16984 (r : Model) : Yes (asgn r) (seeds 16984) :=
  moveClause r 16984 (sparseMask 0x902239b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4801 r) rfl
  let h1 := pos h (eq1154 r) rfl
  h1 h0.1

theorem seed16985 (r : Model) : Yes (asgn r) (seeds 16985) :=
  moveClause r 16985 (sparseMask 0x22e6239b) (by decide +kernel) fun h =>
  let h0 := neg h (eq4801 r) rfl
  let h1 := pos h (eq4710 r) rfl
  h1 h0.2

theorem seed16986 (r : Model) : Yes (asgn r) (seeds 16986) :=
  moveClause r 16986 (sparseMask 0x90122e5239c) (by decide +kernel) fun h =>
  let h0 := pos h (eq4801 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq4710 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16987 (r : Model) : Yes (asgn r) (seeds 16987) :=
  moveClause r 16987 (sparseMask 0x906239d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4802 r) rfl
  let h1 := pos h (eq1156 r) rfl
  h1 h0.1

theorem seed16988 (r : Model) : Yes (asgn r) (seeds 16988) :=
  moveClause r 16988 (sparseMask 0x22e8239d) (by decide +kernel) fun h =>
  let h0 := neg h (eq4802 r) rfl
  let h1 := pos h (eq4711 r) rfl
  h1 h0.2

theorem seed16989 (r : Model) : Yes (asgn r) (seeds 16989) :=
  moveClause r 16989 (sparseMask 0x90522e7239e) (by decide +kernel) fun h =>
  let h0 := pos h (eq4802 r) rfl
  let h1 := neg h (eq1156 r) rfl
  let h2 := neg h (eq4711 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16990 (r : Model) : Yes (asgn r) (seeds 16990) :=
  moveClause r 16990 (sparseMask 0x90a239f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4803 r) rfl
  let h1 := pos h (eq1158 r) rfl
  h1 h0.1

theorem seed16991 (r : Model) : Yes (asgn r) (seeds 16991) :=
  moveClause r 16991 (sparseMask 0x22ea239f) (by decide +kernel) fun h =>
  let h0 := neg h (eq4803 r) rfl
  let h1 := pos h (eq4712 r) rfl
  h1 h0.2

theorem seed16992 (r : Model) : Yes (asgn r) (seeds 16992) :=
  moveClause r 16992 (sparseMask 0x90922e923a0) (by decide +kernel) fun h =>
  let h0 := pos h (eq4803 r) rfl
  let h1 := neg h (eq1158 r) rfl
  let h2 := neg h (eq4712 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16993 (r : Model) : Yes (asgn r) (seeds 16993) :=
  moveClause r 16993 (sparseMask 0x91023a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4804 r) rfl
  let h1 := pos h (eq1161 r) rfl
  h1 h0.1

theorem seed16994 (r : Model) : Yes (asgn r) (seeds 16994) :=
  moveClause r 16994 (sparseMask 0x22ee23a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4804 r) rfl
  let h1 := pos h (eq4714 r) rfl
  h1 h0.2

theorem seed16995 (r : Model) : Yes (asgn r) (seeds 16995) :=
  moveClause r 16995 (sparseMask 0x90f22ed23a2) (by decide +kernel) fun h =>
  let h0 := pos h (eq4804 r) rfl
  let h1 := neg h (eq1161 r) rfl
  let h2 := neg h (eq4714 r) rfl
  h0 ⟨h1,h2⟩

theorem seed16996 (r : Model) : Yes (asgn r) (seeds 16996) :=
  moveClause r 16996 (sparseMask 0x22ec23902392239423962398239a239c239e23a023a2) (by decide +kernel) fun h =>
  let h0 := pos h (eq4713 r) rfl
  let h1 := pos h (eq4795 r) rfl
  let h2 := pos h (eq4796 r) rfl
  let h3 := pos h (eq4797 r) rfl
  let h4 := pos h (eq4798 r) rfl
  let h5 := pos h (eq4799 r) rfl
  let h6 := pos h (eq4800 r) rfl
  let h7 := pos h (eq4801 r) rfl
  let h8 := pos h (eq4802 r) rfl
  let h9 := pos h (eq4803 r) rfl
  let h10 := pos h (eq4804 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 1 (by decide)).2.2.2.2 9 (by decide) h0
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1 ⟨⟨b.2,b.1⟩,t⟩
    · exact h2 ⟨⟨b.2,b.1⟩,t⟩
    · exact h3 ⟨⟨b.2,b.1⟩,t⟩
    · exact h4 ⟨⟨b.2,b.1⟩,t⟩
    · exact h5 ⟨⟨b.2,b.1⟩,t⟩
    · exact h6 ⟨⟨b.2,b.1⟩,t⟩
    · exact h7 ⟨⟨b.2,b.1⟩,t⟩
    · exact h8 ⟨⟨b.2,b.1⟩,t⟩
    · exact h9 ⟨⟨b.2,b.1⟩,t⟩
    · exact r.q.gir 9 b.1
    · exact h10 ⟨⟨b.2,(swap r 10 9 b.1)⟩,t⟩

theorem seed16997 (r : Model) : Yes (asgn r) (seeds 16997) :=
  moveClause r 16997 (sparseMask 0x5722d922eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4713 r) rfl
  let h1 := neg h (eq4704 r) rfl
  let h2 := neg h (eq45 r) rfl
  (r.wit 1 (by decide)).1 9 0 h0 h1 (swap r 0 9 h2)

theorem seed16998 (r : Model) : Yes (asgn r) (seeds 16998) :=
  moveClause r 16998 (sparseMask 0x8122dd22eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4713 r) rfl
  let h1 := neg h (eq4706 r) rfl
  let h2 := neg h (eq66 r) rfl
  (r.wit 1 (by decide)).1 9 2 h0 h1 (swap r 2 9 h2)

theorem seed16999 (r : Model) : Yes (asgn r) (seeds 16999) :=
  moveClause r 16999 (sparseMask 0xbb22df22eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4713 r) rfl
  let h1 := neg h (eq4707 r) rfl
  let h2 := neg h (eq95 r) rfl
  (r.wit 1 (by decide)).1 9 3 h0 h1 (swap r 3 9 h2)

theorem seed17000 (r : Model) : Yes (asgn r) (seeds 17000) :=
  moveClause r 17000 (sparseMask 0xf522e122eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4713 r) rfl
  let h1 := neg h (eq4708 r) rfl
  let h2 := neg h (eq124 r) rfl
  (r.wit 1 (by decide)).1 9 4 h0 h1 (swap r 4 9 h2)

theorem seed17001 (r : Model) : Yes (asgn r) (seeds 17001) :=
  moveClause r 17001 (sparseMask 0x12722e322eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4713 r) rfl
  let h1 := neg h (eq4709 r) rfl
  let h2 := neg h (eq149 r) rfl
  (r.wit 1 (by decide)).1 9 5 h0 h1 (swap r 5 9 h2)

theorem seed17002 (r : Model) : Yes (asgn r) (seeds 17002) :=
  moveClause r 17002 (sparseMask 0x15322e522eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4713 r) rfl
  let h1 := neg h (eq4710 r) rfl
  let h2 := neg h (eq171 r) rfl
  (r.wit 1 (by decide)).1 9 6 h0 h1 (swap r 6 9 h2)

theorem seed17003 (r : Model) : Yes (asgn r) (seeds 17003) :=
  moveClause r 17003 (sparseMask 0x17922e722eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4713 r) rfl
  let h1 := neg h (eq4711 r) rfl
  let h2 := neg h (eq190 r) rfl
  (r.wit 1 (by decide)).1 9 7 h0 h1 (swap r 7 9 h2)

theorem seed17004 (r : Model) : Yes (asgn r) (seeds 17004) :=
  moveClause r 17004 (sparseMask 0x19922e922eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4713 r) rfl
  let h1 := neg h (eq4712 r) rfl
  let h2 := neg h (eq206 r) rfl
  (r.wit 1 (by decide)).1 9 8 h0 h1 (swap r 8 9 h2)

theorem seed17005 (r : Model) : Yes (asgn r) (seeds 17005) :=
  moveClause r 17005 (sparseMask 0x1fd22ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq4714 r) rfl
  let h1 := neg h (eq256 r) rfl
  (r.wit 1 (by decide)).2.2.2.1 10 h0 ⟨(swap r 1 10 h1.2),h1.1⟩

theorem seed17006 (r : Model) : Yes (asgn r) (seeds 17006) :=
  moveClause r 17006 (sparseMask 0x5f22ee) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := pos h (eq4714 r) rfl
  h1 ((r.wit 1 (by decide)).2.2.1 10 h0)

theorem seed17007 (r : Model) : Yes (asgn r) (seeds 17007) :=
  moveClause r 17007 (sparseMask 0xccc23a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4805 r) rfl
  let h1 := pos h (eq1639 r) rfl
  h1 h0.1

theorem seed17008 (r : Model) : Yes (asgn r) (seeds 17008) :=
  moveClause r 17008 (sparseMask 0x22da23a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4805 r) rfl
  let h1 := pos h (eq4704 r) rfl
  h1 h0.2

theorem seed17009 (r : Model) : Yes (asgn r) (seeds 17009) :=
  moveClause r 17009 (sparseMask 0xccb22d923a4) (by decide +kernel) fun h =>
  let h0 := pos h (eq4805 r) rfl
  let h1 := neg h (eq1639 r) rfl
  let h2 := neg h (eq4704 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17010 (r : Model) : Yes (asgn r) (seeds 17010) :=
  moveClause r 17010 (sparseMask 0x22dc23a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4806 r) rfl
  let h1 := pos h (eq4705 r) rfl
  h1 h0.2

theorem seed17011 (r : Model) : Yes (asgn r) (seeds 17011) :=
  moveClause r 17011 (sparseMask 0xab423a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4807 r) rfl
  let h1 := pos h (eq1371 r) rfl
  h1 h0.1

theorem seed17012 (r : Model) : Yes (asgn r) (seeds 17012) :=
  moveClause r 17012 (sparseMask 0x22de23a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4807 r) rfl
  let h1 := pos h (eq4706 r) rfl
  h1 h0.2

theorem seed17013 (r : Model) : Yes (asgn r) (seeds 17013) :=
  moveClause r 17013 (sparseMask 0xab322dd23a8) (by decide +kernel) fun h =>
  let h0 := pos h (eq4807 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq4706 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17014 (r : Model) : Yes (asgn r) (seeds 17014) :=
  moveClause r 17014 (sparseMask 0xb1623a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4808 r) rfl
  let h1 := pos h (eq1420 r) rfl
  h1 h0.1

theorem seed17015 (r : Model) : Yes (asgn r) (seeds 17015) :=
  moveClause r 17015 (sparseMask 0x22e023a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4808 r) rfl
  let h1 := pos h (eq4707 r) rfl
  h1 h0.2

theorem seed17016 (r : Model) : Yes (asgn r) (seeds 17016) :=
  moveClause r 17016 (sparseMask 0xb1522df23aa) (by decide +kernel) fun h =>
  let h0 := pos h (eq4808 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq4707 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17017 (r : Model) : Yes (asgn r) (seeds 17017) :=
  moveClause r 17017 (sparseMask 0xb7623ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq4809 r) rfl
  let h1 := pos h (eq1468 r) rfl
  h1 h0.1

theorem seed17018 (r : Model) : Yes (asgn r) (seeds 17018) :=
  moveClause r 17018 (sparseMask 0x22e223ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq4809 r) rfl
  let h1 := pos h (eq4708 r) rfl
  h1 h0.2

theorem seed17019 (r : Model) : Yes (asgn r) (seeds 17019) :=
  moveClause r 17019 (sparseMask 0xb7522e123ac) (by decide +kernel) fun h =>
  let h0 := pos h (eq4809 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq4708 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17020 (r : Model) : Yes (asgn r) (seeds 17020) :=
  moveClause r 17020 (sparseMask 0x97223ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq4810 r) rfl
  let h1 := pos h (eq1210 r) rfl
  h1 h0.1

theorem seed17021 (r : Model) : Yes (asgn r) (seeds 17021) :=
  moveClause r 17021 (sparseMask 0x22e423ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq4810 r) rfl
  let h1 := pos h (eq4709 r) rfl
  h1 h0.2

theorem seed17022 (r : Model) : Yes (asgn r) (seeds 17022) :=
  moveClause r 17022 (sparseMask 0x97122e323ae) (by decide +kernel) fun h =>
  let h0 := pos h (eq4810 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq4709 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17023 (r : Model) : Yes (asgn r) (seeds 17023) :=
  moveClause r 17023 (sparseMask 0x97623af) (by decide +kernel) fun h =>
  let h0 := neg h (eq4811 r) rfl
  let h1 := pos h (eq1212 r) rfl
  h1 h0.1

theorem seed17024 (r : Model) : Yes (asgn r) (seeds 17024) :=
  moveClause r 17024 (sparseMask 0x22e623af) (by decide +kernel) fun h =>
  let h0 := neg h (eq4811 r) rfl
  let h1 := pos h (eq4710 r) rfl
  h1 h0.2

theorem seed17025 (r : Model) : Yes (asgn r) (seeds 17025) :=
  moveClause r 17025 (sparseMask 0x97522e523b0) (by decide +kernel) fun h =>
  let h0 := pos h (eq4811 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq4710 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17026 (r : Model) : Yes (asgn r) (seeds 17026) :=
  moveClause r 17026 (sparseMask 0x97a23b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4812 r) rfl
  let h1 := pos h (eq1214 r) rfl
  h1 h0.1

theorem seed17027 (r : Model) : Yes (asgn r) (seeds 17027) :=
  moveClause r 17027 (sparseMask 0x22e823b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4812 r) rfl
  let h1 := pos h (eq4711 r) rfl
  h1 h0.2

theorem seed17028 (r : Model) : Yes (asgn r) (seeds 17028) :=
  moveClause r 17028 (sparseMask 0x97922e723b2) (by decide +kernel) fun h =>
  let h0 := pos h (eq4812 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq4711 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17029 (r : Model) : Yes (asgn r) (seeds 17029) :=
  moveClause r 17029 (sparseMask 0x97e23b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4813 r) rfl
  let h1 := pos h (eq1216 r) rfl
  h1 h0.1

theorem seed17030 (r : Model) : Yes (asgn r) (seeds 17030) :=
  moveClause r 17030 (sparseMask 0x22ea23b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4813 r) rfl
  let h1 := pos h (eq4712 r) rfl
  h1 h0.2

theorem seed17031 (r : Model) : Yes (asgn r) (seeds 17031) :=
  moveClause r 17031 (sparseMask 0x97d22e923b4) (by decide +kernel) fun h =>
  let h0 := pos h (eq4813 r) rfl
  let h1 := neg h (eq1216 r) rfl
  let h2 := neg h (eq4712 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17032 (r : Model) : Yes (asgn r) (seeds 17032) :=
  moveClause r 17032 (sparseMask 0x98223b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4814 r) rfl
  let h1 := pos h (eq1218 r) rfl
  h1 h0.1

theorem seed17033 (r : Model) : Yes (asgn r) (seeds 17033) :=
  moveClause r 17033 (sparseMask 0x22ec23b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4814 r) rfl
  let h1 := pos h (eq4713 r) rfl
  h1 h0.2

theorem seed17034 (r : Model) : Yes (asgn r) (seeds 17034) :=
  moveClause r 17034 (sparseMask 0x98122eb23b6) (by decide +kernel) fun h =>
  let h0 := pos h (eq4814 r) rfl
  let h1 := neg h (eq1218 r) rfl
  let h2 := neg h (eq4713 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17035 (r : Model) : Yes (asgn r) (seeds 17035) :=
  moveClause r 17035 (sparseMask 0x22ee23a423a623a823aa23ac23ae23b023b223b423b6) (by decide +kernel) fun h =>
  let h0 := pos h (eq4714 r) rfl
  let h1 := pos h (eq4805 r) rfl
  let h2 := pos h (eq4806 r) rfl
  let h3 := pos h (eq4807 r) rfl
  let h4 := pos h (eq4808 r) rfl
  let h5 := pos h (eq4809 r) rfl
  let h6 := pos h (eq4810 r) rfl
  let h7 := pos h (eq4811 r) rfl
  let h8 := pos h (eq4812 r) rfl
  let h9 := pos h (eq4813 r) rfl
  let h10 := pos h (eq4814 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 1 (by decide)).2.2.2.2 10 (by decide) h0
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1 ⟨⟨b.2,b.1⟩,t⟩
    · exact h2 ⟨⟨b.2,b.1⟩,t⟩
    · exact h3 ⟨⟨b.2,b.1⟩,t⟩
    · exact h4 ⟨⟨b.2,b.1⟩,t⟩
    · exact h5 ⟨⟨b.2,b.1⟩,t⟩
    · exact h6 ⟨⟨b.2,b.1⟩,t⟩
    · exact h7 ⟨⟨b.2,b.1⟩,t⟩
    · exact h8 ⟨⟨b.2,b.1⟩,t⟩
    · exact h9 ⟨⟨b.2,b.1⟩,t⟩
    · exact h10 ⟨⟨b.2,b.1⟩,t⟩
    · exact r.q.gir 10 b.1

theorem seed17036 (r : Model) : Yes (asgn r) (seeds 17036) :=
  moveClause r 17036 (sparseMask 0x6122d922ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq4714 r) rfl
  let h1 := neg h (eq4704 r) rfl
  let h2 := neg h (eq50 r) rfl
  (r.wit 1 (by decide)).1 10 0 h0 h1 (swap r 0 10 h2)

theorem seed17037 (r : Model) : Yes (asgn r) (seeds 17037) :=
  moveClause r 17037 (sparseMask 0x8522dd22ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq4714 r) rfl
  let h1 := neg h (eq4706 r) rfl
  let h2 := neg h (eq68 r) rfl
  (r.wit 1 (by decide)).1 10 2 h0 h1 (swap r 2 10 h2)

theorem seed17038 (r : Model) : Yes (asgn r) (seeds 17038) :=
  moveClause r 17038 (sparseMask 0xbf22df22ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq4714 r) rfl
  let h1 := neg h (eq4707 r) rfl
  let h2 := neg h (eq97 r) rfl
  (r.wit 1 (by decide)).1 10 3 h0 h1 (swap r 3 10 h2)

theorem seed17039 (r : Model) : Yes (asgn r) (seeds 17039) :=
  moveClause r 17039 (sparseMask 0xf922e122ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq4714 r) rfl
  let h1 := neg h (eq4708 r) rfl
  let h2 := neg h (eq126 r) rfl
  (r.wit 1 (by decide)).1 10 4 h0 h1 (swap r 4 10 h2)

theorem seed17040 (r : Model) : Yes (asgn r) (seeds 17040) :=
  moveClause r 17040 (sparseMask 0x12b22e322ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq4714 r) rfl
  let h1 := neg h (eq4709 r) rfl
  let h2 := neg h (eq151 r) rfl
  (r.wit 1 (by decide)).1 10 5 h0 h1 (swap r 5 10 h2)

theorem seed17041 (r : Model) : Yes (asgn r) (seeds 17041) :=
  moveClause r 17041 (sparseMask 0x15722e522ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq4714 r) rfl
  let h1 := neg h (eq4710 r) rfl
  let h2 := neg h (eq173 r) rfl
  (r.wit 1 (by decide)).1 10 6 h0 h1 (swap r 6 10 h2)

theorem seed17042 (r : Model) : Yes (asgn r) (seeds 17042) :=
  moveClause r 17042 (sparseMask 0x17d22e722ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq4714 r) rfl
  let h1 := neg h (eq4711 r) rfl
  let h2 := neg h (eq192 r) rfl
  (r.wit 1 (by decide)).1 10 7 h0 h1 (swap r 7 10 h2)

theorem seed17043 (r : Model) : Yes (asgn r) (seeds 17043) :=
  moveClause r 17043 (sparseMask 0x19d22e922ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq4714 r) rfl
  let h1 := neg h (eq4712 r) rfl
  let h2 := neg h (eq208 r) rfl
  (r.wit 1 (by decide)).1 10 8 h0 h1 (swap r 8 10 h2)

theorem seed17044 (r : Model) : Yes (asgn r) (seeds 17044) :=
  moveClause r 17044 (sparseMask 0x1b722eb22ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq4714 r) rfl
  let h1 := neg h (eq4713 r) rfl
  let h2 := neg h (eq221 r) rfl
  (r.wit 1 (by decide)).1 10 9 h0 h1 (swap r 9 10 h2)

theorem seed17045 (r : Model) : Yes (asgn r) (seeds 17045) :=
  moveClause r 17045 (sparseMask 0x6c02040338035a0378039203aa03c003d403e4) (by decide +kernel) fun h =>
  let h0 := pos h (eq55 r) rfl
  let h1 := pos h (eq259 r) rfl
  let h2 := pos h (eq413 r) rfl
  let h3 := pos h (eq430 r) rfl
  let h4 := pos h (eq445 r) rfl
  let h5 := pos h (eq458 r) rfl
  let h6 := pos h (eq470 r) rfl
  let h7 := pos h (eq481 r) rfl
  let h8 := pos h (eq491 r) rfl
  let h9 := pos h (eq499 r) rfl
  by
    obtain ⟨x,h⟩ := r.q.incoming 2
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h0 h
    · exact h1 h
    · exact r.q.gir 2 (r.q.sub 2 2 h)
    · exact h2 h
    · exact h3 h
    · exact h4 h
    · exact h5 h
    · exact h6 h
    · exact h7 h
    · exact h8 h
    · exact h9 h

theorem seed17046 (r : Model) : Yes (asgn r) (seeds 17046) :=
  moveClause r 17046 (sparseMask 0x70020802f202f802fe0304030a031003340356) (by decide +kernel) fun h =>
  let h0 := pos h (eq57 r) rfl
  let h1 := pos h (eq261 r) rfl
  let h2 := pos h (eq411 r) rfl
  let h3 := pos h (eq428 r) rfl
  let h4 := pos h (eq378 r) rfl
  let h5 := pos h (eq381 r) rfl
  let h6 := pos h (eq384 r) rfl
  let h7 := pos h (eq387 r) rfl
  let h8 := pos h (eq390 r) rfl
  let h9 := pos h (eq393 r) rfl
  by
    obtain ⟨x,h⟩ := r.q.sinkOut 2 (by decide)
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h0 h
    · exact h1 h
    · exact r.q.gir 2 (r.q.sub 2 2 h)
    · exact h2 h
    · exact h3 h
    · exact h4 h
    · exact h5 h
    · exact h6 h
    · exact h7 h
    · exact h8 h
    · exact h9 h

theorem seed17047 (r : Model) : Yes (asgn r) (seeds 17047) :=
  moveClause r 17047 (sparseMask 0x23bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4817 r) rfl
  (r.wit 2 (by decide)).2.1 h0

theorem seed17048 (r : Model) : Yes (asgn r) (seeds 17048) :=
  moveClause r 17048 (sparseMask 0xa5d23b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4815 r) rfl
  let h1 := neg h (eq1328 r) rfl
  (r.wit 2 (by decide)).2.2.2.1 0 h0 ⟨h1.2,h1.1⟩

theorem seed17049 (r : Model) : Yes (asgn r) (seeds 17049) :=
  moveClause r 17049 (sparseMask 0xa5023cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4826 r) rfl
  let h1 := pos h (eq1321 r) rfl
  h1 h0.1

theorem seed17050 (r : Model) : Yes (asgn r) (seeds 17050) :=
  moveClause r 17050 (sparseMask 0x23ba23cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4826 r) rfl
  let h1 := pos h (eq4816 r) rfl
  h1 h0.2

theorem seed17051 (r : Model) : Yes (asgn r) (seeds 17051) :=
  moveClause r 17051 (sparseMask 0xa4f23b923ce) (by decide +kernel) fun h =>
  let h0 := pos h (eq4826 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq4816 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17052 (r : Model) : Yes (asgn r) (seeds 17052) :=
  moveClause r 17052 (sparseMask 0x23bc23cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq4827 r) rfl
  let h1 := pos h (eq4817 r) rfl
  h1 h0.2

theorem seed17053 (r : Model) : Yes (asgn r) (seeds 17053) :=
  moveClause r 17053 (sparseMask 0x9ea23d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4828 r) rfl
  let h1 := pos h (eq1270 r) rfl
  h1 h0.1

theorem seed17054 (r : Model) : Yes (asgn r) (seeds 17054) :=
  moveClause r 17054 (sparseMask 0x23be23d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4828 r) rfl
  let h1 := pos h (eq4818 r) rfl
  h1 h0.2

theorem seed17055 (r : Model) : Yes (asgn r) (seeds 17055) :=
  moveClause r 17055 (sparseMask 0x9e923bd23d2) (by decide +kernel) fun h =>
  let h0 := pos h (eq4828 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq4818 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17056 (r : Model) : Yes (asgn r) (seeds 17056) :=
  moveClause r 17056 (sparseMask 0x9fe23d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4829 r) rfl
  let h1 := pos h (eq1280 r) rfl
  h1 h0.1

theorem seed17057 (r : Model) : Yes (asgn r) (seeds 17057) :=
  moveClause r 17057 (sparseMask 0x23c023d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4829 r) rfl
  let h1 := pos h (eq4819 r) rfl
  h1 h0.2

theorem seed17058 (r : Model) : Yes (asgn r) (seeds 17058) :=
  moveClause r 17058 (sparseMask 0x9fd23bf23d4) (by decide +kernel) fun h =>
  let h0 := pos h (eq4829 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq4819 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17059 (r : Model) : Yes (asgn r) (seeds 17059) :=
  moveClause r 17059 (sparseMask 0x3423d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4830 r) rfl
  let h1 := pos h (eq27 r) rfl
  h1 h0.1

theorem seed17060 (r : Model) : Yes (asgn r) (seeds 17060) :=
  moveClause r 17060 (sparseMask 0x23c223d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4830 r) rfl
  let h1 := pos h (eq4820 r) rfl
  h1 h0.2

theorem seed17061 (r : Model) : Yes (asgn r) (seeds 17061) :=
  moveClause r 17061 (sparseMask 0x3323c123d6) (by decide +kernel) fun h =>
  let h0 := pos h (eq4830 r) rfl
  let h1 := neg h (eq27 r) rfl
  let h2 := neg h (eq4820 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17062 (r : Model) : Yes (asgn r) (seeds 17062) :=
  moveClause r 17062 (sparseMask 0x3e23d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4831 r) rfl
  let h1 := pos h (eq32 r) rfl
  h1 h0.1

theorem seed17063 (r : Model) : Yes (asgn r) (seeds 17063) :=
  moveClause r 17063 (sparseMask 0x23c423d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4831 r) rfl
  let h1 := pos h (eq4821 r) rfl
  h1 h0.2

theorem seed17064 (r : Model) : Yes (asgn r) (seeds 17064) :=
  moveClause r 17064 (sparseMask 0x3d23c323d8) (by decide +kernel) fun h =>
  let h0 := pos h (eq4831 r) rfl
  let h1 := neg h (eq32 r) rfl
  let h2 := neg h (eq4821 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17065 (r : Model) : Yes (asgn r) (seeds 17065) :=
  moveClause r 17065 (sparseMask 0x4823d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4832 r) rfl
  let h1 := pos h (eq37 r) rfl
  h1 h0.1

theorem seed17066 (r : Model) : Yes (asgn r) (seeds 17066) :=
  moveClause r 17066 (sparseMask 0x23c623d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4832 r) rfl
  let h1 := pos h (eq4822 r) rfl
  h1 h0.2

theorem seed17067 (r : Model) : Yes (asgn r) (seeds 17067) :=
  moveClause r 17067 (sparseMask 0x4723c523da) (by decide +kernel) fun h =>
  let h0 := pos h (eq4832 r) rfl
  let h1 := neg h (eq37 r) rfl
  let h2 := neg h (eq4822 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17068 (r : Model) : Yes (asgn r) (seeds 17068) :=
  moveClause r 17068 (sparseMask 0x5223db) (by decide +kernel) fun h =>
  let h0 := neg h (eq4833 r) rfl
  let h1 := pos h (eq42 r) rfl
  h1 h0.1

theorem seed17069 (r : Model) : Yes (asgn r) (seeds 17069) :=
  moveClause r 17069 (sparseMask 0x23c823db) (by decide +kernel) fun h =>
  let h0 := neg h (eq4833 r) rfl
  let h1 := pos h (eq4823 r) rfl
  h1 h0.2

theorem seed17070 (r : Model) : Yes (asgn r) (seeds 17070) :=
  moveClause r 17070 (sparseMask 0x5123c723dc) (by decide +kernel) fun h =>
  let h0 := pos h (eq4833 r) rfl
  let h1 := neg h (eq42 r) rfl
  let h2 := neg h (eq4823 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17071 (r : Model) : Yes (asgn r) (seeds 17071) :=
  moveClause r 17071 (sparseMask 0x5c23dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4834 r) rfl
  let h1 := pos h (eq47 r) rfl
  h1 h0.1

theorem seed17072 (r : Model) : Yes (asgn r) (seeds 17072) :=
  moveClause r 17072 (sparseMask 0x23ca23dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq4834 r) rfl
  let h1 := pos h (eq4824 r) rfl
  h1 h0.2

theorem seed17073 (r : Model) : Yes (asgn r) (seeds 17073) :=
  moveClause r 17073 (sparseMask 0x5b23c923de) (by decide +kernel) fun h =>
  let h0 := pos h (eq4834 r) rfl
  let h1 := neg h (eq47 r) rfl
  let h2 := neg h (eq4824 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17074 (r : Model) : Yes (asgn r) (seeds 17074) :=
  moveClause r 17074 (sparseMask 0x6623df) (by decide +kernel) fun h =>
  let h0 := neg h (eq4835 r) rfl
  let h1 := pos h (eq52 r) rfl
  h1 h0.1

theorem seed17075 (r : Model) : Yes (asgn r) (seeds 17075) :=
  moveClause r 17075 (sparseMask 0x23cc23df) (by decide +kernel) fun h =>
  let h0 := neg h (eq4835 r) rfl
  let h1 := pos h (eq4825 r) rfl
  h1 h0.2

theorem seed17076 (r : Model) : Yes (asgn r) (seeds 17076) :=
  moveClause r 17076 (sparseMask 0x6523cb23e0) (by decide +kernel) fun h =>
  let h0 := pos h (eq4835 r) rfl
  let h1 := neg h (eq52 r) rfl
  let h2 := neg h (eq4825 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17077 (r : Model) : Yes (asgn r) (seeds 17077) :=
  moveClause r 17077 (sparseMask 0x23b823ce23d023d223d423d623d823da23dc23de23e0) (by decide +kernel) fun h =>
  let h0 := pos h (eq4815 r) rfl
  let h1 := pos h (eq4826 r) rfl
  let h2 := pos h (eq4827 r) rfl
  let h3 := pos h (eq4828 r) rfl
  let h4 := pos h (eq4829 r) rfl
  let h5 := pos h (eq4830 r) rfl
  let h6 := pos h (eq4831 r) rfl
  let h7 := pos h (eq4832 r) rfl
  let h8 := pos h (eq4833 r) rfl
  let h9 := pos h (eq4834 r) rfl
  let h10 := pos h (eq4835 r) rfl
  by
    obtain ⟨x,t,b⟩ := (r.wit 2 (by decide)).2.2.2.2 0 (by decide) h0
    rcases nine x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact r.q.gir 0 b.1
    · exact h1 ⟨⟨b.2,(swap r 1 0 b.1)⟩,t⟩
    · exact h2 ⟨⟨b.2,(swap r 2 0 b.1)⟩,t⟩
    · exact h3 ⟨⟨b.2,(swap r 3 0 b.1)⟩,t⟩
    · exact h4 ⟨⟨b.2,(swap r 4 0 b.1)⟩,t⟩
    · exact h5 ⟨⟨b.2,(swap r 5 0 b.1)⟩,t⟩
    · exact h6 ⟨⟨b.2,(swap r 6 0 b.1)⟩,t⟩
    · exact h7 ⟨⟨b.2,(swap r 7 0 b.1)⟩,t⟩
    · exact h8 ⟨⟨b.2,(swap r 8 0 b.1)⟩,t⟩
    · exact h9 ⟨⟨b.2,(swap r 9 0 b.1)⟩,t⟩
    · exact h10 ⟨⟨b.2,(swap r 10 0 b.1)⟩,t⟩

theorem seed17078 (r : Model) : Yes (asgn r) (seeds 17078) :=
  moveClause r 17078 (sparseMask 0x9e323b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4816 r) rfl
  let h1 := neg h (eq1267 r) rfl
  (r.wit 2 (by decide)).2.2.2.1 1 h0 ⟨h1.2,h1.1⟩

theorem seed17079 (r : Model) : Yes (asgn r) (seeds 17079) :=
  moveClause r 17079 (sparseMask 0x9e223e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4836 r) rfl
  let h1 := pos h (eq1266 r) rfl
  h1 h0.1

theorem seed17080 (r : Model) : Yes (asgn r) (seeds 17080) :=
  moveClause r 17080 (sparseMask 0x23b823e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq4836 r) rfl
  let h1 := pos h (eq4815 r) rfl
  h1 h0.2

theorem seed17081 (r : Model) : Yes (asgn r) (seeds 17081) :=
  moveClause r 17081 (sparseMask 0x9e123b723e2) (by decide +kernel) fun h =>
  let h0 := pos h (eq4836 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq4815 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17082 (r : Model) : Yes (asgn r) (seeds 17082) :=
  moveClause r 17082 (sparseMask 0x23bc23e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq4837 r) rfl
  let h1 := pos h (eq4817 r) rfl
  h1 h0.2

theorem seed17083 (r : Model) : Yes (asgn r) (seeds 17083) :=
  moveClause r 17083 (sparseMask 0xac423e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4838 r) rfl
  let h1 := pos h (eq1379 r) rfl
  h1 h0.1

theorem seed17084 (r : Model) : Yes (asgn r) (seeds 17084) :=
  moveClause r 17084 (sparseMask 0x23be23e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq4838 r) rfl
  let h1 := pos h (eq4818 r) rfl
  h1 h0.2

theorem seed17085 (r : Model) : Yes (asgn r) (seeds 17085) :=
  moveClause r 17085 (sparseMask 0xac323bd23e6) (by decide +kernel) fun h =>
  let h0 := pos h (eq4838 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq4818 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17086 (r : Model) : Yes (asgn r) (seeds 17086) :=
  moveClause r 17086 (sparseMask 0xb2623e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4839 r) rfl
  let h1 := pos h (eq1428 r) rfl
  h1 h0.1

theorem seed17087 (r : Model) : Yes (asgn r) (seeds 17087) :=
  moveClause r 17087 (sparseMask 0x23c023e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq4839 r) rfl
  let h1 := pos h (eq4819 r) rfl
  h1 h0.2

theorem seed17088 (r : Model) : Yes (asgn r) (seeds 17088) :=
  moveClause r 17088 (sparseMask 0xb2523bf23e8) (by decide +kernel) fun h =>
  let h0 := pos h (eq4839 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq4819 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17089 (r : Model) : Yes (asgn r) (seeds 17089) :=
  moveClause r 17089 (sparseMask 0x1e023e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4840 r) rfl
  let h1 := pos h (eq241 r) rfl
  h1 h0.1

theorem seed17090 (r : Model) : Yes (asgn r) (seeds 17090) :=
  moveClause r 17090 (sparseMask 0x23c223e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq4840 r) rfl
  let h1 := pos h (eq4820 r) rfl
  h1 h0.2

theorem seed17091 (r : Model) : Yes (asgn r) (seeds 17091) :=
  moveClause r 17091 (sparseMask 0x1df23c123ea) (by decide +kernel) fun h =>
  let h0 := pos h (eq4840 r) rfl
  let h1 := neg h (eq241 r) rfl
  let h2 := neg h (eq4820 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17092 (r : Model) : Yes (asgn r) (seeds 17092) :=
  moveClause r 17092 (sparseMask 0x1e623eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4841 r) rfl
  let h1 := pos h (eq244 r) rfl
  h1 h0.1

theorem seed17093 (r : Model) : Yes (asgn r) (seeds 17093) :=
  moveClause r 17093 (sparseMask 0x23c423eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq4841 r) rfl
  let h1 := pos h (eq4821 r) rfl
  h1 h0.2

theorem seed17094 (r : Model) : Yes (asgn r) (seeds 17094) :=
  moveClause r 17094 (sparseMask 0x1e523c323ec) (by decide +kernel) fun h =>
  let h0 := pos h (eq4841 r) rfl
  let h1 := neg h (eq244 r) rfl
  let h2 := neg h (eq4821 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17095 (r : Model) : Yes (asgn r) (seeds 17095) :=
  moveClause r 17095 (sparseMask 0x1ec23ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq4842 r) rfl
  let h1 := pos h (eq247 r) rfl
  h1 h0.1

theorem seed17096 (r : Model) : Yes (asgn r) (seeds 17096) :=
  moveClause r 17096 (sparseMask 0x23c623ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq4842 r) rfl
  let h1 := pos h (eq4822 r) rfl
  h1 h0.2

theorem seed17097 (r : Model) : Yes (asgn r) (seeds 17097) :=
  moveClause r 17097 (sparseMask 0x1eb23c523ee) (by decide +kernel) fun h =>
  let h0 := pos h (eq4842 r) rfl
  let h1 := neg h (eq247 r) rfl
  let h2 := neg h (eq4822 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17098 (r : Model) : Yes (asgn r) (seeds 17098) :=
  moveClause r 17098 (sparseMask 0x1f223ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq4843 r) rfl
  let h1 := pos h (eq250 r) rfl
  h1 h0.1

theorem seed17099 (r : Model) : Yes (asgn r) (seeds 17099) :=
  moveClause r 17099 (sparseMask 0x23c823ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq4843 r) rfl
  let h1 := pos h (eq4823 r) rfl
  h1 h0.2

end ElevenFiveSAT
