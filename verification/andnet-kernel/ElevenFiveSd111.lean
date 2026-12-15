import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed19980 (r : Model) : Yes (asgn r) (seeds 19980) :=
  moveClause r 19980 (sparseMask 0x9012b13) (by decide +kernel) fun h =>
  let h0 := neg h (eq5795 r) rfl
  let h1 := neg h (eq1154 r) rfl
  h0.2.2 h1

theorem seed19981 (r : Model) : Yes (asgn r) (seeds 19981) :=
  moveClause r 19981 (sparseMask 0x9020b122b122b14) (by decide +kernel) fun h =>
  let h0 := pos h (eq5795 r) rfl
  let h1 := pos h (eq5794 r) rfl
  let h2 := pos h (eq1418 r) rfl
  let h3 := pos h (eq1154 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19982 (r : Model) : Yes (asgn r) (seeds 19982) :=
  moveClause r 19982 (sparseMask 0x1572b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq5796 r) rfl
  let h1 := neg h (eq173 r) rfl
  h0.1 h1

theorem seed19983 (r : Model) : Yes (asgn r) (seeds 19983) :=
  moveClause r 19983 (sparseMask 0xbf2b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq5796 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.2 h1

theorem seed19984 (r : Model) : Yes (asgn r) (seeds 19984) :=
  moveClause r 19984 (sparseMask 0xc001582b16) (by decide +kernel) fun h =>
  let h0 := pos h (eq5796 r) rfl
  let h1 := pos h (eq173 r) rfl
  let h2 := pos h (eq97 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19985 (r : Model) : Yes (asgn r) (seeds 19985) :=
  moveClause r 19985 (sparseMask 0x2b152b17) (by decide +kernel) fun h =>
  let h0 := neg h (eq5797 r) rfl
  let h1 := neg h (eq5796 r) rfl
  h0.1 h1

theorem seed19986 (r : Model) : Yes (asgn r) (seeds 19986) :=
  moveClause r 19986 (sparseMask 0xb152b17) (by decide +kernel) fun h =>
  let h0 := neg h (eq5797 r) rfl
  let h1 := neg h (eq1420 r) rfl
  h0.2.1 h1

theorem seed19987 (r : Model) : Yes (asgn r) (seeds 19987) :=
  moveClause r 19987 (sparseMask 0x9752b17) (by decide +kernel) fun h =>
  let h0 := neg h (eq5797 r) rfl
  let h1 := neg h (eq1212 r) rfl
  h0.2.2 h1

theorem seed19988 (r : Model) : Yes (asgn r) (seeds 19988) :=
  moveClause r 19988 (sparseMask 0x9760b162b162b18) (by decide +kernel) fun h =>
  let h0 := pos h (eq5797 r) rfl
  let h1 := pos h (eq5796 r) rfl
  let h2 := pos h (eq1420 r) rfl
  let h3 := pos h (eq1212 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19990 (r : Model) : Yes (asgn r) (seeds 19990) :=
  moveClause r 19990 (sparseMask 0xa72b19) (by decide +kernel) fun h =>
  let h0 := neg h (eq5798 r) rfl
  let h1 := neg h (eq85 r) rfl
  h0.1 h1

theorem seed19991 (r : Model) : Yes (asgn r) (seeds 19991) :=
  moveClause r 19991 (sparseMask 0x4400a82b1a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5798 r) rfl
  let h1 := pos h (eq85 r) rfl
  let h2 := pos h (eq35 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19992 (r : Model) : Yes (asgn r) (seeds 19992) :=
  moveClause r 19992 (sparseMask 0x2b192b1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5799 r) rfl
  let h1 := neg h (eq5798 r) rfl
  h0.1 h1

theorem seed19993 (r : Model) : Yes (asgn r) (seeds 19993) :=
  moveClause r 19993 (sparseMask 0x9e92b1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5799 r) rfl
  let h1 := neg h (eq1270 r) rfl
  h0.2.1 h1

theorem seed19994 (r : Model) : Yes (asgn r) (seeds 19994) :=
  moveClause r 19994 (sparseMask 0x472b1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5799 r) rfl
  let h1 := neg h (eq37 r) rfl
  h0.2.2 h1

theorem seed19995 (r : Model) : Yes (asgn r) (seeds 19995) :=
  moveClause r 19995 (sparseMask 0x4809ea2b1a2b1c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5799 r) rfl
  let h1 := pos h (eq5798 r) rfl
  let h2 := pos h (eq1270 r) rfl
  let h3 := pos h (eq37 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19996 (r : Model) : Yes (asgn r) (seeds 19996) :=
  moveClause r 19996 (sparseMask 0x2272b1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5800 r) rfl
  let h1 := neg h (eq277 r) rfl
  h0.1 h1

theorem seed19997 (r : Model) : Yes (asgn r) (seeds 19997) :=
  moveClause r 19997 (sparseMask 0x1602282b1e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5800 r) rfl
  let h1 := pos h (eq277 r) rfl
  let h2 := pos h (eq12 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19998 (r : Model) : Yes (asgn r) (seeds 19998) :=
  moveClause r 19998 (sparseMask 0x2b1d2b1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5801 r) rfl
  let h1 := neg h (eq5800 r) rfl
  h0.1 h1

theorem seed19999 (r : Model) : Yes (asgn r) (seeds 19999) :=
  moveClause r 19999 (sparseMask 0xac32b1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5801 r) rfl
  let h1 := neg h (eq1379 r) rfl
  h0.2.1 h1

theorem seed20000 (r : Model) : Yes (asgn r) (seeds 20000) :=
  moveClause r 20000 (sparseMask 0x1eb2b1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5801 r) rfl
  let h1 := neg h (eq247 r) rfl
  h0.2.2 h1

theorem seed20001 (r : Model) : Yes (asgn r) (seeds 20001) :=
  moveClause r 20001 (sparseMask 0x1ec0ac42b1e2b20) (by decide +kernel) fun h =>
  let h0 := pos h (eq5801 r) rfl
  let h1 := pos h (eq5800 r) rfl
  let h2 := pos h (eq1379 r) rfl
  let h3 := pos h (eq247 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20002 (r : Model) : Yes (asgn r) (seeds 20002) :=
  moveClause r 20002 (sparseMask 0x3352b21) (by decide +kernel) fun h =>
  let h0 := neg h (eq5802 r) rfl
  let h1 := neg h (eq412 r) rfl
  h0.1 h1

theorem seed20003 (r : Model) : Yes (asgn r) (seeds 20003) :=
  moveClause r 20003 (sparseMask 0x7a03362b22) (by decide +kernel) fun h =>
  let h0 := pos h (eq5802 r) rfl
  let h1 := pos h (eq412 r) rfl
  let h2 := pos h (eq62 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20004 (r : Model) : Yes (asgn r) (seeds 20004) :=
  moveClause r 20004 (sparseMask 0x2b212b23) (by decide +kernel) fun h =>
  let h0 := neg h (eq5803 r) rfl
  let h1 := neg h (eq5802 r) rfl
  h0.1 h1

theorem seed20005 (r : Model) : Yes (asgn r) (seeds 20005) :=
  moveClause r 20005 (sparseMask 0xad12b23) (by decide +kernel) fun h =>
  let h0 := neg h (eq5803 r) rfl
  let h1 := neg h (eq1386 r) rfl
  h0.2.1 h1

theorem seed20006 (r : Model) : Yes (asgn r) (seeds 20006) :=
  moveClause r 20006 (sparseMask 0x2ff2b23) (by decide +kernel) fun h =>
  let h0 := neg h (eq5803 r) rfl
  let h1 := neg h (eq385 r) rfl
  h0.2.2 h1

theorem seed20007 (r : Model) : Yes (asgn r) (seeds 20007) :=
  moveClause r 20007 (sparseMask 0x3000ad22b222b24) (by decide +kernel) fun h =>
  let h0 := pos h (eq5803 r) rfl
  let h1 := pos h (eq5802 r) rfl
  let h2 := pos h (eq1386 r) rfl
  let h3 := pos h (eq385 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20008 (r : Model) : Yes (asgn r) (seeds 20008) :=
  moveClause r 20008 (sparseMask 0x45f2b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq5804 r) rfl
  let h1 := neg h (eq561 r) rfl
  h0.1 h1

theorem seed20009 (r : Model) : Yes (asgn r) (seeds 20009) :=
  moveClause r 20009 (sparseMask 0xed2b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq5804 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.2 h1

theorem seed20010 (r : Model) : Yes (asgn r) (seeds 20010) :=
  moveClause r 20010 (sparseMask 0xee04602b26) (by decide +kernel) fun h =>
  let h0 := pos h (eq5804 r) rfl
  let h1 := pos h (eq561 r) rfl
  let h2 := pos h (eq120 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20011 (r : Model) : Yes (asgn r) (seeds 20011) :=
  moveClause r 20011 (sparseMask 0x2b252b27) (by decide +kernel) fun h =>
  let h0 := neg h (eq5805 r) rfl
  let h1 := neg h (eq5804 r) rfl
  h0.1 h1

theorem seed20012 (r : Model) : Yes (asgn r) (seeds 20012) :=
  moveClause r 20012 (sparseMask 0xadf2b27) (by decide +kernel) fun h =>
  let h0 := neg h (eq5805 r) rfl
  let h1 := neg h (eq1393 r) rfl
  h0.2.1 h1

theorem seed20013 (r : Model) : Yes (asgn r) (seeds 20013) :=
  moveClause r 20013 (sparseMask 0x5152b27) (by decide +kernel) fun h =>
  let h0 := neg h (eq5805 r) rfl
  let h1 := neg h (eq652 r) rfl
  h0.2.2 h1

theorem seed20014 (r : Model) : Yes (asgn r) (seeds 20014) :=
  moveClause r 20014 (sparseMask 0x5160ae02b262b28) (by decide +kernel) fun h =>
  let h0 := pos h (eq5805 r) rfl
  let h1 := pos h (eq5804 r) rfl
  let h2 := pos h (eq1393 r) rfl
  let h3 := pos h (eq652 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20015 (r : Model) : Yes (asgn r) (seeds 20015) :=
  moveClause r 20015 (sparseMask 0x11f2b29) (by decide +kernel) fun h =>
  let h0 := neg h (eq5806 r) rfl
  let h1 := neg h (eq145 r) rfl
  h0.1 h1

theorem seed20016 (r : Model) : Yes (asgn r) (seeds 20016) :=
  moveClause r 20016 (sparseMask 0xab2b29) (by decide +kernel) fun h =>
  let h0 := neg h (eq5806 r) rfl
  let h1 := neg h (eq87 r) rfl
  h0.2 h1

theorem seed20017 (r : Model) : Yes (asgn r) (seeds 20017) :=
  moveClause r 20017 (sparseMask 0xac01202b2a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5806 r) rfl
  let h1 := pos h (eq145 r) rfl
  let h2 := pos h (eq87 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20018 (r : Model) : Yes (asgn r) (seeds 20018) :=
  moveClause r 20018 (sparseMask 0x2b292b2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5807 r) rfl
  let h1 := neg h (eq5806 r) rfl
  h0.1 h1

theorem seed20019 (r : Model) : Yes (asgn r) (seeds 20019) :=
  moveClause r 20019 (sparseMask 0xaed2b2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5807 r) rfl
  let h1 := neg h (eq1400 r) rfl
  h0.2.1 h1

theorem seed20020 (r : Model) : Yes (asgn r) (seeds 20020) :=
  moveClause r 20020 (sparseMask 0x60f2b2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5807 r) rfl
  let h1 := neg h (eq777 r) rfl
  h0.2.2 h1

theorem seed20021 (r : Model) : Yes (asgn r) (seeds 20021) :=
  moveClause r 20021 (sparseMask 0x6100aee2b2a2b2c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5807 r) rfl
  let h1 := pos h (eq5806 r) rfl
  let h2 := pos h (eq1400 r) rfl
  let h3 := pos h (eq777 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20022 (r : Model) : Yes (asgn r) (seeds 20022) :=
  moveClause r 20022 (sparseMask 0x14b2b2d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5808 r) rfl
  let h1 := neg h (eq167 r) rfl
  h0.1 h1

theorem seed20023 (r : Model) : Yes (asgn r) (seeds 20023) :=
  moveClause r 20023 (sparseMask 0xb0014c2b2e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5808 r) rfl
  let h1 := pos h (eq167 r) rfl
  let h2 := pos h (eq89 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20024 (r : Model) : Yes (asgn r) (seeds 20024) :=
  moveClause r 20024 (sparseMask 0x2b2d2b2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5809 r) rfl
  let h1 := neg h (eq5808 r) rfl
  h0.1 h1

theorem seed20025 (r : Model) : Yes (asgn r) (seeds 20025) :=
  moveClause r 20025 (sparseMask 0xaf92b2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5809 r) rfl
  let h1 := neg h (eq1406 r) rfl
  h0.2.1 h1

theorem seed20026 (r : Model) : Yes (asgn r) (seeds 20026) :=
  moveClause r 20026 (sparseMask 0x6ed2b2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5809 r) rfl
  let h1 := neg h (eq888 r) rfl
  h0.2.2 h1

theorem seed20027 (r : Model) : Yes (asgn r) (seeds 20027) :=
  moveClause r 20027 (sparseMask 0x6ee0afa2b2e2b30) (by decide +kernel) fun h =>
  let h0 := pos h (eq5809 r) rfl
  let h1 := pos h (eq5808 r) rfl
  let h2 := pos h (eq1406 r) rfl
  let h3 := pos h (eq888 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20028 (r : Model) : Yes (asgn r) (seeds 20028) :=
  moveClause r 20028 (sparseMask 0x1752b31) (by decide +kernel) fun h =>
  let h0 := neg h (eq5810 r) rfl
  let h1 := neg h (eq188 r) rfl
  h0.1 h1

theorem seed20029 (r : Model) : Yes (asgn r) (seeds 20029) :=
  moveClause r 20029 (sparseMask 0xb72b31) (by decide +kernel) fun h =>
  let h0 := neg h (eq5810 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.2 h1

theorem seed20030 (r : Model) : Yes (asgn r) (seeds 20030) :=
  moveClause r 20030 (sparseMask 0xb801762b32) (by decide +kernel) fun h =>
  let h0 := pos h (eq5810 r) rfl
  let h1 := pos h (eq188 r) rfl
  let h2 := pos h (eq93 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20031 (r : Model) : Yes (asgn r) (seeds 20031) :=
  moveClause r 20031 (sparseMask 0x2b312b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq5811 r) rfl
  let h1 := neg h (eq5810 r) rfl
  h0.1 h1

theorem seed20032 (r : Model) : Yes (asgn r) (seeds 20032) :=
  moveClause r 20032 (sparseMask 0xb0b2b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq5811 r) rfl
  let h1 := neg h (eq1415 r) rfl
  h0.2.1 h1

theorem seed20033 (r : Model) : Yes (asgn r) (seeds 20033) :=
  moveClause r 20033 (sparseMask 0x86d2b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq5811 r) rfl
  let h1 := neg h (eq1080 r) rfl
  h0.2.2 h1

theorem seed20034 (r : Model) : Yes (asgn r) (seeds 20034) :=
  moveClause r 20034 (sparseMask 0x86e0b0c2b322b34) (by decide +kernel) fun h =>
  let h0 := pos h (eq5811 r) rfl
  let h1 := pos h (eq5810 r) rfl
  let h2 := pos h (eq1415 r) rfl
  let h3 := pos h (eq1080 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20035 (r : Model) : Yes (asgn r) (seeds 20035) :=
  moveClause r 20035 (sparseMask 0x1792b35) (by decide +kernel) fun h =>
  let h0 := neg h (eq5812 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.1 h1

theorem seed20036 (r : Model) : Yes (asgn r) (seeds 20036) :=
  moveClause r 20036 (sparseMask 0xbb2b35) (by decide +kernel) fun h =>
  let h0 := neg h (eq5812 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.2 h1

theorem seed20037 (r : Model) : Yes (asgn r) (seeds 20037) :=
  moveClause r 20037 (sparseMask 0xbc017a2b36) (by decide +kernel) fun h =>
  let h0 := pos h (eq5812 r) rfl
  let h1 := pos h (eq190 r) rfl
  let h2 := pos h (eq95 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20038 (r : Model) : Yes (asgn r) (seeds 20038) :=
  moveClause r 20038 (sparseMask 0x2b352b37) (by decide +kernel) fun h =>
  let h0 := neg h (eq5813 r) rfl
  let h1 := neg h (eq5812 r) rfl
  h0.1 h1

theorem seed20039 (r : Model) : Yes (asgn r) (seeds 20039) :=
  moveClause r 20039 (sparseMask 0xb112b37) (by decide +kernel) fun h =>
  let h0 := neg h (eq5813 r) rfl
  let h1 := neg h (eq1418 r) rfl
  h0.2.1 h1

theorem seed20040 (r : Model) : Yes (asgn r) (seeds 20040) :=
  moveClause r 20040 (sparseMask 0x9052b37) (by decide +kernel) fun h =>
  let h0 := neg h (eq5813 r) rfl
  let h1 := neg h (eq1156 r) rfl
  h0.2.2 h1

theorem seed20041 (r : Model) : Yes (asgn r) (seeds 20041) :=
  moveClause r 20041 (sparseMask 0x9060b122b362b38) (by decide +kernel) fun h =>
  let h0 := pos h (eq5813 r) rfl
  let h1 := pos h (eq5812 r) rfl
  let h2 := pos h (eq1418 r) rfl
  let h3 := pos h (eq1156 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20042 (r : Model) : Yes (asgn r) (seeds 20042) :=
  moveClause r 20042 (sparseMask 0x17d2b39) (by decide +kernel) fun h =>
  let h0 := neg h (eq5814 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed20043 (r : Model) : Yes (asgn r) (seeds 20043) :=
  moveClause r 20043 (sparseMask 0xbf2b39) (by decide +kernel) fun h =>
  let h0 := neg h (eq5814 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.2 h1

theorem seed20044 (r : Model) : Yes (asgn r) (seeds 20044) :=
  moveClause r 20044 (sparseMask 0xc0017e2b3a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5814 r) rfl
  let h1 := pos h (eq192 r) rfl
  let h2 := pos h (eq97 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20045 (r : Model) : Yes (asgn r) (seeds 20045) :=
  moveClause r 20045 (sparseMask 0x2b392b3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5815 r) rfl
  let h1 := neg h (eq5814 r) rfl
  h0.1 h1

theorem seed20046 (r : Model) : Yes (asgn r) (seeds 20046) :=
  moveClause r 20046 (sparseMask 0xb152b3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5815 r) rfl
  let h1 := neg h (eq1420 r) rfl
  h0.2.1 h1

theorem seed20047 (r : Model) : Yes (asgn r) (seeds 20047) :=
  moveClause r 20047 (sparseMask 0x9792b3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5815 r) rfl
  let h1 := neg h (eq1214 r) rfl
  h0.2.2 h1

theorem seed20048 (r : Model) : Yes (asgn r) (seeds 20048) :=
  moveClause r 20048 (sparseMask 0x97a0b162b3a2b3c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5815 r) rfl
  let h1 := pos h (eq5814 r) rfl
  let h2 := pos h (eq1420 r) rfl
  let h3 := pos h (eq1214 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20050 (r : Model) : Yes (asgn r) (seeds 20050) :=
  moveClause r 20050 (sparseMask 0xa72b3d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5816 r) rfl
  let h1 := neg h (eq85 r) rfl
  h0.1 h1

theorem seed20051 (r : Model) : Yes (asgn r) (seeds 20051) :=
  moveClause r 20051 (sparseMask 0x4e00a82b3e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5816 r) rfl
  let h1 := pos h (eq85 r) rfl
  let h2 := pos h (eq40 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20052 (r : Model) : Yes (asgn r) (seeds 20052) :=
  moveClause r 20052 (sparseMask 0x2b3d2b3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5817 r) rfl
  let h1 := neg h (eq5816 r) rfl
  h0.1 h1

theorem seed20053 (r : Model) : Yes (asgn r) (seeds 20053) :=
  moveClause r 20053 (sparseMask 0x9e92b3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5817 r) rfl
  let h1 := neg h (eq1270 r) rfl
  h0.2.1 h1

theorem seed20054 (r : Model) : Yes (asgn r) (seeds 20054) :=
  moveClause r 20054 (sparseMask 0x512b3f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5817 r) rfl
  let h1 := neg h (eq42 r) rfl
  h0.2.2 h1

theorem seed20055 (r : Model) : Yes (asgn r) (seeds 20055) :=
  moveClause r 20055 (sparseMask 0x5209ea2b3e2b40) (by decide +kernel) fun h =>
  let h0 := pos h (eq5817 r) rfl
  let h1 := pos h (eq5816 r) rfl
  let h2 := pos h (eq1270 r) rfl
  let h3 := pos h (eq42 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20056 (r : Model) : Yes (asgn r) (seeds 20056) :=
  moveClause r 20056 (sparseMask 0x2272b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq5818 r) rfl
  let h1 := neg h (eq277 r) rfl
  h0.1 h1

theorem seed20057 (r : Model) : Yes (asgn r) (seeds 20057) :=
  moveClause r 20057 (sparseMask 0x1c02282b42) (by decide +kernel) fun h =>
  let h0 := pos h (eq5818 r) rfl
  let h1 := pos h (eq277 r) rfl
  let h2 := pos h (eq15 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20058 (r : Model) : Yes (asgn r) (seeds 20058) :=
  moveClause r 20058 (sparseMask 0x2b412b43) (by decide +kernel) fun h =>
  let h0 := neg h (eq5819 r) rfl
  let h1 := neg h (eq5818 r) rfl
  h0.1 h1

theorem seed20059 (r : Model) : Yes (asgn r) (seeds 20059) :=
  moveClause r 20059 (sparseMask 0xac32b43) (by decide +kernel) fun h =>
  let h0 := neg h (eq5819 r) rfl
  let h1 := neg h (eq1379 r) rfl
  h0.2.1 h1

theorem seed20060 (r : Model) : Yes (asgn r) (seeds 20060) :=
  moveClause r 20060 (sparseMask 0x1f12b43) (by decide +kernel) fun h =>
  let h0 := neg h (eq5819 r) rfl
  let h1 := neg h (eq250 r) rfl
  h0.2.2 h1

theorem seed20061 (r : Model) : Yes (asgn r) (seeds 20061) :=
  moveClause r 20061 (sparseMask 0x1f20ac42b422b44) (by decide +kernel) fun h =>
  let h0 := pos h (eq5819 r) rfl
  let h1 := pos h (eq5818 r) rfl
  let h2 := pos h (eq1379 r) rfl
  let h3 := pos h (eq250 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20062 (r : Model) : Yes (asgn r) (seeds 20062) :=
  moveClause r 20062 (sparseMask 0x3352b45) (by decide +kernel) fun h =>
  let h0 := neg h (eq5820 r) rfl
  let h1 := neg h (eq412 r) rfl
  h0.1 h1

theorem seed20063 (r : Model) : Yes (asgn r) (seeds 20063) :=
  moveClause r 20063 (sparseMask 0x7e03362b46) (by decide +kernel) fun h =>
  let h0 := pos h (eq5820 r) rfl
  let h1 := pos h (eq412 r) rfl
  let h2 := pos h (eq64 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20064 (r : Model) : Yes (asgn r) (seeds 20064) :=
  moveClause r 20064 (sparseMask 0x2b452b47) (by decide +kernel) fun h =>
  let h0 := neg h (eq5821 r) rfl
  let h1 := neg h (eq5820 r) rfl
  h0.1 h1

theorem seed20065 (r : Model) : Yes (asgn r) (seeds 20065) :=
  moveClause r 20065 (sparseMask 0xad12b47) (by decide +kernel) fun h =>
  let h0 := neg h (eq5821 r) rfl
  let h1 := neg h (eq1386 r) rfl
  h0.2.1 h1

theorem seed20066 (r : Model) : Yes (asgn r) (seeds 20066) :=
  moveClause r 20066 (sparseMask 0x3052b47) (by decide +kernel) fun h =>
  let h0 := neg h (eq5821 r) rfl
  let h1 := neg h (eq388 r) rfl
  h0.2.2 h1

theorem seed20067 (r : Model) : Yes (asgn r) (seeds 20067) :=
  moveClause r 20067 (sparseMask 0x3060ad22b462b48) (by decide +kernel) fun h =>
  let h0 := pos h (eq5821 r) rfl
  let h1 := pos h (eq5820 r) rfl
  let h2 := pos h (eq1386 r) rfl
  let h3 := pos h (eq388 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20068 (r : Model) : Yes (asgn r) (seeds 20068) :=
  moveClause r 20068 (sparseMask 0x45f2b49) (by decide +kernel) fun h =>
  let h0 := neg h (eq5822 r) rfl
  let h1 := neg h (eq561 r) rfl
  h0.1 h1

theorem seed20069 (r : Model) : Yes (asgn r) (seeds 20069) :=
  moveClause r 20069 (sparseMask 0xf12b49) (by decide +kernel) fun h =>
  let h0 := neg h (eq5822 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.2 h1

theorem seed20070 (r : Model) : Yes (asgn r) (seeds 20070) :=
  moveClause r 20070 (sparseMask 0xf204602b4a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5822 r) rfl
  let h1 := pos h (eq561 r) rfl
  let h2 := pos h (eq122 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20071 (r : Model) : Yes (asgn r) (seeds 20071) :=
  moveClause r 20071 (sparseMask 0x2b492b4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5823 r) rfl
  let h1 := neg h (eq5822 r) rfl
  h0.1 h1

theorem seed20072 (r : Model) : Yes (asgn r) (seeds 20072) :=
  moveClause r 20072 (sparseMask 0xadf2b4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5823 r) rfl
  let h1 := neg h (eq1393 r) rfl
  h0.2.1 h1

theorem seed20073 (r : Model) : Yes (asgn r) (seeds 20073) :=
  moveClause r 20073 (sparseMask 0x51b2b4b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5823 r) rfl
  let h1 := neg h (eq655 r) rfl
  h0.2.2 h1

theorem seed20074 (r : Model) : Yes (asgn r) (seeds 20074) :=
  moveClause r 20074 (sparseMask 0x51c0ae02b4a2b4c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5823 r) rfl
  let h1 := pos h (eq5822 r) rfl
  let h2 := pos h (eq1393 r) rfl
  let h3 := pos h (eq655 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20075 (r : Model) : Yes (asgn r) (seeds 20075) :=
  moveClause r 20075 (sparseMask 0x1232b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5824 r) rfl
  let h1 := neg h (eq147 r) rfl
  h0.1 h1

theorem seed20076 (r : Model) : Yes (asgn r) (seeds 20076) :=
  moveClause r 20076 (sparseMask 0xab2b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5824 r) rfl
  let h1 := neg h (eq87 r) rfl
  h0.2 h1

theorem seed20077 (r : Model) : Yes (asgn r) (seeds 20077) :=
  moveClause r 20077 (sparseMask 0xac01242b4e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5824 r) rfl
  let h1 := pos h (eq147 r) rfl
  let h2 := pos h (eq87 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20078 (r : Model) : Yes (asgn r) (seeds 20078) :=
  moveClause r 20078 (sparseMask 0x2b4d2b4f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5825 r) rfl
  let h1 := neg h (eq5824 r) rfl
  h0.1 h1

theorem seed20079 (r : Model) : Yes (asgn r) (seeds 20079) :=
  moveClause r 20079 (sparseMask 0xaed2b4f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5825 r) rfl
  let h1 := neg h (eq1400 r) rfl
  h0.2.1 h1

theorem seed20080 (r : Model) : Yes (asgn r) (seeds 20080) :=
  moveClause r 20080 (sparseMask 0x6152b4f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5825 r) rfl
  let h1 := neg h (eq780 r) rfl
  h0.2.2 h1

theorem seed20081 (r : Model) : Yes (asgn r) (seeds 20081) :=
  moveClause r 20081 (sparseMask 0x6160aee2b4e2b50) (by decide +kernel) fun h =>
  let h0 := pos h (eq5825 r) rfl
  let h1 := pos h (eq5824 r) rfl
  let h2 := pos h (eq1400 r) rfl
  let h3 := pos h (eq780 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20082 (r : Model) : Yes (asgn r) (seeds 20082) :=
  moveClause r 20082 (sparseMask 0x14f2b51) (by decide +kernel) fun h =>
  let h0 := neg h (eq5826 r) rfl
  let h1 := neg h (eq169 r) rfl
  h0.1 h1

theorem seed20083 (r : Model) : Yes (asgn r) (seeds 20083) :=
  moveClause r 20083 (sparseMask 0xb001502b52) (by decide +kernel) fun h =>
  let h0 := pos h (eq5826 r) rfl
  let h1 := pos h (eq169 r) rfl
  let h2 := pos h (eq89 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20084 (r : Model) : Yes (asgn r) (seeds 20084) :=
  moveClause r 20084 (sparseMask 0x2b512b53) (by decide +kernel) fun h =>
  let h0 := neg h (eq5827 r) rfl
  let h1 := neg h (eq5826 r) rfl
  h0.1 h1

theorem seed20085 (r : Model) : Yes (asgn r) (seeds 20085) :=
  moveClause r 20085 (sparseMask 0xaf92b53) (by decide +kernel) fun h =>
  let h0 := neg h (eq5827 r) rfl
  let h1 := neg h (eq1406 r) rfl
  h0.2.1 h1

theorem seed20086 (r : Model) : Yes (asgn r) (seeds 20086) :=
  moveClause r 20086 (sparseMask 0x6f32b53) (by decide +kernel) fun h =>
  let h0 := neg h (eq5827 r) rfl
  let h1 := neg h (eq891 r) rfl
  h0.2.2 h1

theorem seed20087 (r : Model) : Yes (asgn r) (seeds 20087) :=
  moveClause r 20087 (sparseMask 0x6f40afa2b522b54) (by decide +kernel) fun h =>
  let h0 := pos h (eq5827 r) rfl
  let h1 := pos h (eq5826 r) rfl
  let h2 := pos h (eq1406 r) rfl
  let h3 := pos h (eq891 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20088 (r : Model) : Yes (asgn r) (seeds 20088) :=
  moveClause r 20088 (sparseMask 0x1752b55) (by decide +kernel) fun h =>
  let h0 := neg h (eq5828 r) rfl
  let h1 := neg h (eq188 r) rfl
  h0.1 h1

theorem seed20089 (r : Model) : Yes (asgn r) (seeds 20089) :=
  moveClause r 20089 (sparseMask 0xb32b55) (by decide +kernel) fun h =>
  let h0 := neg h (eq5828 r) rfl
  let h1 := neg h (eq91 r) rfl
  h0.2 h1

theorem seed20090 (r : Model) : Yes (asgn r) (seeds 20090) :=
  moveClause r 20090 (sparseMask 0xb401762b56) (by decide +kernel) fun h =>
  let h0 := pos h (eq5828 r) rfl
  let h1 := pos h (eq188 r) rfl
  let h2 := pos h (eq91 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20091 (r : Model) : Yes (asgn r) (seeds 20091) :=
  moveClause r 20091 (sparseMask 0x2b552b57) (by decide +kernel) fun h =>
  let h0 := neg h (eq5829 r) rfl
  let h1 := neg h (eq5828 r) rfl
  h0.1 h1

theorem seed20092 (r : Model) : Yes (asgn r) (seeds 20092) :=
  moveClause r 20092 (sparseMask 0xb032b57) (by decide +kernel) fun h =>
  let h0 := neg h (eq5829 r) rfl
  let h1 := neg h (eq1411 r) rfl
  h0.2.1 h1

theorem seed20093 (r : Model) : Yes (asgn r) (seeds 20093) :=
  moveClause r 20093 (sparseMask 0x7bb2b57) (by decide +kernel) fun h =>
  let h0 := neg h (eq5829 r) rfl
  let h1 := neg h (eq991 r) rfl
  h0.2.2 h1

theorem seed20094 (r : Model) : Yes (asgn r) (seeds 20094) :=
  moveClause r 20094 (sparseMask 0x7bc0b042b562b58) (by decide +kernel) fun h =>
  let h0 := pos h (eq5829 r) rfl
  let h1 := pos h (eq5828 r) rfl
  let h2 := pos h (eq1411 r) rfl
  let h3 := pos h (eq991 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20095 (r : Model) : Yes (asgn r) (seeds 20095) :=
  moveClause r 20095 (sparseMask 0x1992b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq5830 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed20096 (r : Model) : Yes (asgn r) (seeds 20096) :=
  moveClause r 20096 (sparseMask 0xbb2b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq5830 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.2 h1

theorem seed20097 (r : Model) : Yes (asgn r) (seeds 20097) :=
  moveClause r 20097 (sparseMask 0xbc019a2b5a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5830 r) rfl
  let h1 := pos h (eq206 r) rfl
  let h2 := pos h (eq95 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20098 (r : Model) : Yes (asgn r) (seeds 20098) :=
  moveClause r 20098 (sparseMask 0x2b592b5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5831 r) rfl
  let h1 := neg h (eq5830 r) rfl
  h0.1 h1

theorem seed20099 (r : Model) : Yes (asgn r) (seeds 20099) :=
  moveClause r 20099 (sparseMask 0xb112b5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5831 r) rfl
  let h1 := neg h (eq1418 r) rfl
  h0.2.1 h1

theorem seed20100 (r : Model) : Yes (asgn r) (seeds 20100) :=
  moveClause r 20100 (sparseMask 0x9092b5b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5831 r) rfl
  let h1 := neg h (eq1158 r) rfl
  h0.2.2 h1

theorem seed20101 (r : Model) : Yes (asgn r) (seeds 20101) :=
  moveClause r 20101 (sparseMask 0x90a0b122b5a2b5c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5831 r) rfl
  let h1 := pos h (eq5830 r) rfl
  let h2 := pos h (eq1418 r) rfl
  let h3 := pos h (eq1158 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20102 (r : Model) : Yes (asgn r) (seeds 20102) :=
  moveClause r 20102 (sparseMask 0x19d2b5d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5832 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed20103 (r : Model) : Yes (asgn r) (seeds 20103) :=
  moveClause r 20103 (sparseMask 0xbf2b5d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5832 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.2 h1

theorem seed20104 (r : Model) : Yes (asgn r) (seeds 20104) :=
  moveClause r 20104 (sparseMask 0xc0019e2b5e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5832 r) rfl
  let h1 := pos h (eq208 r) rfl
  let h2 := pos h (eq97 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20105 (r : Model) : Yes (asgn r) (seeds 20105) :=
  moveClause r 20105 (sparseMask 0x2b5d2b5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5833 r) rfl
  let h1 := neg h (eq5832 r) rfl
  h0.1 h1

theorem seed20106 (r : Model) : Yes (asgn r) (seeds 20106) :=
  moveClause r 20106 (sparseMask 0xb152b5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5833 r) rfl
  let h1 := neg h (eq1420 r) rfl
  h0.2.1 h1

theorem seed20107 (r : Model) : Yes (asgn r) (seeds 20107) :=
  moveClause r 20107 (sparseMask 0x97d2b5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5833 r) rfl
  let h1 := neg h (eq1216 r) rfl
  h0.2.2 h1

theorem seed20108 (r : Model) : Yes (asgn r) (seeds 20108) :=
  moveClause r 20108 (sparseMask 0x97e0b162b5e2b60) (by decide +kernel) fun h =>
  let h0 := pos h (eq5833 r) rfl
  let h1 := pos h (eq5832 r) rfl
  let h2 := pos h (eq1420 r) rfl
  let h3 := pos h (eq1216 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20110 (r : Model) : Yes (asgn r) (seeds 20110) :=
  moveClause r 20110 (sparseMask 0xa72b61) (by decide +kernel) fun h =>
  let h0 := neg h (eq5834 r) rfl
  let h1 := neg h (eq85 r) rfl
  h0.1 h1

theorem seed20111 (r : Model) : Yes (asgn r) (seeds 20111) :=
  moveClause r 20111 (sparseMask 0x572b61) (by decide +kernel) fun h =>
  let h0 := neg h (eq5834 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.2 h1

theorem seed20112 (r : Model) : Yes (asgn r) (seeds 20112) :=
  moveClause r 20112 (sparseMask 0x5800a82b62) (by decide +kernel) fun h =>
  let h0 := pos h (eq5834 r) rfl
  let h1 := pos h (eq85 r) rfl
  let h2 := pos h (eq45 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20113 (r : Model) : Yes (asgn r) (seeds 20113) :=
  moveClause r 20113 (sparseMask 0x2b612b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq5835 r) rfl
  let h1 := neg h (eq5834 r) rfl
  h0.1 h1

theorem seed20114 (r : Model) : Yes (asgn r) (seeds 20114) :=
  moveClause r 20114 (sparseMask 0x9e92b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq5835 r) rfl
  let h1 := neg h (eq1270 r) rfl
  h0.2.1 h1

theorem seed20115 (r : Model) : Yes (asgn r) (seeds 20115) :=
  moveClause r 20115 (sparseMask 0x5b2b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq5835 r) rfl
  let h1 := neg h (eq47 r) rfl
  h0.2.2 h1

theorem seed20116 (r : Model) : Yes (asgn r) (seeds 20116) :=
  moveClause r 20116 (sparseMask 0x5c09ea2b622b64) (by decide +kernel) fun h =>
  let h0 := pos h (eq5835 r) rfl
  let h1 := pos h (eq5834 r) rfl
  let h2 := pos h (eq1270 r) rfl
  let h3 := pos h (eq47 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20117 (r : Model) : Yes (asgn r) (seeds 20117) :=
  moveClause r 20117 (sparseMask 0x2272b65) (by decide +kernel) fun h =>
  let h0 := neg h (eq5836 r) rfl
  let h1 := neg h (eq277 r) rfl
  h0.1 h1

theorem seed20118 (r : Model) : Yes (asgn r) (seeds 20118) :=
  moveClause r 20118 (sparseMask 0x2202282b66) (by decide +kernel) fun h =>
  let h0 := pos h (eq5836 r) rfl
  let h1 := pos h (eq277 r) rfl
  let h2 := pos h (eq18 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20119 (r : Model) : Yes (asgn r) (seeds 20119) :=
  moveClause r 20119 (sparseMask 0x2b652b67) (by decide +kernel) fun h =>
  let h0 := neg h (eq5837 r) rfl
  let h1 := neg h (eq5836 r) rfl
  h0.1 h1

theorem seed20120 (r : Model) : Yes (asgn r) (seeds 20120) :=
  moveClause r 20120 (sparseMask 0xac32b67) (by decide +kernel) fun h =>
  let h0 := neg h (eq5837 r) rfl
  let h1 := neg h (eq1379 r) rfl
  h0.2.1 h1

theorem seed20121 (r : Model) : Yes (asgn r) (seeds 20121) :=
  moveClause r 20121 (sparseMask 0x1f72b67) (by decide +kernel) fun h =>
  let h0 := neg h (eq5837 r) rfl
  let h1 := neg h (eq253 r) rfl
  h0.2.2 h1

theorem seed20122 (r : Model) : Yes (asgn r) (seeds 20122) :=
  moveClause r 20122 (sparseMask 0x1f80ac42b662b68) (by decide +kernel) fun h =>
  let h0 := pos h (eq5837 r) rfl
  let h1 := pos h (eq5836 r) rfl
  let h2 := pos h (eq1379 r) rfl
  let h3 := pos h (eq253 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20123 (r : Model) : Yes (asgn r) (seeds 20123) :=
  moveClause r 20123 (sparseMask 0x3352b69) (by decide +kernel) fun h =>
  let h0 := neg h (eq5838 r) rfl
  let h1 := neg h (eq412 r) rfl
  h0.1 h1

theorem seed20124 (r : Model) : Yes (asgn r) (seeds 20124) :=
  moveClause r 20124 (sparseMask 0x8203362b6a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5838 r) rfl
  let h1 := pos h (eq412 r) rfl
  let h2 := pos h (eq66 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20125 (r : Model) : Yes (asgn r) (seeds 20125) :=
  moveClause r 20125 (sparseMask 0x2b692b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5839 r) rfl
  let h1 := neg h (eq5838 r) rfl
  h0.1 h1

theorem seed20126 (r : Model) : Yes (asgn r) (seeds 20126) :=
  moveClause r 20126 (sparseMask 0xad12b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5839 r) rfl
  let h1 := neg h (eq1386 r) rfl
  h0.2.1 h1

theorem seed20127 (r : Model) : Yes (asgn r) (seeds 20127) :=
  moveClause r 20127 (sparseMask 0x30b2b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5839 r) rfl
  let h1 := neg h (eq391 r) rfl
  h0.2.2 h1

theorem seed20128 (r : Model) : Yes (asgn r) (seeds 20128) :=
  moveClause r 20128 (sparseMask 0x30c0ad22b6a2b6c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5839 r) rfl
  let h1 := pos h (eq5838 r) rfl
  let h2 := pos h (eq1386 r) rfl
  let h3 := pos h (eq391 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20129 (r : Model) : Yes (asgn r) (seeds 20129) :=
  moveClause r 20129 (sparseMask 0x45f2b6d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5840 r) rfl
  let h1 := neg h (eq561 r) rfl
  h0.1 h1

theorem seed20130 (r : Model) : Yes (asgn r) (seeds 20130) :=
  moveClause r 20130 (sparseMask 0xf52b6d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5840 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.2 h1

theorem seed20131 (r : Model) : Yes (asgn r) (seeds 20131) :=
  moveClause r 20131 (sparseMask 0xf604602b6e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5840 r) rfl
  let h1 := pos h (eq561 r) rfl
  let h2 := pos h (eq124 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20132 (r : Model) : Yes (asgn r) (seeds 20132) :=
  moveClause r 20132 (sparseMask 0x2b6d2b6f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5841 r) rfl
  let h1 := neg h (eq5840 r) rfl
  h0.1 h1

theorem seed20133 (r : Model) : Yes (asgn r) (seeds 20133) :=
  moveClause r 20133 (sparseMask 0xadf2b6f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5841 r) rfl
  let h1 := neg h (eq1393 r) rfl
  h0.2.1 h1

theorem seed20134 (r : Model) : Yes (asgn r) (seeds 20134) :=
  moveClause r 20134 (sparseMask 0x5212b6f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5841 r) rfl
  let h1 := neg h (eq658 r) rfl
  h0.2.2 h1

theorem seed20135 (r : Model) : Yes (asgn r) (seeds 20135) :=
  moveClause r 20135 (sparseMask 0x5220ae02b6e2b70) (by decide +kernel) fun h =>
  let h0 := pos h (eq5841 r) rfl
  let h1 := pos h (eq5840 r) rfl
  let h2 := pos h (eq1393 r) rfl
  let h3 := pos h (eq658 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20136 (r : Model) : Yes (asgn r) (seeds 20136) :=
  moveClause r 20136 (sparseMask 0x1272b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq5842 r) rfl
  let h1 := neg h (eq149 r) rfl
  h0.1 h1

theorem seed20137 (r : Model) : Yes (asgn r) (seeds 20137) :=
  moveClause r 20137 (sparseMask 0xab2b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq5842 r) rfl
  let h1 := neg h (eq87 r) rfl
  h0.2 h1

theorem seed20138 (r : Model) : Yes (asgn r) (seeds 20138) :=
  moveClause r 20138 (sparseMask 0xac01282b72) (by decide +kernel) fun h =>
  let h0 := pos h (eq5842 r) rfl
  let h1 := pos h (eq149 r) rfl
  let h2 := pos h (eq87 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20139 (r : Model) : Yes (asgn r) (seeds 20139) :=
  moveClause r 20139 (sparseMask 0x2b712b73) (by decide +kernel) fun h =>
  let h0 := neg h (eq5843 r) rfl
  let h1 := neg h (eq5842 r) rfl
  h0.1 h1

theorem seed20140 (r : Model) : Yes (asgn r) (seeds 20140) :=
  moveClause r 20140 (sparseMask 0xaed2b73) (by decide +kernel) fun h =>
  let h0 := neg h (eq5843 r) rfl
  let h1 := neg h (eq1400 r) rfl
  h0.2.1 h1

theorem seed20141 (r : Model) : Yes (asgn r) (seeds 20141) :=
  moveClause r 20141 (sparseMask 0x61b2b73) (by decide +kernel) fun h =>
  let h0 := neg h (eq5843 r) rfl
  let h1 := neg h (eq783 r) rfl
  h0.2.2 h1

theorem seed20142 (r : Model) : Yes (asgn r) (seeds 20142) :=
  moveClause r 20142 (sparseMask 0x61c0aee2b722b74) (by decide +kernel) fun h =>
  let h0 := pos h (eq5843 r) rfl
  let h1 := pos h (eq5842 r) rfl
  let h2 := pos h (eq1400 r) rfl
  let h3 := pos h (eq783 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20143 (r : Model) : Yes (asgn r) (seeds 20143) :=
  moveClause r 20143 (sparseMask 0x1532b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq5844 r) rfl
  let h1 := neg h (eq171 r) rfl
  h0.1 h1

theorem seed20144 (r : Model) : Yes (asgn r) (seeds 20144) :=
  moveClause r 20144 (sparseMask 0xaf2b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq5844 r) rfl
  let h1 := neg h (eq89 r) rfl
  h0.2 h1

theorem seed20145 (r : Model) : Yes (asgn r) (seeds 20145) :=
  moveClause r 20145 (sparseMask 0xb001542b76) (by decide +kernel) fun h =>
  let h0 := pos h (eq5844 r) rfl
  let h1 := pos h (eq171 r) rfl
  let h2 := pos h (eq89 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20146 (r : Model) : Yes (asgn r) (seeds 20146) :=
  moveClause r 20146 (sparseMask 0x2b752b77) (by decide +kernel) fun h =>
  let h0 := neg h (eq5845 r) rfl
  let h1 := neg h (eq5844 r) rfl
  h0.1 h1

theorem seed20147 (r : Model) : Yes (asgn r) (seeds 20147) :=
  moveClause r 20147 (sparseMask 0xaf92b77) (by decide +kernel) fun h =>
  let h0 := neg h (eq5845 r) rfl
  let h1 := neg h (eq1406 r) rfl
  h0.2.1 h1

theorem seed20148 (r : Model) : Yes (asgn r) (seeds 20148) :=
  moveClause r 20148 (sparseMask 0x6f92b77) (by decide +kernel) fun h =>
  let h0 := neg h (eq5845 r) rfl
  let h1 := neg h (eq894 r) rfl
  h0.2.2 h1

theorem seed20149 (r : Model) : Yes (asgn r) (seeds 20149) :=
  moveClause r 20149 (sparseMask 0x6fa0afa2b762b78) (by decide +kernel) fun h =>
  let h0 := pos h (eq5845 r) rfl
  let h1 := pos h (eq5844 r) rfl
  let h2 := pos h (eq1406 r) rfl
  let h3 := pos h (eq894 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20150 (r : Model) : Yes (asgn r) (seeds 20150) :=
  moveClause r 20150 (sparseMask 0x1792b79) (by decide +kernel) fun h =>
  let h0 := neg h (eq5846 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.1 h1

theorem seed20151 (r : Model) : Yes (asgn r) (seeds 20151) :=
  moveClause r 20151 (sparseMask 0xb32b79) (by decide +kernel) fun h =>
  let h0 := neg h (eq5846 r) rfl
  let h1 := neg h (eq91 r) rfl
  h0.2 h1

theorem seed20152 (r : Model) : Yes (asgn r) (seeds 20152) :=
  moveClause r 20152 (sparseMask 0xb4017a2b7a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5846 r) rfl
  let h1 := pos h (eq190 r) rfl
  let h2 := pos h (eq91 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20153 (r : Model) : Yes (asgn r) (seeds 20153) :=
  moveClause r 20153 (sparseMask 0x2b792b7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5847 r) rfl
  let h1 := neg h (eq5846 r) rfl
  h0.1 h1

theorem seed20154 (r : Model) : Yes (asgn r) (seeds 20154) :=
  moveClause r 20154 (sparseMask 0xb032b7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5847 r) rfl
  let h1 := neg h (eq1411 r) rfl
  h0.2.1 h1

theorem seed20155 (r : Model) : Yes (asgn r) (seeds 20155) :=
  moveClause r 20155 (sparseMask 0x7c12b7b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5847 r) rfl
  let h1 := neg h (eq994 r) rfl
  h0.2.2 h1

theorem seed20156 (r : Model) : Yes (asgn r) (seeds 20156) :=
  moveClause r 20156 (sparseMask 0x7c20b042b7a2b7c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5847 r) rfl
  let h1 := pos h (eq5846 r) rfl
  let h2 := pos h (eq1411 r) rfl
  let h3 := pos h (eq994 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed20157 (r : Model) : Yes (asgn r) (seeds 20157) :=
  moveClause r 20157 (sparseMask 0x1992b7d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5848 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed20158 (r : Model) : Yes (asgn r) (seeds 20158) :=
  moveClause r 20158 (sparseMask 0xb72b7d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5848 r) rfl
  let h1 := neg h (eq93 r) rfl
  h0.2 h1

theorem seed20159 (r : Model) : Yes (asgn r) (seeds 20159) :=
  moveClause r 20159 (sparseMask 0xb8019a2b7e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5848 r) rfl
  let h1 := pos h (eq206 r) rfl
  let h2 := pos h (eq93 r) rfl
  h0 ⟨h1,h2⟩

end ElevenFiveSAT
