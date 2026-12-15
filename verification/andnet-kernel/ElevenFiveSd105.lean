import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed18900 (r : Model) : Yes (asgn r) (seeds 18900) :=
  moveClause r 18900 (sparseMask 0x212889) (by decide +kernel) fun h =>
  let h0 := neg h (eq5470 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.2 h1

theorem seed18901 (r : Model) : Yes (asgn r) (seeds 18901) :=
  moveClause r 18901 (sparseMask 0x2200bc288a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5470 r) rfl
  let h1 := pos h (eq95 r) rfl
  let h2 := pos h (eq18 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18902 (r : Model) : Yes (asgn r) (seeds 18902) :=
  moveClause r 18902 (sparseMask 0x2889288b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5471 r) rfl
  let h1 := neg h (eq5470 r) rfl
  h0.1 h1

theorem seed18903 (r : Model) : Yes (asgn r) (seeds 18903) :=
  moveClause r 18903 (sparseMask 0xb11288b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5471 r) rfl
  let h1 := neg h (eq1418 r) rfl
  h0.2.1 h1

theorem seed18904 (r : Model) : Yes (asgn r) (seeds 18904) :=
  moveClause r 18904 (sparseMask 0xa49288b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5471 r) rfl
  let h1 := neg h (eq1318 r) rfl
  h0.2.2 h1

theorem seed18905 (r : Model) : Yes (asgn r) (seeds 18905) :=
  moveClause r 18905 (sparseMask 0xa4a0b12288a288c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5471 r) rfl
  let h1 := pos h (eq5470 r) rfl
  let h2 := pos h (eq1418 r) rfl
  let h3 := pos h (eq1318 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18906 (r : Model) : Yes (asgn r) (seeds 18906) :=
  moveClause r 18906 (sparseMask 0xbf288d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5472 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed18907 (r : Model) : Yes (asgn r) (seeds 18907) :=
  moveClause r 18907 (sparseMask 0x27288d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5472 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.2 h1

theorem seed18908 (r : Model) : Yes (asgn r) (seeds 18908) :=
  moveClause r 18908 (sparseMask 0x2800c0288e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5472 r) rfl
  let h1 := pos h (eq97 r) rfl
  let h2 := pos h (eq21 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18909 (r : Model) : Yes (asgn r) (seeds 18909) :=
  moveClause r 18909 (sparseMask 0x288d288f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5473 r) rfl
  let h1 := neg h (eq5472 r) rfl
  h0.1 h1

theorem seed18910 (r : Model) : Yes (asgn r) (seeds 18910) :=
  moveClause r 18910 (sparseMask 0xb15288f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5473 r) rfl
  let h1 := neg h (eq1420 r) rfl
  h0.2.1 h1

theorem seed18911 (r : Model) : Yes (asgn r) (seeds 18911) :=
  moveClause r 18911 (sparseMask 0xa4d288f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5473 r) rfl
  let h1 := neg h (eq1320 r) rfl
  h0.2.2 h1

theorem seed18912 (r : Model) : Yes (asgn r) (seeds 18912) :=
  moveClause r 18912 (sparseMask 0xa4e0b16288e2890) (by decide +kernel) fun h =>
  let h0 := pos h (eq5473 r) rfl
  let h1 := pos h (eq5472 r) rfl
  let h2 := pos h (eq1420 r) rfl
  let h3 := pos h (eq1320 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18914 (r : Model) : Yes (asgn r) (seeds 18914) :=
  moveClause r 18914 (sparseMask 0x32891) (by decide +kernel) fun h =>
  let h0 := neg h (eq5474 r) rfl
  let h1 := neg h (eq3 r) rfl
  h0.2 h1

theorem seed18915 (r : Model) : Yes (asgn r) (seeds 18915) :=
  moveClause r 18915 (sparseMask 0xa4f2893) (by decide +kernel) fun h =>
  let h0 := neg h (eq5475 r) rfl
  let h1 := neg h (eq1321 r) rfl
  h0.2.1 h1

theorem seed18916 (r : Model) : Yes (asgn r) (seeds 18916) :=
  moveClause r 18916 (sparseMask 0x9fd2893) (by decide +kernel) fun h =>
  let h0 := neg h (eq5475 r) rfl
  let h1 := neg h (eq1280 r) rfl
  h0.2.2 h1

theorem seed18917 (r : Model) : Yes (asgn r) (seeds 18917) :=
  moveClause r 18917 (sparseMask 0x9fe0a5028922894) (by decide +kernel) fun h =>
  let h0 := pos h (eq5475 r) rfl
  let h1 := pos h (eq5474 r) rfl
  let h2 := pos h (eq1321 r) rfl
  let h3 := pos h (eq1280 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18918 (r : Model) : Yes (asgn r) (seeds 18918) :=
  moveClause r 18918 (sparseMask 0x3572895) (by decide +kernel) fun h =>
  let h0 := neg h (eq5476 r) rfl
  let h1 := neg h (eq429 r) rfl
  h0.1 h1

theorem seed18919 (r : Model) : Yes (asgn r) (seeds 18919) :=
  moveClause r 18919 (sparseMask 0x2052895) (by decide +kernel) fun h =>
  let h0 := neg h (eq5476 r) rfl
  let h1 := neg h (eq260 r) rfl
  h0.2 h1

theorem seed18920 (r : Model) : Yes (asgn r) (seeds 18920) :=
  moveClause r 18920 (sparseMask 0x20603582896) (by decide +kernel) fun h =>
  let h0 := pos h (eq5476 r) rfl
  let h1 := pos h (eq429 r) rfl
  let h2 := pos h (eq260 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18921 (r : Model) : Yes (asgn r) (seeds 18921) :=
  moveClause r 18921 (sparseMask 0x28952897) (by decide +kernel) fun h =>
  let h0 := neg h (eq5477 r) rfl
  let h1 := neg h (eq5476 r) rfl
  h0.1 h1

theorem seed18922 (r : Model) : Yes (asgn r) (seeds 18922) :=
  moveClause r 18922 (sparseMask 0xb332897) (by decide +kernel) fun h =>
  let h0 := neg h (eq5477 r) rfl
  let h1 := neg h (eq1435 r) rfl
  h0.2.1 h1

theorem seed18923 (r : Model) : Yes (asgn r) (seeds 18923) :=
  moveClause r 18923 (sparseMask 0x9e32897) (by decide +kernel) fun h =>
  let h0 := neg h (eq5477 r) rfl
  let h1 := neg h (eq1267 r) rfl
  h0.2.2 h1

theorem seed18924 (r : Model) : Yes (asgn r) (seeds 18924) :=
  moveClause r 18924 (sparseMask 0x9e40b3428962898) (by decide +kernel) fun h =>
  let h0 := pos h (eq5477 r) rfl
  let h1 := pos h (eq5476 r) rfl
  let h2 := pos h (eq1435 r) rfl
  let h3 := pos h (eq1267 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18925 (r : Model) : Yes (asgn r) (seeds 18925) :=
  moveClause r 18925 (sparseMask 0x45f2899) (by decide +kernel) fun h =>
  let h0 := neg h (eq5478 r) rfl
  let h1 := neg h (eq561 r) rfl
  h0.1 h1

theorem seed18926 (r : Model) : Yes (asgn r) (seeds 18926) :=
  moveClause r 18926 (sparseMask 0x2272899) (by decide +kernel) fun h =>
  let h0 := neg h (eq5478 r) rfl
  let h1 := neg h (eq277 r) rfl
  h0.2 h1

theorem seed18927 (r : Model) : Yes (asgn r) (seeds 18927) :=
  moveClause r 18927 (sparseMask 0x2280460289a) (by decide +kernel) fun h =>
  let h0 := pos h (eq5478 r) rfl
  let h1 := pos h (eq561 r) rfl
  let h2 := pos h (eq277 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18928 (r : Model) : Yes (asgn r) (seeds 18928) :=
  moveClause r 18928 (sparseMask 0x2899289b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5479 r) rfl
  let h1 := neg h (eq5478 r) rfl
  h0.1 h1

theorem seed18929 (r : Model) : Yes (asgn r) (seeds 18929) :=
  moveClause r 18929 (sparseMask 0xb41289b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5479 r) rfl
  let h1 := neg h (eq1442 r) rfl
  h0.2.1 h1

theorem seed18930 (r : Model) : Yes (asgn r) (seeds 18930) :=
  moveClause r 18930 (sparseMask 0x9f9289b) (by decide +kernel) fun h =>
  let h0 := neg h (eq5479 r) rfl
  let h1 := neg h (eq1278 r) rfl
  h0.2.2 h1

theorem seed18931 (r : Model) : Yes (asgn r) (seeds 18931) :=
  moveClause r 18931 (sparseMask 0x9fa0b42289a289c) (by decide +kernel) fun h =>
  let h0 := pos h (eq5479 r) rfl
  let h1 := pos h (eq5478 r) rfl
  let h2 := pos h (eq1442 r) rfl
  let h3 := pos h (eq1278 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18932 (r : Model) : Yes (asgn r) (seeds 18932) :=
  moveClause r 18932 (sparseMask 0xe5289d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5480 r) rfl
  let h1 := neg h (eq116 r) rfl
  h0.1 h1

theorem seed18933 (r : Model) : Yes (asgn r) (seeds 18933) :=
  moveClause r 18933 (sparseMask 0x9289d) (by decide +kernel) fun h =>
  let h0 := neg h (eq5480 r) rfl
  let h1 := neg h (eq6 r) rfl
  h0.2 h1

theorem seed18934 (r : Model) : Yes (asgn r) (seeds 18934) :=
  moveClause r 18934 (sparseMask 0xa00e6289e) (by decide +kernel) fun h =>
  let h0 := pos h (eq5480 r) rfl
  let h1 := pos h (eq116 r) rfl
  let h2 := pos h (eq6 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18935 (r : Model) : Yes (asgn r) (seeds 18935) :=
  moveClause r 18935 (sparseMask 0x289d289f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5481 r) rfl
  let h1 := neg h (eq5480 r) rfl
  h0.1 h1

theorem seed18936 (r : Model) : Yes (asgn r) (seeds 18936) :=
  moveClause r 18936 (sparseMask 0xb4d289f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5481 r) rfl
  let h1 := neg h (eq1448 r) rfl
  h0.2.1 h1

theorem seed18937 (r : Model) : Yes (asgn r) (seeds 18937) :=
  moveClause r 18937 (sparseMask 0xa1d289f) (by decide +kernel) fun h =>
  let h0 := neg h (eq5481 r) rfl
  let h1 := neg h (eq1296 r) rfl
  h0.2.2 h1

theorem seed18938 (r : Model) : Yes (asgn r) (seeds 18938) :=
  moveClause r 18938 (sparseMask 0xa1e0b4e289e28a0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5481 r) rfl
  let h1 := pos h (eq5480 r) rfl
  let h2 := pos h (eq1448 r) rfl
  let h3 := pos h (eq1296 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18939 (r : Model) : Yes (asgn r) (seeds 18939) :=
  moveClause r 18939 (sparseMask 0xe928a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5482 r) rfl
  let h1 := neg h (eq118 r) rfl
  h0.1 h1

theorem seed18940 (r : Model) : Yes (asgn r) (seeds 18940) :=
  moveClause r 18940 (sparseMask 0xf28a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5482 r) rfl
  let h1 := neg h (eq9 r) rfl
  h0.2 h1

theorem seed18941 (r : Model) : Yes (asgn r) (seeds 18941) :=
  moveClause r 18941 (sparseMask 0x1000ea28a2) (by decide +kernel) fun h =>
  let h0 := pos h (eq5482 r) rfl
  let h1 := pos h (eq118 r) rfl
  let h2 := pos h (eq9 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18942 (r : Model) : Yes (asgn r) (seeds 18942) :=
  moveClause r 18942 (sparseMask 0x28a128a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5483 r) rfl
  let h1 := neg h (eq5482 r) rfl
  h0.1 h1

theorem seed18943 (r : Model) : Yes (asgn r) (seeds 18943) :=
  moveClause r 18943 (sparseMask 0xb5928a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5483 r) rfl
  let h1 := neg h (eq1454 r) rfl
  h0.2.1 h1

theorem seed18944 (r : Model) : Yes (asgn r) (seeds 18944) :=
  moveClause r 18944 (sparseMask 0xa2b28a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5483 r) rfl
  let h1 := neg h (eq1303 r) rfl
  h0.2.2 h1

theorem seed18945 (r : Model) : Yes (asgn r) (seeds 18945) :=
  moveClause r 18945 (sparseMask 0xa2c0b5a28a228a4) (by decide +kernel) fun h =>
  let h0 := pos h (eq5483 r) rfl
  let h1 := pos h (eq5482 r) rfl
  let h2 := pos h (eq1454 r) rfl
  let h3 := pos h (eq1303 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18946 (r : Model) : Yes (asgn r) (seeds 18946) :=
  moveClause r 18946 (sparseMask 0xed28a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5484 r) rfl
  let h1 := neg h (eq120 r) rfl
  h0.1 h1

theorem seed18947 (r : Model) : Yes (asgn r) (seeds 18947) :=
  moveClause r 18947 (sparseMask 0x1528a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5484 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.2 h1

theorem seed18948 (r : Model) : Yes (asgn r) (seeds 18948) :=
  moveClause r 18948 (sparseMask 0x1600ee28a6) (by decide +kernel) fun h =>
  let h0 := pos h (eq5484 r) rfl
  let h1 := pos h (eq120 r) rfl
  let h2 := pos h (eq12 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18949 (r : Model) : Yes (asgn r) (seeds 18949) :=
  moveClause r 18949 (sparseMask 0x28a528a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5485 r) rfl
  let h1 := neg h (eq5484 r) rfl
  h0.1 h1

theorem seed18950 (r : Model) : Yes (asgn r) (seeds 18950) :=
  moveClause r 18950 (sparseMask 0xb6328a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5485 r) rfl
  let h1 := neg h (eq1459 r) rfl
  h0.2.1 h1

theorem seed18951 (r : Model) : Yes (asgn r) (seeds 18951) :=
  moveClause r 18951 (sparseMask 0xa3728a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5485 r) rfl
  let h1 := neg h (eq1309 r) rfl
  h0.2.2 h1

theorem seed18952 (r : Model) : Yes (asgn r) (seeds 18952) :=
  moveClause r 18952 (sparseMask 0xa380b6428a628a8) (by decide +kernel) fun h =>
  let h0 := pos h (eq5485 r) rfl
  let h1 := pos h (eq5484 r) rfl
  let h2 := pos h (eq1459 r) rfl
  let h3 := pos h (eq1309 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18953 (r : Model) : Yes (asgn r) (seeds 18953) :=
  moveClause r 18953 (sparseMask 0xf128a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5486 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed18954 (r : Model) : Yes (asgn r) (seeds 18954) :=
  moveClause r 18954 (sparseMask 0x1b28a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5486 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.2 h1

theorem seed18955 (r : Model) : Yes (asgn r) (seeds 18955) :=
  moveClause r 18955 (sparseMask 0x1c00f228aa) (by decide +kernel) fun h =>
  let h0 := pos h (eq5486 r) rfl
  let h1 := pos h (eq122 r) rfl
  let h2 := pos h (eq15 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18956 (r : Model) : Yes (asgn r) (seeds 18956) :=
  moveClause r 18956 (sparseMask 0x28a928ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq5487 r) rfl
  let h1 := neg h (eq5486 r) rfl
  h0.1 h1

theorem seed18957 (r : Model) : Yes (asgn r) (seeds 18957) :=
  moveClause r 18957 (sparseMask 0xb6b28ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq5487 r) rfl
  let h1 := neg h (eq1463 r) rfl
  h0.2.1 h1

theorem seed18958 (r : Model) : Yes (asgn r) (seeds 18958) :=
  moveClause r 18958 (sparseMask 0xa4128ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq5487 r) rfl
  let h1 := neg h (eq1314 r) rfl
  h0.2.2 h1

theorem seed18959 (r : Model) : Yes (asgn r) (seeds 18959) :=
  moveClause r 18959 (sparseMask 0xa420b6c28aa28ac) (by decide +kernel) fun h =>
  let h0 := pos h (eq5487 r) rfl
  let h1 := pos h (eq5486 r) rfl
  let h2 := pos h (eq1463 r) rfl
  let h3 := pos h (eq1314 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18960 (r : Model) : Yes (asgn r) (seeds 18960) :=
  moveClause r 18960 (sparseMask 0xf528ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq5488 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed18961 (r : Model) : Yes (asgn r) (seeds 18961) :=
  moveClause r 18961 (sparseMask 0x2128ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq5488 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.2 h1

theorem seed18962 (r : Model) : Yes (asgn r) (seeds 18962) :=
  moveClause r 18962 (sparseMask 0x2200f628ae) (by decide +kernel) fun h =>
  let h0 := pos h (eq5488 r) rfl
  let h1 := pos h (eq124 r) rfl
  let h2 := pos h (eq18 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18963 (r : Model) : Yes (asgn r) (seeds 18963) :=
  moveClause r 18963 (sparseMask 0x28ad28af) (by decide +kernel) fun h =>
  let h0 := neg h (eq5489 r) rfl
  let h1 := neg h (eq5488 r) rfl
  h0.1 h1

theorem seed18964 (r : Model) : Yes (asgn r) (seeds 18964) :=
  moveClause r 18964 (sparseMask 0xb7128af) (by decide +kernel) fun h =>
  let h0 := neg h (eq5489 r) rfl
  let h1 := neg h (eq1466 r) rfl
  h0.2.1 h1

theorem seed18965 (r : Model) : Yes (asgn r) (seeds 18965) :=
  moveClause r 18965 (sparseMask 0xa4928af) (by decide +kernel) fun h =>
  let h0 := neg h (eq5489 r) rfl
  let h1 := neg h (eq1318 r) rfl
  h0.2.2 h1

theorem seed18966 (r : Model) : Yes (asgn r) (seeds 18966) :=
  moveClause r 18966 (sparseMask 0xa4a0b7228ae28b0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5489 r) rfl
  let h1 := pos h (eq5488 r) rfl
  let h2 := pos h (eq1466 r) rfl
  let h3 := pos h (eq1318 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18967 (r : Model) : Yes (asgn r) (seeds 18967) :=
  moveClause r 18967 (sparseMask 0xf928b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5490 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed18968 (r : Model) : Yes (asgn r) (seeds 18968) :=
  moveClause r 18968 (sparseMask 0x2728b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5490 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.2 h1

theorem seed18969 (r : Model) : Yes (asgn r) (seeds 18969) :=
  moveClause r 18969 (sparseMask 0x2800fa28b2) (by decide +kernel) fun h =>
  let h0 := pos h (eq5490 r) rfl
  let h1 := pos h (eq126 r) rfl
  let h2 := pos h (eq21 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18970 (r : Model) : Yes (asgn r) (seeds 18970) :=
  moveClause r 18970 (sparseMask 0x28b128b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5491 r) rfl
  let h1 := neg h (eq5490 r) rfl
  h0.1 h1

theorem seed18971 (r : Model) : Yes (asgn r) (seeds 18971) :=
  moveClause r 18971 (sparseMask 0xb7528b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5491 r) rfl
  let h1 := neg h (eq1468 r) rfl
  h0.2.1 h1

theorem seed18972 (r : Model) : Yes (asgn r) (seeds 18972) :=
  moveClause r 18972 (sparseMask 0xa4d28b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5491 r) rfl
  let h1 := neg h (eq1320 r) rfl
  h0.2.2 h1

theorem seed18973 (r : Model) : Yes (asgn r) (seeds 18973) :=
  moveClause r 18973 (sparseMask 0xa4e0b7628b228b4) (by decide +kernel) fun h =>
  let h0 := pos h (eq5491 r) rfl
  let h1 := pos h (eq5490 r) rfl
  let h2 := pos h (eq1468 r) rfl
  let h3 := pos h (eq1320 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18975 (r : Model) : Yes (asgn r) (seeds 18975) :=
  moveClause r 18975 (sparseMask 0x328b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5492 r) rfl
  let h1 := neg h (eq3 r) rfl
  h0.2 h1

theorem seed18976 (r : Model) : Yes (asgn r) (seeds 18976) :=
  moveClause r 18976 (sparseMask 0xa4f28b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5493 r) rfl
  let h1 := neg h (eq1321 r) rfl
  h0.2.1 h1

theorem seed18977 (r : Model) : Yes (asgn r) (seeds 18977) :=
  moveClause r 18977 (sparseMask 0x3328b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5493 r) rfl
  let h1 := neg h (eq27 r) rfl
  h0.2.2 h1

theorem seed18978 (r : Model) : Yes (asgn r) (seeds 18978) :=
  moveClause r 18978 (sparseMask 0x340a5028b628b8) (by decide +kernel) fun h =>
  let h0 := pos h (eq5493 r) rfl
  let h1 := pos h (eq5492 r) rfl
  let h2 := pos h (eq1321 r) rfl
  let h3 := pos h (eq27 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18979 (r : Model) : Yes (asgn r) (seeds 18979) :=
  moveClause r 18979 (sparseMask 0x20528b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5494 r) rfl
  let h1 := neg h (eq260 r) rfl
  h0.1 h1

theorem seed18980 (r : Model) : Yes (asgn r) (seeds 18980) :=
  moveClause r 18980 (sparseMask 0x72020628ba) (by decide +kernel) fun h =>
  let h0 := pos h (eq5494 r) rfl
  let h1 := pos h (eq260 r) rfl
  let h2 := pos h (eq58 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18981 (r : Model) : Yes (asgn r) (seeds 18981) :=
  moveClause r 18981 (sparseMask 0x28b928bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5495 r) rfl
  let h1 := neg h (eq5494 r) rfl
  h0.1 h1

theorem seed18982 (r : Model) : Yes (asgn r) (seeds 18982) :=
  moveClause r 18982 (sparseMask 0x9e328bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5495 r) rfl
  let h1 := neg h (eq1267 r) rfl
  h0.2.1 h1

theorem seed18983 (r : Model) : Yes (asgn r) (seeds 18983) :=
  moveClause r 18983 (sparseMask 0x2f328bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5495 r) rfl
  let h1 := neg h (eq379 r) rfl
  h0.2.2 h1

theorem seed18984 (r : Model) : Yes (asgn r) (seeds 18984) :=
  moveClause r 18984 (sparseMask 0x2f409e428ba28bc) (by decide +kernel) fun h =>
  let h0 := pos h (eq5495 r) rfl
  let h1 := pos h (eq5494 r) rfl
  let h2 := pos h (eq1267 r) rfl
  let h3 := pos h (eq379 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18985 (r : Model) : Yes (asgn r) (seeds 18985) :=
  moveClause r 18985 (sparseMask 0x22728bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq5496 r) rfl
  let h1 := neg h (eq277 r) rfl
  h0.1 h1

theorem seed18986 (r : Model) : Yes (asgn r) (seeds 18986) :=
  moveClause r 18986 (sparseMask 0xab28bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq5496 r) rfl
  let h1 := neg h (eq87 r) rfl
  h0.2 h1

theorem seed18987 (r : Model) : Yes (asgn r) (seeds 18987) :=
  moveClause r 18987 (sparseMask 0xac022828be) (by decide +kernel) fun h =>
  let h0 := pos h (eq5496 r) rfl
  let h1 := pos h (eq277 r) rfl
  let h2 := pos h (eq87 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18988 (r : Model) : Yes (asgn r) (seeds 18988) :=
  moveClause r 18988 (sparseMask 0x28bd28bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5497 r) rfl
  let h1 := neg h (eq5496 r) rfl
  h0.1 h1

theorem seed18989 (r : Model) : Yes (asgn r) (seeds 18989) :=
  moveClause r 18989 (sparseMask 0x9f928bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5497 r) rfl
  let h1 := neg h (eq1278 r) rfl
  h0.2.1 h1

theorem seed18990 (r : Model) : Yes (asgn r) (seeds 18990) :=
  moveClause r 18990 (sparseMask 0x40128bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5497 r) rfl
  let h1 := neg h (eq514 r) rfl
  h0.2.2 h1

theorem seed18991 (r : Model) : Yes (asgn r) (seeds 18991) :=
  moveClause r 18991 (sparseMask 0x40209fa28be28c0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5497 r) rfl
  let h1 := pos h (eq5496 r) rfl
  let h2 := pos h (eq1278 r) rfl
  let h3 := pos h (eq514 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18992 (r : Model) : Yes (asgn r) (seeds 18992) :=
  moveClause r 18992 (sparseMask 0x24928c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5498 r) rfl
  let h1 := neg h (eq294 r) rfl
  h0.1 h1

theorem seed18993 (r : Model) : Yes (asgn r) (seeds 18993) :=
  moveClause r 18993 (sparseMask 0xe528c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5498 r) rfl
  let h1 := neg h (eq116 r) rfl
  h0.2 h1

theorem seed18994 (r : Model) : Yes (asgn r) (seeds 18994) :=
  moveClause r 18994 (sparseMask 0xe6024a28c2) (by decide +kernel) fun h =>
  let h0 := pos h (eq5498 r) rfl
  let h1 := pos h (eq294 r) rfl
  let h2 := pos h (eq116 r) rfl
  h0 ⟨h1,h2⟩

theorem seed18995 (r : Model) : Yes (asgn r) (seeds 18995) :=
  moveClause r 18995 (sparseMask 0x28c128c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5499 r) rfl
  let h1 := neg h (eq5498 r) rfl
  h0.1 h1

theorem seed18996 (r : Model) : Yes (asgn r) (seeds 18996) :=
  moveClause r 18996 (sparseMask 0xa0d28c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5499 r) rfl
  let h1 := neg h (eq1288 r) rfl
  h0.2.1 h1

theorem seed18997 (r : Model) : Yes (asgn r) (seeds 18997) :=
  moveClause r 18997 (sparseMask 0x50928c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5499 r) rfl
  let h1 := neg h (eq646 r) rfl
  h0.2.2 h1

theorem seed18998 (r : Model) : Yes (asgn r) (seeds 18998) :=
  moveClause r 18998 (sparseMask 0x50a0a0e28c228c4) (by decide +kernel) fun h =>
  let h0 := pos h (eq5499 r) rfl
  let h1 := pos h (eq5498 r) rfl
  let h2 := pos h (eq1288 r) rfl
  let h3 := pos h (eq646 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed18999 (r : Model) : Yes (asgn r) (seeds 18999) :=
  moveClause r 18999 (sparseMask 0x11b28c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5500 r) rfl
  let h1 := neg h (eq143 r) rfl
  h0.1 h1

theorem seed19000 (r : Model) : Yes (asgn r) (seeds 19000) :=
  moveClause r 19000 (sparseMask 0xf28c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5500 r) rfl
  let h1 := neg h (eq9 r) rfl
  h0.2 h1

theorem seed19001 (r : Model) : Yes (asgn r) (seeds 19001) :=
  moveClause r 19001 (sparseMask 0x10011c28c6) (by decide +kernel) fun h =>
  let h0 := pos h (eq5500 r) rfl
  let h1 := pos h (eq143 r) rfl
  let h2 := pos h (eq9 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19002 (r : Model) : Yes (asgn r) (seeds 19002) :=
  moveClause r 19002 (sparseMask 0x28c528c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5501 r) rfl
  let h1 := neg h (eq5500 r) rfl
  h0.1 h1

theorem seed19003 (r : Model) : Yes (asgn r) (seeds 19003) :=
  moveClause r 19003 (sparseMask 0xa2b28c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5501 r) rfl
  let h1 := neg h (eq1303 r) rfl
  h0.2.1 h1

theorem seed19004 (r : Model) : Yes (asgn r) (seeds 19004) :=
  moveClause r 19004 (sparseMask 0x6e728c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5501 r) rfl
  let h1 := neg h (eq885 r) rfl
  h0.2.2 h1

theorem seed19005 (r : Model) : Yes (asgn r) (seeds 19005) :=
  moveClause r 19005 (sparseMask 0x6e80a2c28c628c8) (by decide +kernel) fun h =>
  let h0 := pos h (eq5501 r) rfl
  let h1 := pos h (eq5500 r) rfl
  let h2 := pos h (eq1303 r) rfl
  let h3 := pos h (eq885 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19006 (r : Model) : Yes (asgn r) (seeds 19006) :=
  moveClause r 19006 (sparseMask 0x11f28c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5502 r) rfl
  let h1 := neg h (eq145 r) rfl
  h0.1 h1

theorem seed19007 (r : Model) : Yes (asgn r) (seeds 19007) :=
  moveClause r 19007 (sparseMask 0x1528c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5502 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.2 h1

theorem seed19008 (r : Model) : Yes (asgn r) (seeds 19008) :=
  moveClause r 19008 (sparseMask 0x16012028ca) (by decide +kernel) fun h =>
  let h0 := pos h (eq5502 r) rfl
  let h1 := pos h (eq145 r) rfl
  let h2 := pos h (eq12 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19009 (r : Model) : Yes (asgn r) (seeds 19009) :=
  moveClause r 19009 (sparseMask 0x28c928cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5503 r) rfl
  let h1 := neg h (eq5502 r) rfl
  h0.1 h1

theorem seed19010 (r : Model) : Yes (asgn r) (seeds 19010) :=
  moveClause r 19010 (sparseMask 0xa3728cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5503 r) rfl
  let h1 := neg h (eq1309 r) rfl
  h0.2.1 h1

theorem seed19011 (r : Model) : Yes (asgn r) (seeds 19011) :=
  moveClause r 19011 (sparseMask 0x7b128cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5503 r) rfl
  let h1 := neg h (eq986 r) rfl
  h0.2.2 h1

theorem seed19012 (r : Model) : Yes (asgn r) (seeds 19012) :=
  moveClause r 19012 (sparseMask 0x7b20a3828ca28cc) (by decide +kernel) fun h =>
  let h0 := pos h (eq5503 r) rfl
  let h1 := pos h (eq5502 r) rfl
  let h2 := pos h (eq1309 r) rfl
  let h3 := pos h (eq986 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19013 (r : Model) : Yes (asgn r) (seeds 19013) :=
  moveClause r 19013 (sparseMask 0x12328cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq5504 r) rfl
  let h1 := neg h (eq147 r) rfl
  h0.1 h1

theorem seed19014 (r : Model) : Yes (asgn r) (seeds 19014) :=
  moveClause r 19014 (sparseMask 0x1b28cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq5504 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.2 h1

theorem seed19015 (r : Model) : Yes (asgn r) (seeds 19015) :=
  moveClause r 19015 (sparseMask 0x1c012428ce) (by decide +kernel) fun h =>
  let h0 := pos h (eq5504 r) rfl
  let h1 := pos h (eq147 r) rfl
  let h2 := pos h (eq15 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19016 (r : Model) : Yes (asgn r) (seeds 19016) :=
  moveClause r 19016 (sparseMask 0x28cd28cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5505 r) rfl
  let h1 := neg h (eq5504 r) rfl
  h0.1 h1

theorem seed19017 (r : Model) : Yes (asgn r) (seeds 19017) :=
  moveClause r 19017 (sparseMask 0xa4128cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5505 r) rfl
  let h1 := neg h (eq1314 r) rfl
  h0.2.1 h1

theorem seed19018 (r : Model) : Yes (asgn r) (seeds 19018) :=
  moveClause r 19018 (sparseMask 0x86528cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq5505 r) rfl
  let h1 := neg h (eq1076 r) rfl
  h0.2.2 h1

theorem seed19019 (r : Model) : Yes (asgn r) (seeds 19019) :=
  moveClause r 19019 (sparseMask 0x8660a4228ce28d0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5505 r) rfl
  let h1 := pos h (eq5504 r) rfl
  let h2 := pos h (eq1314 r) rfl
  let h3 := pos h (eq1076 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19020 (r : Model) : Yes (asgn r) (seeds 19020) :=
  moveClause r 19020 (sparseMask 0x12728d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5506 r) rfl
  let h1 := neg h (eq149 r) rfl
  h0.1 h1

theorem seed19021 (r : Model) : Yes (asgn r) (seeds 19021) :=
  moveClause r 19021 (sparseMask 0x2128d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5506 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.2 h1

theorem seed19022 (r : Model) : Yes (asgn r) (seeds 19022) :=
  moveClause r 19022 (sparseMask 0x22012828d2) (by decide +kernel) fun h =>
  let h0 := pos h (eq5506 r) rfl
  let h1 := pos h (eq149 r) rfl
  let h2 := pos h (eq18 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19023 (r : Model) : Yes (asgn r) (seeds 19023) :=
  moveClause r 19023 (sparseMask 0x28d128d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5507 r) rfl
  let h1 := neg h (eq5506 r) rfl
  h0.1 h1

theorem seed19024 (r : Model) : Yes (asgn r) (seeds 19024) :=
  moveClause r 19024 (sparseMask 0xa4928d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5507 r) rfl
  let h1 := neg h (eq1318 r) rfl
  h0.2.1 h1

theorem seed19025 (r : Model) : Yes (asgn r) (seeds 19025) :=
  moveClause r 19025 (sparseMask 0x8fd28d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5507 r) rfl
  let h1 := neg h (eq1152 r) rfl
  h0.2.2 h1

theorem seed19026 (r : Model) : Yes (asgn r) (seeds 19026) :=
  moveClause r 19026 (sparseMask 0x8fe0a4a28d228d4) (by decide +kernel) fun h =>
  let h0 := pos h (eq5507 r) rfl
  let h1 := pos h (eq5506 r) rfl
  let h2 := pos h (eq1318 r) rfl
  let h3 := pos h (eq1152 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19027 (r : Model) : Yes (asgn r) (seeds 19027) :=
  moveClause r 19027 (sparseMask 0x12b28d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5508 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed19028 (r : Model) : Yes (asgn r) (seeds 19028) :=
  moveClause r 19028 (sparseMask 0x2728d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5508 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.2 h1

theorem seed19029 (r : Model) : Yes (asgn r) (seeds 19029) :=
  moveClause r 19029 (sparseMask 0x28012c28d6) (by decide +kernel) fun h =>
  let h0 := pos h (eq5508 r) rfl
  let h1 := pos h (eq151 r) rfl
  let h2 := pos h (eq21 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19030 (r : Model) : Yes (asgn r) (seeds 19030) :=
  moveClause r 19030 (sparseMask 0x28d528d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5509 r) rfl
  let h1 := neg h (eq5508 r) rfl
  h0.1 h1

theorem seed19031 (r : Model) : Yes (asgn r) (seeds 19031) :=
  moveClause r 19031 (sparseMask 0xa4d28d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5509 r) rfl
  let h1 := neg h (eq1320 r) rfl
  h0.2.1 h1

theorem seed19032 (r : Model) : Yes (asgn r) (seeds 19032) :=
  moveClause r 19032 (sparseMask 0x97128d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5509 r) rfl
  let h1 := neg h (eq1210 r) rfl
  h0.2.2 h1

theorem seed19033 (r : Model) : Yes (asgn r) (seeds 19033) :=
  moveClause r 19033 (sparseMask 0x9720a4e28d628d8) (by decide +kernel) fun h =>
  let h0 := pos h (eq5509 r) rfl
  let h1 := pos h (eq5508 r) rfl
  let h2 := pos h (eq1320 r) rfl
  let h3 := pos h (eq1210 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19035 (r : Model) : Yes (asgn r) (seeds 19035) :=
  moveClause r 19035 (sparseMask 0x328d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5510 r) rfl
  let h1 := neg h (eq3 r) rfl
  h0.2 h1

theorem seed19036 (r : Model) : Yes (asgn r) (seeds 19036) :=
  moveClause r 19036 (sparseMask 0xa4f28db) (by decide +kernel) fun h =>
  let h0 := neg h (eq5511 r) rfl
  let h1 := neg h (eq1321 r) rfl
  h0.2.1 h1

theorem seed19037 (r : Model) : Yes (asgn r) (seeds 19037) :=
  moveClause r 19037 (sparseMask 0x3d28db) (by decide +kernel) fun h =>
  let h0 := neg h (eq5511 r) rfl
  let h1 := neg h (eq32 r) rfl
  h0.2.2 h1

theorem seed19038 (r : Model) : Yes (asgn r) (seeds 19038) :=
  moveClause r 19038 (sparseMask 0x3e0a5028da28dc) (by decide +kernel) fun h =>
  let h0 := pos h (eq5511 r) rfl
  let h1 := pos h (eq5510 r) rfl
  let h2 := pos h (eq1321 r) rfl
  let h3 := pos h (eq32 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19039 (r : Model) : Yes (asgn r) (seeds 19039) :=
  moveClause r 19039 (sparseMask 0x20528dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq5512 r) rfl
  let h1 := neg h (eq260 r) rfl
  h0.1 h1

theorem seed19040 (r : Model) : Yes (asgn r) (seeds 19040) :=
  moveClause r 19040 (sparseMask 0x76020628de) (by decide +kernel) fun h =>
  let h0 := pos h (eq5512 r) rfl
  let h1 := pos h (eq260 r) rfl
  let h2 := pos h (eq60 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19041 (r : Model) : Yes (asgn r) (seeds 19041) :=
  moveClause r 19041 (sparseMask 0x28dd28df) (by decide +kernel) fun h =>
  let h0 := neg h (eq5513 r) rfl
  let h1 := neg h (eq5512 r) rfl
  h0.1 h1

theorem seed19042 (r : Model) : Yes (asgn r) (seeds 19042) :=
  moveClause r 19042 (sparseMask 0x9e328df) (by decide +kernel) fun h =>
  let h0 := neg h (eq5513 r) rfl
  let h1 := neg h (eq1267 r) rfl
  h0.2.1 h1

theorem seed19043 (r : Model) : Yes (asgn r) (seeds 19043) :=
  moveClause r 19043 (sparseMask 0x2f928df) (by decide +kernel) fun h =>
  let h0 := neg h (eq5513 r) rfl
  let h1 := neg h (eq382 r) rfl
  h0.2.2 h1

theorem seed19044 (r : Model) : Yes (asgn r) (seeds 19044) :=
  moveClause r 19044 (sparseMask 0x2fa09e428de28e0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5513 r) rfl
  let h1 := pos h (eq5512 r) rfl
  let h2 := pos h (eq1267 r) rfl
  let h3 := pos h (eq382 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19045 (r : Model) : Yes (asgn r) (seeds 19045) :=
  moveClause r 19045 (sparseMask 0x22728e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5514 r) rfl
  let h1 := neg h (eq277 r) rfl
  h0.1 h1

theorem seed19046 (r : Model) : Yes (asgn r) (seeds 19046) :=
  moveClause r 19046 (sparseMask 0xaf28e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5514 r) rfl
  let h1 := neg h (eq89 r) rfl
  h0.2 h1

theorem seed19047 (r : Model) : Yes (asgn r) (seeds 19047) :=
  moveClause r 19047 (sparseMask 0xb0022828e2) (by decide +kernel) fun h =>
  let h0 := pos h (eq5514 r) rfl
  let h1 := pos h (eq277 r) rfl
  let h2 := pos h (eq89 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19048 (r : Model) : Yes (asgn r) (seeds 19048) :=
  moveClause r 19048 (sparseMask 0x28e128e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5515 r) rfl
  let h1 := neg h (eq5514 r) rfl
  h0.1 h1

theorem seed19049 (r : Model) : Yes (asgn r) (seeds 19049) :=
  moveClause r 19049 (sparseMask 0x9f928e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5515 r) rfl
  let h1 := neg h (eq1278 r) rfl
  h0.2.1 h1

theorem seed19050 (r : Model) : Yes (asgn r) (seeds 19050) :=
  moveClause r 19050 (sparseMask 0x40728e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5515 r) rfl
  let h1 := neg h (eq517 r) rfl
  h0.2.2 h1

theorem seed19051 (r : Model) : Yes (asgn r) (seeds 19051) :=
  moveClause r 19051 (sparseMask 0x40809fa28e228e4) (by decide +kernel) fun h =>
  let h0 := pos h (eq5515 r) rfl
  let h1 := pos h (eq5514 r) rfl
  let h2 := pos h (eq1278 r) rfl
  let h3 := pos h (eq517 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19052 (r : Model) : Yes (asgn r) (seeds 19052) :=
  moveClause r 19052 (sparseMask 0x24928e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5516 r) rfl
  let h1 := neg h (eq294 r) rfl
  h0.1 h1

theorem seed19053 (r : Model) : Yes (asgn r) (seeds 19053) :=
  moveClause r 19053 (sparseMask 0xe928e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq5516 r) rfl
  let h1 := neg h (eq118 r) rfl
  h0.2 h1

theorem seed19054 (r : Model) : Yes (asgn r) (seeds 19054) :=
  moveClause r 19054 (sparseMask 0xea024a28e6) (by decide +kernel) fun h =>
  let h0 := pos h (eq5516 r) rfl
  let h1 := pos h (eq294 r) rfl
  let h2 := pos h (eq118 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19055 (r : Model) : Yes (asgn r) (seeds 19055) :=
  moveClause r 19055 (sparseMask 0x28e528e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5517 r) rfl
  let h1 := neg h (eq5516 r) rfl
  h0.1 h1

theorem seed19056 (r : Model) : Yes (asgn r) (seeds 19056) :=
  moveClause r 19056 (sparseMask 0xa0d28e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5517 r) rfl
  let h1 := neg h (eq1288 r) rfl
  h0.2.1 h1

theorem seed19057 (r : Model) : Yes (asgn r) (seeds 19057) :=
  moveClause r 19057 (sparseMask 0x50f28e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq5517 r) rfl
  let h1 := neg h (eq649 r) rfl
  h0.2.2 h1

theorem seed19058 (r : Model) : Yes (asgn r) (seeds 19058) :=
  moveClause r 19058 (sparseMask 0x5100a0e28e628e8) (by decide +kernel) fun h =>
  let h0 := pos h (eq5517 r) rfl
  let h1 := pos h (eq5516 r) rfl
  let h2 := pos h (eq1288 r) rfl
  let h3 := pos h (eq649 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19059 (r : Model) : Yes (asgn r) (seeds 19059) :=
  moveClause r 19059 (sparseMask 0x11b28e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5518 r) rfl
  let h1 := neg h (eq143 r) rfl
  h0.1 h1

theorem seed19060 (r : Model) : Yes (asgn r) (seeds 19060) :=
  moveClause r 19060 (sparseMask 0x928e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq5518 r) rfl
  let h1 := neg h (eq6 r) rfl
  h0.2 h1

theorem seed19061 (r : Model) : Yes (asgn r) (seeds 19061) :=
  moveClause r 19061 (sparseMask 0xa011c28ea) (by decide +kernel) fun h =>
  let h0 := pos h (eq5518 r) rfl
  let h1 := pos h (eq143 r) rfl
  let h2 := pos h (eq6 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19062 (r : Model) : Yes (asgn r) (seeds 19062) :=
  moveClause r 19062 (sparseMask 0x28e928eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5519 r) rfl
  let h1 := neg h (eq5518 r) rfl
  h0.1 h1

theorem seed19063 (r : Model) : Yes (asgn r) (seeds 19063) :=
  moveClause r 19063 (sparseMask 0xa1d28eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5519 r) rfl
  let h1 := neg h (eq1296 r) rfl
  h0.2.1 h1

theorem seed19064 (r : Model) : Yes (asgn r) (seeds 19064) :=
  moveClause r 19064 (sparseMask 0x60928eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq5519 r) rfl
  let h1 := neg h (eq774 r) rfl
  h0.2.2 h1

theorem seed19065 (r : Model) : Yes (asgn r) (seeds 19065) :=
  moveClause r 19065 (sparseMask 0x60a0a1e28ea28ec) (by decide +kernel) fun h =>
  let h0 := pos h (eq5519 r) rfl
  let h1 := pos h (eq5518 r) rfl
  let h2 := pos h (eq1296 r) rfl
  let h3 := pos h (eq774 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19066 (r : Model) : Yes (asgn r) (seeds 19066) :=
  moveClause r 19066 (sparseMask 0x14b28ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq5520 r) rfl
  let h1 := neg h (eq167 r) rfl
  h0.1 h1

theorem seed19067 (r : Model) : Yes (asgn r) (seeds 19067) :=
  moveClause r 19067 (sparseMask 0x1528ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq5520 r) rfl
  let h1 := neg h (eq12 r) rfl
  h0.2 h1

theorem seed19068 (r : Model) : Yes (asgn r) (seeds 19068) :=
  moveClause r 19068 (sparseMask 0x16014c28ee) (by decide +kernel) fun h =>
  let h0 := pos h (eq5520 r) rfl
  let h1 := pos h (eq167 r) rfl
  let h2 := pos h (eq12 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19069 (r : Model) : Yes (asgn r) (seeds 19069) :=
  moveClause r 19069 (sparseMask 0x28ed28ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq5521 r) rfl
  let h1 := neg h (eq5520 r) rfl
  h0.1 h1

theorem seed19070 (r : Model) : Yes (asgn r) (seeds 19070) :=
  moveClause r 19070 (sparseMask 0xa3728ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq5521 r) rfl
  let h1 := neg h (eq1309 r) rfl
  h0.2.1 h1

theorem seed19071 (r : Model) : Yes (asgn r) (seeds 19071) :=
  moveClause r 19071 (sparseMask 0x7b528ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq5521 r) rfl
  let h1 := neg h (eq988 r) rfl
  h0.2.2 h1

theorem seed19072 (r : Model) : Yes (asgn r) (seeds 19072) :=
  moveClause r 19072 (sparseMask 0x7b60a3828ee28f0) (by decide +kernel) fun h =>
  let h0 := pos h (eq5521 r) rfl
  let h1 := pos h (eq5520 r) rfl
  let h2 := pos h (eq1309 r) rfl
  let h3 := pos h (eq988 r) rfl
  h0 ⟨h1,h2,h3⟩

theorem seed19073 (r : Model) : Yes (asgn r) (seeds 19073) :=
  moveClause r 19073 (sparseMask 0x14f28f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5522 r) rfl
  let h1 := neg h (eq169 r) rfl
  h0.1 h1

theorem seed19074 (r : Model) : Yes (asgn r) (seeds 19074) :=
  moveClause r 19074 (sparseMask 0x1b28f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq5522 r) rfl
  let h1 := neg h (eq15 r) rfl
  h0.2 h1

theorem seed19075 (r : Model) : Yes (asgn r) (seeds 19075) :=
  moveClause r 19075 (sparseMask 0x1c015028f2) (by decide +kernel) fun h =>
  let h0 := pos h (eq5522 r) rfl
  let h1 := pos h (eq169 r) rfl
  let h2 := pos h (eq15 r) rfl
  h0 ⟨h1,h2⟩

theorem seed19076 (r : Model) : Yes (asgn r) (seeds 19076) :=
  moveClause r 19076 (sparseMask 0x28f128f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5523 r) rfl
  let h1 := neg h (eq5522 r) rfl
  h0.1 h1

theorem seed19077 (r : Model) : Yes (asgn r) (seeds 19077) :=
  moveClause r 19077 (sparseMask 0xa4128f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5523 r) rfl
  let h1 := neg h (eq1314 r) rfl
  h0.2.1 h1

theorem seed19078 (r : Model) : Yes (asgn r) (seeds 19078) :=
  moveClause r 19078 (sparseMask 0x86928f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq5523 r) rfl
  let h1 := neg h (eq1078 r) rfl
  h0.2.2 h1

theorem seed19079 (r : Model) : Yes (asgn r) (seeds 19079) :=
  moveClause r 19079 (sparseMask 0x86a0a4228f228f4) (by decide +kernel) fun h =>
  let h0 := pos h (eq5523 r) rfl
  let h1 := pos h (eq5522 r) rfl
  let h2 := pos h (eq1314 r) rfl
  let h3 := pos h (eq1078 r) rfl
  h0 ⟨h1,h2,h3⟩

end ElevenFiveSAT
