import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed7922 (r : Model) : Yes (asgn r) (seeds 7922) :=
  moveClause r 7922 (sparseMask 0x8c136d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2521 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed7923 (r : Model) : Yes (asgn r) (seeds 7923) :=
  moveClause r 7923 (sparseMask 0xac136d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2521 r) rfl
  let h1 := pos h (eq87 r) rfl
  h1 h0.2.2

theorem seed7924 (r : Model) : Yes (asgn r) (seeds 7924) :=
  moveClause r 7924 (sparseMask 0x90136f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2522 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed7925 (r : Model) : Yes (asgn r) (seeds 7925) :=
  moveClause r 7925 (sparseMask 0xb0136f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2522 r) rfl
  let h1 := pos h (eq89 r) rfl
  h1 h0.2.2

theorem seed7926 (r : Model) : Yes (asgn r) (seeds 7926) :=
  moveClause r 7926 (sparseMask 0x941371) (by decide +kernel) fun h =>
  let h0 := neg h (eq2523 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed7927 (r : Model) : Yes (asgn r) (seeds 7927) :=
  moveClause r 7927 (sparseMask 0xb41371) (by decide +kernel) fun h =>
  let h0 := neg h (eq2523 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2.2

theorem seed7928 (r : Model) : Yes (asgn r) (seeds 7928) :=
  moveClause r 7928 (sparseMask 0x9c1373) (by decide +kernel) fun h =>
  let h0 := neg h (eq2524 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed7929 (r : Model) : Yes (asgn r) (seeds 7929) :=
  moveClause r 7929 (sparseMask 0xa01375) (by decide +kernel) fun h =>
  let h0 := neg h (eq2525 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.1

theorem seed7930 (r : Model) : Yes (asgn r) (seeds 7930) :=
  moveClause r 7930 (sparseMask 0xc01375) (by decide +kernel) fun h =>
  let h0 := neg h (eq2525 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2.2

theorem seed7932 (r : Model) : Yes (asgn r) (seeds 7932) :=
  moveClause r 7932 (sparseMask 0x411046105c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq522 r) rfl
  let h1 := neg h (eq742 r) rfl
  let h2 := neg h (eq562 r) rfl
  r.q.triangle 3 8 4 h0 h1 h2

theorem seed7934 (r : Model) : Yes (asgn r) (seeds 7934) :=
  moveClause r 7934 (sparseMask 0x1231377) (by decide +kernel) fun h =>
  let h0 := neg h (eq2526 r) rfl
  let h1 := neg h (eq147 r) rfl
  h0.1 h1

theorem seed7935 (r : Model) : Yes (asgn r) (seeds 7935) :=
  moveClause r 7935 (sparseMask 0xac1377) (by decide +kernel) fun h =>
  let h0 := neg h (eq2526 r) rfl
  let h1 := pos h (eq87 r) rfl
  h1 h0.2.1

theorem seed7936 (r : Model) : Yes (asgn r) (seeds 7936) :=
  moveClause r 7936 (sparseMask 0xb01379) (by decide +kernel) fun h =>
  let h0 := neg h (eq2527 r) rfl
  let h1 := pos h (eq89 r) rfl
  h1 h0.2.1

theorem seed7937 (r : Model) : Yes (asgn r) (seeds 7937) :=
  moveClause r 7937 (sparseMask 0xb4137b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2528 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2.1

theorem seed7938 (r : Model) : Yes (asgn r) (seeds 7938) :=
  moveClause r 7938 (sparseMask 0x108137b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2528 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.2

theorem seed7939 (r : Model) : Yes (asgn r) (seeds 7939) :=
  moveClause r 7939 (sparseMask 0x199137d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2529 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed7940 (r : Model) : Yes (asgn r) (seeds 7940) :=
  moveClause r 7940 (sparseMask 0x110137d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2529 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.2

theorem seed7941 (r : Model) : Yes (asgn r) (seeds 7941) :=
  moveClause r 7941 (sparseMask 0x19d137f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2530 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed7942 (r : Model) : Yes (asgn r) (seeds 7942) :=
  moveClause r 7942 (sparseMask 0x114137f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2530 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.2

theorem seed7946 (r : Model) : Yes (asgn r) (seeds 7946) :=
  moveClause r 7946 (sparseMask 0xb01381) (by decide +kernel) fun h =>
  let h0 := neg h (eq2531 r) rfl
  let h1 := pos h (eq89 r) rfl
  h1 h0.2.1

theorem seed7947 (r : Model) : Yes (asgn r) (seeds 7947) :=
  moveClause r 7947 (sparseMask 0x1361383) (by decide +kernel) fun h =>
  let h0 := neg h (eq2532 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.2

theorem seed7948 (r : Model) : Yes (asgn r) (seeds 7948) :=
  moveClause r 7948 (sparseMask 0x1991385) (by decide +kernel) fun h =>
  let h0 := neg h (eq2533 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed7949 (r : Model) : Yes (asgn r) (seeds 7949) :=
  moveClause r 7949 (sparseMask 0x13e1385) (by decide +kernel) fun h =>
  let h0 := neg h (eq2533 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.2

theorem seed7950 (r : Model) : Yes (asgn r) (seeds 7950) :=
  moveClause r 7950 (sparseMask 0x1421387) (by decide +kernel) fun h =>
  let h0 := neg h (eq2534 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.2

theorem seed7953 (r : Model) : Yes (asgn r) (seeds 7953) :=
  moveClause r 7953 (sparseMask 0x41104990783) (by decide +kernel) fun h =>
  let h0 := neg h (eq522 r) rfl
  let h1 := neg h (eq963 r) rfl
  let h2 := neg h (eq590 r) rfl
  r.q.triangle 3 8 6 h0 h1 h2

theorem seed7957 (r : Model) : Yes (asgn r) (seeds 7957) :=
  moveClause r 7957 (sparseMask 0x1991389) (by decide +kernel) fun h =>
  let h0 := neg h (eq2538 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed7958 (r : Model) : Yes (asgn r) (seeds 7958) :=
  moveClause r 7958 (sparseMask 0xbc1389) (by decide +kernel) fun h =>
  let h0 := neg h (eq2538 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.1

theorem seed7959 (r : Model) : Yes (asgn r) (seeds 7959) :=
  moveClause r 7959 (sparseMask 0x1881389) (by decide +kernel) fun h =>
  let h0 := neg h (eq2538 r) rfl
  let h1 := pos h (eq197 r) rfl
  h1 h0.2.2

theorem seed7960 (r : Model) : Yes (asgn r) (seeds 7960) :=
  moveClause r 7960 (sparseMask 0x19d138b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2539 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed7961 (r : Model) : Yes (asgn r) (seeds 7961) :=
  moveClause r 7961 (sparseMask 0x18c138b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2539 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed7965 (r : Model) : Yes (asgn r) (seeds 7965) :=
  moveClause r 7965 (sparseMask 0x19d138d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2540 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed7966 (r : Model) : Yes (asgn r) (seeds 7966) :=
  moveClause r 7966 (sparseMask 0x1be138d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2540 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed7969 (r : Model) : Yes (asgn r) (seeds 7969) :=
  moveClause r 7969 (sparseMask 0x41104eb0877) (by decide +kernel) fun h =>
  let h0 := neg h (eq522 r) rfl
  let h1 := neg h (eq1085 r) rfl
  let h2 := neg h (eq631 r) rfl
  r.q.triangle 3 8 10 h0 h1 h2

theorem seed7975 (r : Model) : Yes (asgn r) (seeds 7975) :=
  moveClause r 7975 (sparseMask 0x2e138f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2546 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed7976 (r : Model) : Yes (asgn r) (seeds 7976) :=
  moveClause r 7976 (sparseMask 0xac138f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2546 r) rfl
  let h1 := pos h (eq87 r) rfl
  h1 h0.2.2

theorem seed7977 (r : Model) : Yes (asgn r) (seeds 7977) :=
  moveClause r 7977 (sparseMask 0x381391) (by decide +kernel) fun h =>
  let h0 := neg h (eq2547 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed7978 (r : Model) : Yes (asgn r) (seeds 7978) :=
  moveClause r 7978 (sparseMask 0xb01391) (by decide +kernel) fun h =>
  let h0 := neg h (eq2547 r) rfl
  let h1 := pos h (eq89 r) rfl
  h1 h0.2.2

theorem seed7979 (r : Model) : Yes (asgn r) (seeds 7979) :=
  moveClause r 7979 (sparseMask 0x421393) (by decide +kernel) fun h =>
  let h0 := neg h (eq2548 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.2.1

theorem seed7980 (r : Model) : Yes (asgn r) (seeds 7980) :=
  moveClause r 7980 (sparseMask 0xb41393) (by decide +kernel) fun h =>
  let h0 := neg h (eq2548 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2.2

theorem seed7981 (r : Model) : Yes (asgn r) (seeds 7981) :=
  moveClause r 7981 (sparseMask 0x1991395) (by decide +kernel) fun h =>
  let h0 := neg h (eq2549 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed7982 (r : Model) : Yes (asgn r) (seeds 7982) :=
  moveClause r 7982 (sparseMask 0x4c1395) (by decide +kernel) fun h =>
  let h0 := neg h (eq2549 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed7983 (r : Model) : Yes (asgn r) (seeds 7983) :=
  moveClause r 7983 (sparseMask 0xb81395) (by decide +kernel) fun h =>
  let h0 := neg h (eq2549 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.2

theorem seed7984 (r : Model) : Yes (asgn r) (seeds 7984) :=
  moveClause r 7984 (sparseMask 0x601397) (by decide +kernel) fun h =>
  let h0 := neg h (eq2550 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed7987 (r : Model) : Yes (asgn r) (seeds 7987) :=
  moveClause r 7987 (sparseMask 0x8c1399) (by decide +kernel) fun h =>
  let h0 := neg h (eq2551 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed7988 (r : Model) : Yes (asgn r) (seeds 7988) :=
  moveClause r 7988 (sparseMask 0xac1399) (by decide +kernel) fun h =>
  let h0 := neg h (eq2551 r) rfl
  let h1 := pos h (eq87 r) rfl
  h1 h0.2.2

theorem seed7989 (r : Model) : Yes (asgn r) (seeds 7989) :=
  moveClause r 7989 (sparseMask 0x90139b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2552 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed7990 (r : Model) : Yes (asgn r) (seeds 7990) :=
  moveClause r 7990 (sparseMask 0xb0139b) (by decide +kernel) fun h =>
  let h0 := neg h (eq2552 r) rfl
  let h1 := pos h (eq89 r) rfl
  h1 h0.2.2

theorem seed7991 (r : Model) : Yes (asgn r) (seeds 7991) :=
  moveClause r 7991 (sparseMask 0x179139d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2553 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.1 h1

theorem seed7992 (r : Model) : Yes (asgn r) (seeds 7992) :=
  moveClause r 7992 (sparseMask 0x94139d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2553 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed7993 (r : Model) : Yes (asgn r) (seeds 7993) :=
  moveClause r 7993 (sparseMask 0xb4139d) (by decide +kernel) fun h =>
  let h0 := neg h (eq2553 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2.2

theorem seed7994 (r : Model) : Yes (asgn r) (seeds 7994) :=
  moveClause r 7994 (sparseMask 0x199139f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2554 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed7995 (r : Model) : Yes (asgn r) (seeds 7995) :=
  moveClause r 7995 (sparseMask 0x98139f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2554 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.1

theorem seed7996 (r : Model) : Yes (asgn r) (seeds 7996) :=
  moveClause r 7996 (sparseMask 0xb8139f) (by decide +kernel) fun h =>
  let h0 := neg h (eq2554 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.2

theorem seed7997 (r : Model) : Yes (asgn r) (seeds 7997) :=
  moveClause r 7997 (sparseMask 0x1b713a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2555 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed7998 (r : Model) : Yes (asgn r) (seeds 7998) :=
  moveClause r 7998 (sparseMask 0xa013a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2555 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.1

theorem seed8000 (r : Model) : Yes (asgn r) (seeds 8000) :=
  moveClause r 8000 (sparseMask 0x417046105dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq525 r) rfl
  let h1 := neg h (eq752 r) rfl
  let h2 := neg h (eq562 r) rfl
  r.q.triangle 3 9 4 h0 h1 h2

theorem seed8002 (r : Model) : Yes (asgn r) (seeds 8002) :=
  moveClause r 8002 (sparseMask 0xac13a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2556 r) rfl
  let h1 := pos h (eq87 r) rfl
  h1 h0.2.1

theorem seed8003 (r : Model) : Yes (asgn r) (seeds 8003) :=
  moveClause r 8003 (sparseMask 0x15313a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2557 r) rfl
  let h1 := neg h (eq171 r) rfl
  h0.1 h1

theorem seed8004 (r : Model) : Yes (asgn r) (seeds 8004) :=
  moveClause r 8004 (sparseMask 0x10413a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2557 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.2

theorem seed8005 (r : Model) : Yes (asgn r) (seeds 8005) :=
  moveClause r 8005 (sparseMask 0xb413a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2558 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2.1

theorem seed8006 (r : Model) : Yes (asgn r) (seeds 8006) :=
  moveClause r 8006 (sparseMask 0x10813a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2558 r) rfl
  let h1 := pos h (eq133 r) rfl
  h1 h0.2.2

theorem seed8007 (r : Model) : Yes (asgn r) (seeds 8007) :=
  moveClause r 8007 (sparseMask 0x10c13a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2559 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.2

theorem seed8008 (r : Model) : Yes (asgn r) (seeds 8008) :=
  moveClause r 8008 (sparseMask 0x11413ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq2560 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2.2

theorem seed8011 (r : Model) : Yes (asgn r) (seeds 8011) :=
  moveClause r 8011 (sparseMask 0x417047f06c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq525 r) rfl
  let h1 := neg h (eq867 r) rfl
  let h2 := neg h (eq577 r) rfl
  r.q.triangle 3 9 5 h0 h1 h2

theorem seed8013 (r : Model) : Yes (asgn r) (seeds 8013) :=
  moveClause r 8013 (sparseMask 0xb013ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq2561 r) rfl
  let h1 := pos h (eq89 r) rfl
  h1 h0.2.1

theorem seed8014 (r : Model) : Yes (asgn r) (seeds 8014) :=
  moveClause r 8014 (sparseMask 0x13613af) (by decide +kernel) fun h =>
  let h0 := neg h (eq2562 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.2

theorem seed8015 (r : Model) : Yes (asgn r) (seeds 8015) :=
  moveClause r 8015 (sparseMask 0x19913b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2563 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed8016 (r : Model) : Yes (asgn r) (seeds 8016) :=
  moveClause r 8016 (sparseMask 0x14213b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2564 r) rfl
  let h1 := pos h (eq162 r) rfl
  h1 h0.2.2

theorem seed8020 (r : Model) : Yes (asgn r) (seeds 8020) :=
  moveClause r 8020 (sparseMask 0xb413b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2565 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2.1

theorem seed8021 (r : Model) : Yes (asgn r) (seeds 8021) :=
  moveClause r 8021 (sparseMask 0xb813b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2566 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.1

theorem seed8022 (r : Model) : Yes (asgn r) (seeds 8022) :=
  moveClause r 8022 (sparseMask 0x16a13b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2567 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.2

theorem seed8026 (r : Model) : Yes (asgn r) (seeds 8026) :=
  moveClause r 8026 (sparseMask 0x19913bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2568 r) rfl
  let h1 := neg h (eq206 r) rfl
  h0.1 h1

theorem seed8027 (r : Model) : Yes (asgn r) (seeds 8027) :=
  moveClause r 8027 (sparseMask 0xb813bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2568 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.1

theorem seed8028 (r : Model) : Yes (asgn r) (seeds 8028) :=
  moveClause r 8028 (sparseMask 0x18413bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2568 r) rfl
  let h1 := pos h (eq195 r) rfl
  h1 h0.2.2

theorem seed8029 (r : Model) : Yes (asgn r) (seeds 8029) :=
  moveClause r 8029 (sparseMask 0x1b713bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2569 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed8030 (r : Model) : Yes (asgn r) (seeds 8030) :=
  moveClause r 8030 (sparseMask 0x18c13bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2569 r) rfl
  let h1 := pos h (eq199 r) rfl
  h1 h0.2.2

theorem seed8034 (r : Model) : Yes (asgn r) (seeds 8034) :=
  moveClause r 8034 (sparseMask 0x1b713bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq2570 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed8035 (r : Model) : Yes (asgn r) (seeds 8035) :=
  moveClause r 8035 (sparseMask 0x1a813bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq2570 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed8038 (r : Model) : Yes (asgn r) (seeds 8038) :=
  moveClause r 8038 (sparseMask 0x41704eb090d) (by decide +kernel) fun h =>
  let h0 := neg h (eq525 r) rfl
  let h1 := neg h (eq1160 r) rfl
  let h2 := neg h (eq631 r) rfl
  r.q.triangle 3 9 10 h0 h1 h2

theorem seed8044 (r : Model) : Yes (asgn r) (seeds 8044) :=
  moveClause r 8044 (sparseMask 0x2e13c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2576 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.2.1

theorem seed8045 (r : Model) : Yes (asgn r) (seeds 8045) :=
  moveClause r 8045 (sparseMask 0xac13c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2576 r) rfl
  let h1 := pos h (eq87 r) rfl
  h1 h0.2.2

theorem seed8046 (r : Model) : Yes (asgn r) (seeds 8046) :=
  moveClause r 8046 (sparseMask 0x3813c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2577 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed8047 (r : Model) : Yes (asgn r) (seeds 8047) :=
  moveClause r 8047 (sparseMask 0xb013c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2577 r) rfl
  let h1 := pos h (eq89 r) rfl
  h1 h0.2.2

theorem seed8048 (r : Model) : Yes (asgn r) (seeds 8048) :=
  moveClause r 8048 (sparseMask 0xb413c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2578 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2.2

theorem seed8049 (r : Model) : Yes (asgn r) (seeds 8049) :=
  moveClause r 8049 (sparseMask 0xb813c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2579 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.2

theorem seed8050 (r : Model) : Yes (asgn r) (seeds 8050) :=
  moveClause r 8050 (sparseMask 0x5613c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2580 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed8051 (r : Model) : Yes (asgn r) (seeds 8051) :=
  moveClause r 8051 (sparseMask 0xbc13c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2580 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.2

theorem seed8054 (r : Model) : Yes (asgn r) (seeds 8054) :=
  moveClause r 8054 (sparseMask 0x8c13cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2581 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed8055 (r : Model) : Yes (asgn r) (seeds 8055) :=
  moveClause r 8055 (sparseMask 0xac13cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2581 r) rfl
  let h1 := pos h (eq87 r) rfl
  h1 h0.2.2

theorem seed8056 (r : Model) : Yes (asgn r) (seeds 8056) :=
  moveClause r 8056 (sparseMask 0x9013cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2582 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed8057 (r : Model) : Yes (asgn r) (seeds 8057) :=
  moveClause r 8057 (sparseMask 0xb013cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2582 r) rfl
  let h1 := pos h (eq89 r) rfl
  h1 h0.2.2

theorem seed8058 (r : Model) : Yes (asgn r) (seeds 8058) :=
  moveClause r 8058 (sparseMask 0x17d13cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq2583 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed8059 (r : Model) : Yes (asgn r) (seeds 8059) :=
  moveClause r 8059 (sparseMask 0x9413cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq2583 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2.1

theorem seed8060 (r : Model) : Yes (asgn r) (seeds 8060) :=
  moveClause r 8060 (sparseMask 0xb413cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq2583 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2.2

theorem seed8061 (r : Model) : Yes (asgn r) (seeds 8061) :=
  moveClause r 8061 (sparseMask 0x9813d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2584 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.1

theorem seed8062 (r : Model) : Yes (asgn r) (seeds 8062) :=
  moveClause r 8062 (sparseMask 0xb813d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2584 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.2

theorem seed8063 (r : Model) : Yes (asgn r) (seeds 8063) :=
  moveClause r 8063 (sparseMask 0x1b713d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2585 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed8064 (r : Model) : Yes (asgn r) (seeds 8064) :=
  moveClause r 8064 (sparseMask 0x9c13d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2585 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed8065 (r : Model) : Yes (asgn r) (seeds 8065) :=
  moveClause r 8065 (sparseMask 0xbc13d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2585 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.2

theorem seed8067 (r : Model) : Yes (asgn r) (seeds 8067) :=
  moveClause r 8067 (sparseMask 0x41d046105ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq528 r) rfl
  let h1 := neg h (eq760 r) rfl
  let h2 := neg h (eq562 r) rfl
  r.q.triangle 3 10 4 h0 h1 h2

theorem seed8069 (r : Model) : Yes (asgn r) (seeds 8069) :=
  moveClause r 8069 (sparseMask 0x12b13d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2586 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed8070 (r : Model) : Yes (asgn r) (seeds 8070) :=
  moveClause r 8070 (sparseMask 0xac13d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2586 r) rfl
  let h1 := pos h (eq87 r) rfl
  h1 h0.2.1

theorem seed8071 (r : Model) : Yes (asgn r) (seeds 8071) :=
  moveClause r 8071 (sparseMask 0xb013d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2587 r) rfl
  let h1 := pos h (eq89 r) rfl
  h1 h0.2.1

theorem seed8072 (r : Model) : Yes (asgn r) (seeds 8072) :=
  moveClause r 8072 (sparseMask 0x10413d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2587 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.2

theorem seed8073 (r : Model) : Yes (asgn r) (seeds 8073) :=
  moveClause r 8073 (sparseMask 0x17d13d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2588 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed8074 (r : Model) : Yes (asgn r) (seeds 8074) :=
  moveClause r 8074 (sparseMask 0xb413d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2588 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2.1

theorem seed8075 (r : Model) : Yes (asgn r) (seeds 8075) :=
  moveClause r 8075 (sparseMask 0x19d13db) (by decide +kernel) fun h =>
  let h0 := neg h (eq2589 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed8076 (r : Model) : Yes (asgn r) (seeds 8076) :=
  moveClause r 8076 (sparseMask 0xb813db) (by decide +kernel) fun h =>
  let h0 := neg h (eq2589 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.1

theorem seed8077 (r : Model) : Yes (asgn r) (seeds 8077) :=
  moveClause r 8077 (sparseMask 0x10c13db) (by decide +kernel) fun h =>
  let h0 := neg h (eq2589 r) rfl
  let h1 := pos h (eq135 r) rfl
  h1 h0.2.2

theorem seed8078 (r : Model) : Yes (asgn r) (seeds 8078) :=
  moveClause r 8078 (sparseMask 0x1b713dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2590 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed8079 (r : Model) : Yes (asgn r) (seeds 8079) :=
  moveClause r 8079 (sparseMask 0x11013dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq2590 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2.2

theorem seed8082 (r : Model) : Yes (asgn r) (seeds 8082) :=
  moveClause r 8082 (sparseMask 0x41d047f06d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq528 r) rfl
  let h1 := neg h (eq874 r) rfl
  let h2 := neg h (eq577 r) rfl
  r.q.triangle 3 10 5 h0 h1 h2

theorem seed8084 (r : Model) : Yes (asgn r) (seeds 8084) :=
  moveClause r 8084 (sparseMask 0x15713df) (by decide +kernel) fun h =>
  let h0 := neg h (eq2591 r) rfl
  let h1 := neg h (eq173 r) rfl
  h0.1 h1

theorem seed8085 (r : Model) : Yes (asgn r) (seeds 8085) :=
  moveClause r 8085 (sparseMask 0x13213df) (by decide +kernel) fun h =>
  let h0 := neg h (eq2591 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.2

theorem seed8086 (r : Model) : Yes (asgn r) (seeds 8086) :=
  moveClause r 8086 (sparseMask 0xb413e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2592 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2.1

theorem seed8087 (r : Model) : Yes (asgn r) (seeds 8087) :=
  moveClause r 8087 (sparseMask 0x13613e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq2592 r) rfl
  let h1 := pos h (eq156 r) rfl
  h1 h0.2.2

theorem seed8088 (r : Model) : Yes (asgn r) (seeds 8088) :=
  moveClause r 8088 (sparseMask 0x19d13e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2593 r) rfl
  let h1 := neg h (eq208 r) rfl
  h0.1 h1

theorem seed8089 (r : Model) : Yes (asgn r) (seeds 8089) :=
  moveClause r 8089 (sparseMask 0xb813e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq2593 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.1

theorem seed8090 (r : Model) : Yes (asgn r) (seeds 8090) :=
  moveClause r 8090 (sparseMask 0x1b713e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2594 r) rfl
  let h1 := neg h (eq221 r) rfl
  h0.1 h1

theorem seed8091 (r : Model) : Yes (asgn r) (seeds 8091) :=
  moveClause r 8091 (sparseMask 0xbc13e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2594 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.1

theorem seed8092 (r : Model) : Yes (asgn r) (seeds 8092) :=
  moveClause r 8092 (sparseMask 0x13e13e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq2594 r) rfl
  let h1 := pos h (eq160 r) rfl
  h1 h0.2.2

theorem seed8095 (r : Model) : Yes (asgn r) (seeds 8095) :=
  moveClause r 8095 (sparseMask 0x41d0499079f) (by decide +kernel) fun h =>
  let h0 := neg h (eq528 r) rfl
  let h1 := neg h (eq977 r) rfl
  let h2 := neg h (eq590 r) rfl
  r.q.triangle 3 10 6 h0 h1 h2

theorem seed8097 (r : Model) : Yes (asgn r) (seeds 8097) :=
  moveClause r 8097 (sparseMask 0xb413e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq2595 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2.1

theorem seed8098 (r : Model) : Yes (asgn r) (seeds 8098) :=
  moveClause r 8098 (sparseMask 0xb813e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq2596 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2.1

theorem seed8099 (r : Model) : Yes (asgn r) (seeds 8099) :=
  moveClause r 8099 (sparseMask 0xbc13eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq2597 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2.1

end ElevenFiveSAT
