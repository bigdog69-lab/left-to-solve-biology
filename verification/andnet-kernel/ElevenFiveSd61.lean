import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed10980 (r : Model) : Yes (asgn r) (seeds 10980) :=
  moveClause r 10980 (sparseMask 0x381ad5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3599 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed10981 (r : Model) : Yes (asgn r) (seeds 10981) :=
  moveClause r 10981 (sparseMask 0xf11ad7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3600 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed10982 (r : Model) : Yes (asgn r) (seeds 10982) :=
  moveClause r 10982 (sparseMask 0x4c1ad7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3600 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed10983 (r : Model) : Yes (asgn r) (seeds 10983) :=
  moveClause r 10983 (sparseMask 0x1761ad7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3600 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed10984 (r : Model) : Yes (asgn r) (seeds 10984) :=
  moveClause r 10984 (sparseMask 0xf51ad9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3601 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed10985 (r : Model) : Yes (asgn r) (seeds 10985) :=
  moveClause r 10985 (sparseMask 0x561ad9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3601 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed10986 (r : Model) : Yes (asgn r) (seeds 10986) :=
  moveClause r 10986 (sparseMask 0x17a1ad9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3601 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed10987 (r : Model) : Yes (asgn r) (seeds 10987) :=
  moveClause r 10987 (sparseMask 0xf91adb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3602 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed10988 (r : Model) : Yes (asgn r) (seeds 10988) :=
  moveClause r 10988 (sparseMask 0x601adb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3602 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed10989 (r : Model) : Yes (asgn r) (seeds 10989) :=
  moveClause r 10989 (sparseMask 0x17e1adb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3602 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed10991 (r : Model) : Yes (asgn r) (seeds 10991) :=
  moveClause r 10991 (sparseMask 0x7901070358) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq62 r) rfl
  let h2 := pos h (eq429 r) rfl
  h2 (swap r 4 2 (r.q.mono 7 4 2 h0 (swap r 2 7 h1)))

theorem seed10992 (r : Model) : Yes (asgn r) (seeds 10992) :=
  moveClause r 10992 (sparseMask 0x107035503a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq470 r) rfl
  let h2 := neg h (eq428 r) rfl
  r.q.route 7 4 2 h0 h1 h2

theorem seed10993 (r : Model) : Yes (asgn r) (seeds 10993) :=
  moveClause r 10993 (sparseMask 0x2fd035905b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq731 r) rfl
  let h1 := neg h (eq430 r) rfl
  let h2 := neg h (eq384 r) rfl
  r.q.triangle 7 4 2 h0 h1 h2

theorem seed10995 (r : Model) : Yes (asgn r) (seeds 10995) :=
  moveClause r 10995 (sparseMask 0xe51add) (by decide +kernel) fun h =>
  let h0 := neg h (eq3603 r) rfl
  let h1 := neg h (eq116 r) rfl
  h0.1 h1

theorem seed10996 (r : Model) : Yes (asgn r) (seeds 10996) :=
  moveClause r 10996 (sparseMask 0x8c1add) (by decide +kernel) fun h =>
  let h0 := neg h (eq3603 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2.1

theorem seed10997 (r : Model) : Yes (asgn r) (seeds 10997) :=
  moveClause r 10997 (sparseMask 0x1201add) (by decide +kernel) fun h =>
  let h0 := neg h (eq3603 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed10998 (r : Model) : Yes (asgn r) (seeds 10998) :=
  moveClause r 10998 (sparseMask 0x901adf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3604 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed10999 (r : Model) : Yes (asgn r) (seeds 10999) :=
  moveClause r 10999 (sparseMask 0x14c1adf) (by decide +kernel) fun h =>
  let h0 := neg h (eq3604 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed11000 (r : Model) : Yes (asgn r) (seeds 11000) :=
  moveClause r 11000 (sparseMask 0xf11ae1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3605 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed11001 (r : Model) : Yes (asgn r) (seeds 11001) :=
  moveClause r 11001 (sparseMask 0x981ae1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3605 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2.1

theorem seed11002 (r : Model) : Yes (asgn r) (seeds 11002) :=
  moveClause r 11002 (sparseMask 0x1761ae1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3605 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11003 (r : Model) : Yes (asgn r) (seeds 11003) :=
  moveClause r 11003 (sparseMask 0xf51ae3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3606 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed11004 (r : Model) : Yes (asgn r) (seeds 11004) :=
  moveClause r 11004 (sparseMask 0x9c1ae3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3606 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2.1

theorem seed11005 (r : Model) : Yes (asgn r) (seeds 11005) :=
  moveClause r 11005 (sparseMask 0x17a1ae3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3606 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed11006 (r : Model) : Yes (asgn r) (seeds 11006) :=
  moveClause r 11006 (sparseMask 0xf91ae5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3607 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed11007 (r : Model) : Yes (asgn r) (seeds 11007) :=
  moveClause r 11007 (sparseMask 0xa01ae5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3607 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2.1

theorem seed11008 (r : Model) : Yes (asgn r) (seeds 11008) :=
  moveClause r 11008 (sparseMask 0x17e1ae5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3607 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed11010 (r : Model) : Yes (asgn r) (seeds 11010) :=
  moveClause r 11010 (sparseMask 0xb301070460) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq91 r) rfl
  let h2 := pos h (eq561 r) rfl
  h2 (swap r 4 3 (r.q.mono 7 4 3 h0 (swap r 3 7 h1)))

theorem seed11011 (r : Model) : Yes (asgn r) (seeds 11011) :=
  moveClause r 11011 (sparseMask 0x107045d04b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq602 r) rfl
  let h2 := neg h (eq560 r) rfl
  r.q.route 7 4 3 h0 h1 h2

theorem seed11013 (r : Model) : Yes (asgn r) (seeds 11013) :=
  moveClause r 11013 (sparseMask 0xc61ae7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3608 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2.1

theorem seed11014 (r : Model) : Yes (asgn r) (seeds 11014) :=
  moveClause r 11014 (sparseMask 0x1201ae7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3608 r) rfl
  let h1 := pos h (eq145 r) rfl
  h1 h0.2.2

theorem seed11015 (r : Model) : Yes (asgn r) (seeds 11015) :=
  moveClause r 11015 (sparseMask 0xe91ae9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3609 r) rfl
  let h1 := neg h (eq118 r) rfl
  h0.1 h1

theorem seed11016 (r : Model) : Yes (asgn r) (seeds 11016) :=
  moveClause r 11016 (sparseMask 0xca1ae9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3609 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2.1

theorem seed11017 (r : Model) : Yes (asgn r) (seeds 11017) :=
  moveClause r 11017 (sparseMask 0x14c1ae9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3609 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed11018 (r : Model) : Yes (asgn r) (seeds 11018) :=
  moveClause r 11018 (sparseMask 0xf11aeb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3610 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed11019 (r : Model) : Yes (asgn r) (seeds 11019) :=
  moveClause r 11019 (sparseMask 0xd21aeb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3610 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2.1

theorem seed11020 (r : Model) : Yes (asgn r) (seeds 11020) :=
  moveClause r 11020 (sparseMask 0x1761aeb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3610 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11021 (r : Model) : Yes (asgn r) (seeds 11021) :=
  moveClause r 11021 (sparseMask 0xf51aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq3611 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed11022 (r : Model) : Yes (asgn r) (seeds 11022) :=
  moveClause r 11022 (sparseMask 0xd61aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq3611 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2.1

theorem seed11023 (r : Model) : Yes (asgn r) (seeds 11023) :=
  moveClause r 11023 (sparseMask 0x17a1aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq3611 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed11024 (r : Model) : Yes (asgn r) (seeds 11024) :=
  moveClause r 11024 (sparseMask 0xf91aef) (by decide +kernel) fun h =>
  let h0 := neg h (eq3612 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed11025 (r : Model) : Yes (asgn r) (seeds 11025) :=
  moveClause r 11025 (sparseMask 0xda1aef) (by decide +kernel) fun h =>
  let h0 := neg h (eq3612 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.1

theorem seed11026 (r : Model) : Yes (asgn r) (seeds 11026) :=
  moveClause r 11026 (sparseMask 0x17e1aef) (by decide +kernel) fun h =>
  let h0 := neg h (eq3612 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed11028 (r : Model) : Yes (asgn r) (seeds 11028) :=
  moveClause r 11028 (sparseMask 0xe60107011f) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq145 r) rfl
  let h2 := pos h (eq116 r) rfl
  h2 ((r.q.mono 7 4 5 h0 (swap r 5 7 h1)))

theorem seed11029 (r : Model) : Yes (asgn r) (seeds 11029) :=
  moveClause r 11029 (sparseMask 0x1070581069d) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq848 r) rfl
  let h2 := neg h (eq706 r) rfl
  r.q.route 7 4 5 h0 h1 h2

theorem seed11031 (r : Model) : Yes (asgn r) (seeds 11031) :=
  moveClause r 11031 (sparseMask 0x1321af1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3613 r) rfl
  let h1 := pos h (eq154 r) rfl
  h1 h0.2.1

theorem seed11032 (r : Model) : Yes (asgn r) (seeds 11032) :=
  moveClause r 11032 (sparseMask 0x14c1af1) (by decide +kernel) fun h =>
  let h0 := neg h (eq3613 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed11033 (r : Model) : Yes (asgn r) (seeds 11033) :=
  moveClause r 11033 (sparseMask 0x1761af3) (by decide +kernel) fun h =>
  let h0 := neg h (eq3614 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11034 (r : Model) : Yes (asgn r) (seeds 11034) :=
  moveClause r 11034 (sparseMask 0x17a1af5) (by decide +kernel) fun h =>
  let h0 := neg h (eq3615 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed11035 (r : Model) : Yes (asgn r) (seeds 11035) :=
  moveClause r 11035 (sparseMask 0x17e1af7) (by decide +kernel) fun h =>
  let h0 := neg h (eq3616 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed11037 (r : Model) : Yes (asgn r) (seeds 11037) :=
  moveClause r 11037 (sparseMask 0xea0107014b) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq167 r) rfl
  let h2 := pos h (eq118 r) rfl
  h2 ((r.q.mono 7 4 6 h0 (swap r 6 7 h1)))

theorem seed11038 (r : Model) : Yes (asgn r) (seeds 11038) :=
  moveClause r 11038 (sparseMask 0x107059b0771) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq954 r) rfl
  let h2 := neg h (eq719 r) rfl
  r.q.route 7 4 6 h0 h1 h2

theorem seed11040 (r : Model) : Yes (asgn r) (seeds 11040) :=
  moveClause r 11040 (sparseMask 0xf11af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3617 r) rfl
  let h1 := neg h (eq122 r) rfl
  h0.1 h1

theorem seed11041 (r : Model) : Yes (asgn r) (seeds 11041) :=
  moveClause r 11041 (sparseMask 0x1621af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3617 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.1

theorem seed11042 (r : Model) : Yes (asgn r) (seeds 11042) :=
  moveClause r 11042 (sparseMask 0x1761af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq3617 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11043 (r : Model) : Yes (asgn r) (seeds 11043) :=
  moveClause r 11043 (sparseMask 0xf51afb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3618 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed11044 (r : Model) : Yes (asgn r) (seeds 11044) :=
  moveClause r 11044 (sparseMask 0x1661afb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3618 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.1

theorem seed11045 (r : Model) : Yes (asgn r) (seeds 11045) :=
  moveClause r 11045 (sparseMask 0x17a1afb) (by decide +kernel) fun h =>
  let h0 := neg h (eq3618 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed11046 (r : Model) : Yes (asgn r) (seeds 11046) :=
  moveClause r 11046 (sparseMask 0xf91afd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3619 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed11047 (r : Model) : Yes (asgn r) (seeds 11047) :=
  moveClause r 11047 (sparseMask 0x16a1afd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3619 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.1

theorem seed11048 (r : Model) : Yes (asgn r) (seeds 11048) :=
  moveClause r 11048 (sparseMask 0x17e1afd) (by decide +kernel) fun h =>
  let h0 := neg h (eq3619 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed11050 (r : Model) : Yes (asgn r) (seeds 11050) :=
  moveClause r 11050 (sparseMask 0xf201070175) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq188 r) rfl
  let h2 := pos h (eq122 r) rfl
  h2 ((r.q.mono 7 4 8 h0 h1))

theorem seed11051 (r : Model) : Yes (asgn r) (seeds 11051) :=
  moveClause r 11051 (sparseMask 0x10705c907b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq990 r) rfl
  let h2 := neg h (eq742 r) rfl
  r.q.route 7 4 8 h0 h1 h2

theorem seed11052 (r : Model) : Yes (asgn r) (seeds 11052) :=
  moveClause r 11052 (sparseMask 0x51905b3083f) (by decide +kernel) fun h =>
  let h0 := neg h (eq731 r) rfl
  let h1 := neg h (eq654 r) rfl
  let h2 := neg h (eq1057 r) rfl
  r.q.triangle 7 4 8 h0 h1 h2

theorem seed11054 (r : Model) : Yes (asgn r) (seeds 11054) :=
  moveClause r 11054 (sparseMask 0xf51aff) (by decide +kernel) fun h =>
  let h0 := neg h (eq3620 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed11055 (r : Model) : Yes (asgn r) (seeds 11055) :=
  moveClause r 11055 (sparseMask 0x17a1aff) (by decide +kernel) fun h =>
  let h0 := neg h (eq3620 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.1

theorem seed11056 (r : Model) : Yes (asgn r) (seeds 11056) :=
  moveClause r 11056 (sparseMask 0x1a41aff) (by decide +kernel) fun h =>
  let h0 := neg h (eq3620 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed11057 (r : Model) : Yes (asgn r) (seeds 11057) :=
  moveClause r 11057 (sparseMask 0xf91b01) (by decide +kernel) fun h =>
  let h0 := neg h (eq3621 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed11058 (r : Model) : Yes (asgn r) (seeds 11058) :=
  moveClause r 11058 (sparseMask 0x17e1b01) (by decide +kernel) fun h =>
  let h0 := neg h (eq3621 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.1

theorem seed11059 (r : Model) : Yes (asgn r) (seeds 11059) :=
  moveClause r 11059 (sparseMask 0x1a81b01) (by decide +kernel) fun h =>
  let h0 := neg h (eq3621 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed11061 (r : Model) : Yes (asgn r) (seeds 11061) :=
  moveClause r 11061 (sparseMask 0xf601070179) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq190 r) rfl
  let h2 := pos h (eq124 r) rfl
  h2 ((r.q.mono 7 4 9 h0 h1))

theorem seed11062 (r : Model) : Yes (asgn r) (seeds 11062) :=
  moveClause r 11062 (sparseMask 0x10705dd07bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq993 r) rfl
  let h2 := neg h (eq752 r) rfl
  r.q.route 7 4 9 h0 h1 h2

theorem seed11063 (r : Model) : Yes (asgn r) (seeds 11063) :=
  moveClause r 11063 (sparseMask 0x51f05b3084d) (by decide +kernel) fun h =>
  let h0 := neg h (eq731 r) rfl
  let h1 := neg h (eq657 r) rfl
  let h2 := neg h (eq1064 r) rfl
  r.q.triangle 7 4 9 h0 h1 h2

theorem seed11065 (r : Model) : Yes (asgn r) (seeds 11065) :=
  moveClause r 11065 (sparseMask 0xf91b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq3622 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed11066 (r : Model) : Yes (asgn r) (seeds 11066) :=
  moveClause r 11066 (sparseMask 0x17e1b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq3622 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.1

theorem seed11067 (r : Model) : Yes (asgn r) (seeds 11067) :=
  moveClause r 11067 (sparseMask 0x1be1b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq3622 r) rfl
  let h1 := pos h (eq224 r) rfl
  h1 h0.2.2

theorem seed11069 (r : Model) : Yes (asgn r) (seeds 11069) :=
  moveClause r 11069 (sparseMask 0xfa0107017d) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq192 r) rfl
  let h2 := pos h (eq126 r) rfl
  h2 ((r.q.mono 7 4 10 h0 h1))

theorem seed11070 (r : Model) : Yes (asgn r) (seeds 11070) :=
  moveClause r 11070 (sparseMask 0x10705ed07c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq996 r) rfl
  let h2 := neg h (eq760 r) rfl
  r.q.route 7 4 10 h0 h1 h2

theorem seed11071 (r : Model) : Yes (asgn r) (seeds 11071) :=
  moveClause r 11071 (sparseMask 0x52505b30857) (by decide +kernel) fun h =>
  let h0 := neg h (eq731 r) rfl
  let h1 := neg h (eq660 r) rfl
  let h2 := neg h (eq1069 r) rfl
  r.q.triangle 7 4 10 h0 h1 h2

theorem seed11074 (r : Model) : Yes (asgn r) (seeds 11074) :=
  moveClause r 11074 (sparseMask 0x3000430135) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq35 r) rfl
  let h2 := pos h (eq25 r) rfl
  h2 (swap r 5 0 (r.q.mono 7 5 0 h0 (swap r 0 7 h1)))

theorem seed11075 (r : Model) : Yes (asgn r) (seeds 11075) :=
  moveClause r 11075 (sparseMask 0x310135016f) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq185 r) rfl
  let h2 := neg h (eq26 r) rfl
  r.q.route 7 5 0 h0 h1 h2

theorem seed11077 (r : Model) : Yes (asgn r) (seeds 11077) :=
  moveClause r 11077 (sparseMask 0xe1b05) (by decide +kernel) fun h =>
  let h0 := neg h (eq3623 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.2.1

theorem seed11078 (r : Model) : Yes (asgn r) (seeds 11078) :=
  moveClause r 11078 (sparseMask 0x1a1b07) (by decide +kernel) fun h =>
  let h0 := neg h (eq3624 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed11079 (r : Model) : Yes (asgn r) (seeds 11079) :=
  moveClause r 11079 (sparseMask 0x1761b07) (by decide +kernel) fun h =>
  let h0 := neg h (eq3624 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11080 (r : Model) : Yes (asgn r) (seeds 11080) :=
  moveClause r 11080 (sparseMask 0x1271b09) (by decide +kernel) fun h =>
  let h0 := neg h (eq3625 r) rfl
  let h1 := neg h (eq149 r) rfl
  h0.1 h1

theorem seed11081 (r : Model) : Yes (asgn r) (seeds 11081) :=
  moveClause r 11081 (sparseMask 0x201b09) (by decide +kernel) fun h =>
  let h0 := neg h (eq3625 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.2.1

theorem seed11082 (r : Model) : Yes (asgn r) (seeds 11082) :=
  moveClause r 11082 (sparseMask 0x17a1b09) (by decide +kernel) fun h =>
  let h0 := neg h (eq3625 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed11083 (r : Model) : Yes (asgn r) (seeds 11083) :=
  moveClause r 11083 (sparseMask 0x17e1b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3626 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed11085 (r : Model) : Yes (asgn r) (seeds 11085) :=
  moveClause r 11085 (sparseMask 0x2d00420135) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq24 r) rfl
  let h2 := pos h (eq34 r) rfl
  h2 (r.q.trans 7 5 1 h0 h1)

theorem seed11086 (r : Model) : Yes (asgn r) (seeds 11086) :=
  moveClause r 11086 (sparseMask 0xa00150135) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq12 r) rfl
  let h2 := pos h (eq6 r) rfl
  h2 (swap r 5 1 (r.q.mono 7 5 1 h0 (swap r 1 7 h1)))

theorem seed11087 (r : Model) : Yes (asgn r) (seeds 11087) :=
  moveClause r 11087 (sparseMask 0x13501dd029b) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq335 r) rfl
  let h2 := neg h (eq240 r) rfl
  r.q.route 7 5 1 h0 h1 h2

theorem seed11089 (r : Model) : Yes (asgn r) (seeds 11089) :=
  moveClause r 11089 (sparseMask 0x381b0d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3627 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.2.1

theorem seed11090 (r : Model) : Yes (asgn r) (seeds 11090) :=
  moveClause r 11090 (sparseMask 0x4c1b0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3628 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.2.1

theorem seed11091 (r : Model) : Yes (asgn r) (seeds 11091) :=
  moveClause r 11091 (sparseMask 0x1761b0f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3628 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11092 (r : Model) : Yes (asgn r) (seeds 11092) :=
  moveClause r 11092 (sparseMask 0x561b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq3629 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.2.1

theorem seed11093 (r : Model) : Yes (asgn r) (seeds 11093) :=
  moveClause r 11093 (sparseMask 0x17a1b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq3629 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed11094 (r : Model) : Yes (asgn r) (seeds 11094) :=
  moveClause r 11094 (sparseMask 0x12b1b13) (by decide +kernel) fun h =>
  let h0 := neg h (eq3630 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed11095 (r : Model) : Yes (asgn r) (seeds 11095) :=
  moveClause r 11095 (sparseMask 0x601b13) (by decide +kernel) fun h =>
  let h0 := neg h (eq3630 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2.1

theorem seed11096 (r : Model) : Yes (asgn r) (seeds 11096) :=
  moveClause r 11096 (sparseMask 0x17e1b13) (by decide +kernel) fun h =>
  let h0 := neg h (eq3630 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed11098 (r : Model) : Yes (asgn r) (seeds 11098) :=
  moveClause r 11098 (sparseMask 0x8b00940135) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq71 r) rfl
  let h2 := pos h (eq75 r) rfl
  h2 (r.q.trans 7 5 2 h0 h1)

theorem seed11099 (r : Model) : Yes (asgn r) (seeds 11099) :=
  moveClause r 11099 (sparseMask 0x7200790135) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq62 r) rfl
  let h2 := pos h (eq58 r) rfl
  h2 (swap r 5 2 (r.q.mono 7 5 2 h0 (swap r 2 7 h1)))

theorem seed11100 (r : Model) : Yes (asgn r) (seeds 11100) :=
  moveClause r 11100 (sparseMask 0x13502f103a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq470 r) rfl
  let h2 := neg h (eq378 r) rfl
  r.q.route 7 5 2 h0 h1 h2

theorem seed11102 (r : Model) : Yes (asgn r) (seeds 11102) :=
  moveClause r 11102 (sparseMask 0x901b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq3631 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2.1

theorem seed11103 (r : Model) : Yes (asgn r) (seeds 11103) :=
  moveClause r 11103 (sparseMask 0x1761b17) (by decide +kernel) fun h =>
  let h0 := neg h (eq3632 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11104 (r : Model) : Yes (asgn r) (seeds 11104) :=
  moveClause r 11104 (sparseMask 0x17a1b19) (by decide +kernel) fun h =>
  let h0 := neg h (eq3633 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed11105 (r : Model) : Yes (asgn r) (seeds 11105) :=
  moveClause r 11105 (sparseMask 0x17e1b1b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3634 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed11107 (r : Model) : Yes (asgn r) (seeds 11107) :=
  moveClause r 11107 (sparseMask 0xc500ce0135) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq100 r) rfl
  let h2 := pos h (eq104 r) rfl
  h2 (r.q.trans 7 5 3 h0 h1)

theorem seed11108 (r : Model) : Yes (asgn r) (seeds 11108) :=
  moveClause r 11108 (sparseMask 0xac00b30135) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq91 r) rfl
  let h2 := pos h (eq87 r) rfl
  h2 (swap r 5 3 (r.q.mono 7 5 3 h0 (swap r 3 7 h1)))

theorem seed11109 (r : Model) : Yes (asgn r) (seeds 11109) :=
  moveClause r 11109 (sparseMask 0x13503ff04b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq602 r) rfl
  let h2 := neg h (eq513 r) rfl
  r.q.route 7 5 3 h0 h1 h2

theorem seed11111 (r : Model) : Yes (asgn r) (seeds 11111) :=
  moveClause r 11111 (sparseMask 0x11b1b1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3635 r) rfl
  let h1 := neg h (eq143 r) rfl
  h0.1 h1

theorem seed11112 (r : Model) : Yes (asgn r) (seeds 11112) :=
  moveClause r 11112 (sparseMask 0x14c1b1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3635 r) rfl
  let h1 := pos h (eq167 r) rfl
  h1 h0.2.2

theorem seed11113 (r : Model) : Yes (asgn r) (seeds 11113) :=
  moveClause r 11113 (sparseMask 0x1761b1f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3636 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11114 (r : Model) : Yes (asgn r) (seeds 11114) :=
  moveClause r 11114 (sparseMask 0x17a1b21) (by decide +kernel) fun h =>
  let h0 := neg h (eq3637 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed11115 (r : Model) : Yes (asgn r) (seeds 11115) :=
  moveClause r 11115 (sparseMask 0xda1b23) (by decide +kernel) fun h =>
  let h0 := neg h (eq3638 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2.1

theorem seed11116 (r : Model) : Yes (asgn r) (seeds 11116) :=
  moveClause r 11116 (sparseMask 0x17e1b23) (by decide +kernel) fun h =>
  let h0 := neg h (eq3638 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed11118 (r : Model) : Yes (asgn r) (seeds 11118) :=
  moveClause r 11118 (sparseMask 0xff01080135) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq129 r) rfl
  let h2 := pos h (eq133 r) rfl
  h2 (r.q.trans 7 5 4 h0 h1)

theorem seed11119 (r : Model) : Yes (asgn r) (seeds 11119) :=
  moveClause r 11119 (sparseMask 0xe600ed0135) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq120 r) rfl
  let h2 := pos h (eq116 r) rfl
  h2 (swap r 5 4 (r.q.mono 7 5 4 h0 (swap r 4 7 h1)))

theorem seed11120 (r : Model) : Yes (asgn r) (seeds 11120) :=
  moveClause r 11120 (sparseMask 0x135050705b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq731 r) rfl
  let h2 := neg h (eq645 r) rfl
  r.q.route 7 5 4 h0 h1 h2

theorem seed11122 (r : Model) : Yes (asgn r) (seeds 11122) :=
  moveClause r 11122 (sparseMask 0x1041b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq3639 r) rfl
  let h1 := pos h (eq131 r) rfl
  h1 h0.2.1

theorem seed11123 (r : Model) : Yes (asgn r) (seeds 11123) :=
  moveClause r 11123 (sparseMask 0x1761b27) (by decide +kernel) fun h =>
  let h0 := neg h (eq3640 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11124 (r : Model) : Yes (asgn r) (seeds 11124) :=
  moveClause r 11124 (sparseMask 0x17a1b29) (by decide +kernel) fun h =>
  let h0 := neg h (eq3641 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed11125 (r : Model) : Yes (asgn r) (seeds 11125) :=
  moveClause r 11125 (sparseMask 0x17e1b2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3642 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed11127 (r : Model) : Yes (asgn r) (seeds 11127) :=
  moveClause r 11127 (sparseMask 0x11c0135014b) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq167 r) rfl
  let h2 := pos h (eq143 r) rfl
  h2 ((r.q.mono 7 5 6 h0 (swap r 6 7 h1)))

theorem seed11128 (r : Model) : Yes (asgn r) (seeds 11128) :=
  moveClause r 11128 (sparseMask 0x13506870771) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq954 r) rfl
  let h2 := neg h (eq837 r) rfl
  r.q.route 7 5 6 h0 h1 h2

theorem seed11130 (r : Model) : Yes (asgn r) (seeds 11130) :=
  moveClause r 11130 (sparseMask 0x1621b2d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3643 r) rfl
  let h1 := pos h (eq178 r) rfl
  h1 h0.2.1

theorem seed11131 (r : Model) : Yes (asgn r) (seeds 11131) :=
  moveClause r 11131 (sparseMask 0x1761b2d) (by decide +kernel) fun h =>
  let h0 := neg h (eq3643 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

theorem seed11132 (r : Model) : Yes (asgn r) (seeds 11132) :=
  moveClause r 11132 (sparseMask 0x1661b2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3644 r) rfl
  let h1 := pos h (eq180 r) rfl
  h1 h0.2.1

theorem seed11133 (r : Model) : Yes (asgn r) (seeds 11133) :=
  moveClause r 11133 (sparseMask 0x17a1b2f) (by decide +kernel) fun h =>
  let h0 := neg h (eq3644 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.2

theorem seed11134 (r : Model) : Yes (asgn r) (seeds 11134) :=
  moveClause r 11134 (sparseMask 0x16a1b31) (by decide +kernel) fun h =>
  let h0 := neg h (eq3645 r) rfl
  let h1 := pos h (eq182 r) rfl
  h1 h0.2.1

theorem seed11135 (r : Model) : Yes (asgn r) (seeds 11135) :=
  moveClause r 11135 (sparseMask 0x17e1b31) (by decide +kernel) fun h =>
  let h0 := neg h (eq3645 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.2

theorem seed11137 (r : Model) : Yes (asgn r) (seeds 11137) :=
  moveClause r 11137 (sparseMask 0x12401350175) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq188 r) rfl
  let h2 := pos h (eq147 r) rfl
  h2 ((r.q.mono 7 5 8 h0 h1))

theorem seed11138 (r : Model) : Yes (asgn r) (seeds 11138) :=
  moveClause r 11138 (sparseMask 0x13506b107b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq990 r) rfl
  let h2 := neg h (eq858 r) rfl
  r.q.route 7 5 8 h0 h1 h2

theorem seed11140 (r : Model) : Yes (asgn r) (seeds 11140) :=
  moveClause r 11140 (sparseMask 0x17a1b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq3646 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2.1

theorem seed11141 (r : Model) : Yes (asgn r) (seeds 11141) :=
  moveClause r 11141 (sparseMask 0x1a41b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq3646 r) rfl
  let h1 := pos h (eq211 r) rfl
  h1 h0.2.2

theorem seed11142 (r : Model) : Yes (asgn r) (seeds 11142) :=
  moveClause r 11142 (sparseMask 0x17e1b35) (by decide +kernel) fun h =>
  let h0 := neg h (eq3647 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.1

theorem seed11143 (r : Model) : Yes (asgn r) (seeds 11143) :=
  moveClause r 11143 (sparseMask 0x1a81b35) (by decide +kernel) fun h =>
  let h0 := neg h (eq3647 r) rfl
  let h1 := pos h (eq213 r) rfl
  h1 h0.2.2

theorem seed11145 (r : Model) : Yes (asgn r) (seeds 11145) :=
  moveClause r 11145 (sparseMask 0x12801350179) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq190 r) rfl
  let h2 := pos h (eq149 r) rfl
  h2 ((r.q.mono 7 5 9 h0 h1))

theorem seed11147 (r : Model) : Yes (asgn r) (seeds 11147) :=
  moveClause r 11147 (sparseMask 0x12b1b37) (by decide +kernel) fun h =>
  let h0 := neg h (eq3648 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed11148 (r : Model) : Yes (asgn r) (seeds 11148) :=
  moveClause r 11148 (sparseMask 0x17e1b37) (by decide +kernel) fun h =>
  let h0 := neg h (eq3648 r) rfl
  let h1 := pos h (eq192 r) rfl
  h1 h0.2.1

theorem seed11150 (r : Model) : Yes (asgn r) (seeds 11150) :=
  moveClause r 11150 (sparseMask 0x12c0135017d) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq192 r) rfl
  let h2 := pos h (eq151 r) rfl
  h2 ((r.q.mono 7 5 10 h0 h1))

theorem seed11151 (r : Model) : Yes (asgn r) (seeds 11151) :=
  moveClause r 11151 (sparseMask 0x13506d107c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq996 r) rfl
  let h2 := neg h (eq874 r) rfl
  r.q.route 7 5 10 h0 h1 h2

theorem seed11154 (r : Model) : Yes (asgn r) (seeds 11154) :=
  moveClause r 11154 (sparseMask 0x3a0043015d) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq35 r) rfl
  let h2 := pos h (eq30 r) rfl
  h2 (swap r 6 0 (r.q.mono 7 6 0 h0 (swap r 0 7 h1)))

theorem seed11155 (r : Model) : Yes (asgn r) (seeds 11155) :=
  moveClause r 11155 (sparseMask 0x3b015d016f) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq185 r) rfl
  let h2 := neg h (eq31 r) rfl
  r.q.route 7 6 0 h0 h1 h2

theorem seed11157 (r : Model) : Yes (asgn r) (seeds 11157) :=
  moveClause r 11157 (sparseMask 0x81b39) (by decide +kernel) fun h =>
  let h0 := neg h (eq3649 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.2.1

theorem seed11158 (r : Model) : Yes (asgn r) (seeds 11158) :=
  moveClause r 11158 (sparseMask 0x1a1b3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3650 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.2.1

theorem seed11159 (r : Model) : Yes (asgn r) (seeds 11159) :=
  moveClause r 11159 (sparseMask 0x1761b3b) (by decide +kernel) fun h =>
  let h0 := neg h (eq3650 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2.2

end ElevenFiveSAT
