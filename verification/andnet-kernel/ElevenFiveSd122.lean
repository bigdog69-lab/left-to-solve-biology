import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed21960 (r : Model) : Yes (asgn r) (seeds 21960) :=
  moveClause r 21960 (sparseMask 0x30103013) (by decide +kernel) fun h =>
  let h0 := neg h (eq6449 r) rfl
  let h1 := pos h (eq6447 r) rfl
  h1 h0.2

theorem seed21961 (r : Model) : Yes (asgn r) (seeds 21961) :=
  moveClause r 21961 (sparseMask 0x300f30123014) (by decide +kernel) fun h =>
  let h0 := pos h (eq6449 r) rfl
  let h1 := pos h (eq6448 r) rfl
  let h2 := neg h (eq6447 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21963 (r : Model) : Yes (asgn r) (seeds 21963) :=
  moveClause r 21963 (sparseMask 0xd13015) (by decide +kernel) fun h =>
  let h0 := neg h (eq6450 r) rfl
  let h1 := neg h (eq106 r) rfl
  h0.1 h1

theorem seed21964 (r : Model) : Yes (asgn r) (seeds 21964) :=
  moveClause r 21964 (sparseMask 0xd63015) (by decide +kernel) fun h =>
  let h0 := neg h (eq6450 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2

theorem seed21965 (r : Model) : Yes (asgn r) (seeds 21965) :=
  moveClause r 21965 (sparseMask 0xd200d53016) (by decide +kernel) fun h =>
  let h0 := pos h (eq6450 r) rfl
  let h1 := pos h (eq106 r) rfl
  let h2 := neg h (eq108 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21966 (r : Model) : Yes (asgn r) (seeds 21966) :=
  moveClause r 21966 (sparseMask 0x30153017) (by decide +kernel) fun h =>
  let h0 := neg h (eq6451 r) rfl
  let h1 := neg h (eq6450 r) rfl
  h0.1 h1

theorem seed21967 (r : Model) : Yes (asgn r) (seeds 21967) :=
  moveClause r 21967 (sparseMask 0x30143017) (by decide +kernel) fun h =>
  let h0 := neg h (eq6451 r) rfl
  let h1 := pos h (eq6449 r) rfl
  h1 h0.2

theorem seed21968 (r : Model) : Yes (asgn r) (seeds 21968) :=
  moveClause r 21968 (sparseMask 0x301330163018) (by decide +kernel) fun h =>
  let h0 := pos h (eq6451 r) rfl
  let h1 := pos h (eq6450 r) rfl
  let h2 := neg h (eq6449 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21970 (r : Model) : Yes (asgn r) (seeds 21970) :=
  moveClause r 21970 (sparseMask 0x10b3019) (by decide +kernel) fun h =>
  let h0 := neg h (eq6452 r) rfl
  let h1 := neg h (eq135 r) rfl
  h0.1 h1

theorem seed21971 (r : Model) : Yes (asgn r) (seeds 21971) :=
  moveClause r 21971 (sparseMask 0x1103019) (by decide +kernel) fun h =>
  let h0 := neg h (eq6452 r) rfl
  let h1 := pos h (eq137 r) rfl
  h1 h0.2

theorem seed21972 (r : Model) : Yes (asgn r) (seeds 21972) :=
  moveClause r 21972 (sparseMask 0x3019301b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6453 r) rfl
  let h1 := neg h (eq6452 r) rfl
  h0.1 h1

theorem seed21973 (r : Model) : Yes (asgn r) (seeds 21973) :=
  moveClause r 21973 (sparseMask 0x3018301b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6453 r) rfl
  let h1 := pos h (eq6451 r) rfl
  h1 h0.2

theorem seed21974 (r : Model) : Yes (asgn r) (seeds 21974) :=
  moveClause r 21974 (sparseMask 0x3017301a301c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6453 r) rfl
  let h1 := pos h (eq6452 r) rfl
  let h2 := neg h (eq6451 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21976 (r : Model) : Yes (asgn r) (seeds 21976) :=
  moveClause r 21976 (sparseMask 0x57301d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6454 r) rfl
  let h1 := neg h (eq45 r) rfl
  h0.1 h1

theorem seed21977 (r : Model) : Yes (asgn r) (seeds 21977) :=
  moveClause r 21977 (sparseMask 0x4e301d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6454 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2

theorem seed21978 (r : Model) : Yes (asgn r) (seeds 21978) :=
  moveClause r 21978 (sparseMask 0x4d0058301e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6454 r) rfl
  let h1 := pos h (eq45 r) rfl
  let h2 := neg h (eq40 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21979 (r : Model) : Yes (asgn r) (seeds 21979) :=
  moveClause r 21979 (sparseMask 0x301d301f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6455 r) rfl
  let h1 := neg h (eq6454 r) rfl
  h0.1 h1

theorem seed21980 (r : Model) : Yes (asgn r) (seeds 21980) :=
  moveClause r 21980 (sparseMask 0x301c301f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6455 r) rfl
  let h1 := pos h (eq6453 r) rfl
  h1 h0.2

theorem seed21981 (r : Model) : Yes (asgn r) (seeds 21981) :=
  moveClause r 21981 (sparseMask 0x301b301e3020) (by decide +kernel) fun h =>
  let h0 := pos h (eq6455 r) rfl
  let h1 := pos h (eq6454 r) rfl
  let h2 := neg h (eq6453 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21983 (r : Model) : Yes (asgn r) (seeds 21983) :=
  moveClause r 21983 (sparseMask 0x213021) (by decide +kernel) fun h =>
  let h0 := neg h (eq6456 r) rfl
  let h1 := neg h (eq18 r) rfl
  h0.1 h1

theorem seed21984 (r : Model) : Yes (asgn r) (seeds 21984) :=
  moveClause r 21984 (sparseMask 0x1c3021) (by decide +kernel) fun h =>
  let h0 := neg h (eq6456 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2

theorem seed21985 (r : Model) : Yes (asgn r) (seeds 21985) :=
  moveClause r 21985 (sparseMask 0x30203023) (by decide +kernel) fun h =>
  let h0 := neg h (eq6457 r) rfl
  let h1 := pos h (eq6455 r) rfl
  h1 h0.2

theorem seed21986 (r : Model) : Yes (asgn r) (seeds 21986) :=
  moveClause r 21986 (sparseMask 0x301f30223024) (by decide +kernel) fun h =>
  let h0 := pos h (eq6457 r) rfl
  let h1 := pos h (eq6456 r) rfl
  let h2 := neg h (eq6455 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21988 (r : Model) : Yes (asgn r) (seeds 21988) :=
  moveClause r 21988 (sparseMask 0x813025) (by decide +kernel) fun h =>
  let h0 := neg h (eq6458 r) rfl
  let h1 := neg h (eq66 r) rfl
  h0.1 h1

theorem seed21989 (r : Model) : Yes (asgn r) (seeds 21989) :=
  moveClause r 21989 (sparseMask 0x7e3025) (by decide +kernel) fun h =>
  let h0 := neg h (eq6458 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2

theorem seed21990 (r : Model) : Yes (asgn r) (seeds 21990) :=
  moveClause r 21990 (sparseMask 0x30243027) (by decide +kernel) fun h =>
  let h0 := neg h (eq6459 r) rfl
  let h1 := pos h (eq6457 r) rfl
  h1 h0.2

theorem seed21991 (r : Model) : Yes (asgn r) (seeds 21991) :=
  moveClause r 21991 (sparseMask 0x302330263028) (by decide +kernel) fun h =>
  let h0 := pos h (eq6459 r) rfl
  let h1 := pos h (eq6458 r) rfl
  let h2 := neg h (eq6457 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21993 (r : Model) : Yes (asgn r) (seeds 21993) :=
  moveClause r 21993 (sparseMask 0xbb3029) (by decide +kernel) fun h =>
  let h0 := neg h (eq6460 r) rfl
  let h1 := neg h (eq95 r) rfl
  h0.1 h1

theorem seed21994 (r : Model) : Yes (asgn r) (seeds 21994) :=
  moveClause r 21994 (sparseMask 0xb83029) (by decide +kernel) fun h =>
  let h0 := neg h (eq6460 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2

theorem seed21995 (r : Model) : Yes (asgn r) (seeds 21995) :=
  moveClause r 21995 (sparseMask 0xb700bc302a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6460 r) rfl
  let h1 := pos h (eq95 r) rfl
  let h2 := neg h (eq93 r) rfl
  h0 ⟨h1,h2⟩

theorem seed21996 (r : Model) : Yes (asgn r) (seeds 21996) :=
  moveClause r 21996 (sparseMask 0x3029302b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6461 r) rfl
  let h1 := neg h (eq6460 r) rfl
  h0.1 h1

theorem seed21997 (r : Model) : Yes (asgn r) (seeds 21997) :=
  moveClause r 21997 (sparseMask 0x3028302b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6461 r) rfl
  let h1 := pos h (eq6459 r) rfl
  h1 h0.2

theorem seed21998 (r : Model) : Yes (asgn r) (seeds 21998) :=
  moveClause r 21998 (sparseMask 0x3027302a302c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6461 r) rfl
  let h1 := pos h (eq6460 r) rfl
  let h2 := neg h (eq6459 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22000 (r : Model) : Yes (asgn r) (seeds 22000) :=
  moveClause r 22000 (sparseMask 0xf5302d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6462 r) rfl
  let h1 := neg h (eq124 r) rfl
  h0.1 h1

theorem seed22001 (r : Model) : Yes (asgn r) (seeds 22001) :=
  moveClause r 22001 (sparseMask 0xf2302d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6462 r) rfl
  let h1 := pos h (eq122 r) rfl
  h1 h0.2

theorem seed22002 (r : Model) : Yes (asgn r) (seeds 22002) :=
  moveClause r 22002 (sparseMask 0xf100f6302e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6462 r) rfl
  let h1 := pos h (eq124 r) rfl
  let h2 := neg h (eq122 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22003 (r : Model) : Yes (asgn r) (seeds 22003) :=
  moveClause r 22003 (sparseMask 0x302c302f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6463 r) rfl
  let h1 := pos h (eq6461 r) rfl
  h1 h0.2

theorem seed22004 (r : Model) : Yes (asgn r) (seeds 22004) :=
  moveClause r 22004 (sparseMask 0x302b302e3030) (by decide +kernel) fun h =>
  let h0 := pos h (eq6463 r) rfl
  let h1 := pos h (eq6462 r) rfl
  let h2 := neg h (eq6461 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22006 (r : Model) : Yes (asgn r) (seeds 22006) :=
  moveClause r 22006 (sparseMask 0x1273031) (by decide +kernel) fun h =>
  let h0 := neg h (eq6464 r) rfl
  let h1 := neg h (eq149 r) rfl
  h0.1 h1

theorem seed22007 (r : Model) : Yes (asgn r) (seeds 22007) :=
  moveClause r 22007 (sparseMask 0x1243031) (by decide +kernel) fun h =>
  let h0 := neg h (eq6464 r) rfl
  let h1 := pos h (eq147 r) rfl
  h1 h0.2

theorem seed22008 (r : Model) : Yes (asgn r) (seeds 22008) :=
  moveClause r 22008 (sparseMask 0x30303033) (by decide +kernel) fun h =>
  let h0 := neg h (eq6465 r) rfl
  let h1 := pos h (eq6463 r) rfl
  h1 h0.2

theorem seed22009 (r : Model) : Yes (asgn r) (seeds 22009) :=
  moveClause r 22009 (sparseMask 0x302f30323034) (by decide +kernel) fun h =>
  let h0 := pos h (eq6465 r) rfl
  let h1 := pos h (eq6464 r) rfl
  let h2 := neg h (eq6463 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22011 (r : Model) : Yes (asgn r) (seeds 22011) :=
  moveClause r 22011 (sparseMask 0x1533035) (by decide +kernel) fun h =>
  let h0 := neg h (eq6466 r) rfl
  let h1 := neg h (eq171 r) rfl
  h0.1 h1

theorem seed22012 (r : Model) : Yes (asgn r) (seeds 22012) :=
  moveClause r 22012 (sparseMask 0x1503035) (by decide +kernel) fun h =>
  let h0 := neg h (eq6466 r) rfl
  let h1 := pos h (eq169 r) rfl
  h1 h0.2

theorem seed22013 (r : Model) : Yes (asgn r) (seeds 22013) :=
  moveClause r 22013 (sparseMask 0x30343037) (by decide +kernel) fun h =>
  let h0 := neg h (eq6467 r) rfl
  let h1 := pos h (eq6465 r) rfl
  h1 h0.2

theorem seed22014 (r : Model) : Yes (asgn r) (seeds 22014) :=
  moveClause r 22014 (sparseMask 0x303330363038) (by decide +kernel) fun h =>
  let h0 := pos h (eq6467 r) rfl
  let h1 := pos h (eq6466 r) rfl
  let h2 := neg h (eq6465 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22016 (r : Model) : Yes (asgn r) (seeds 22016) :=
  moveClause r 22016 (sparseMask 0x1793039) (by decide +kernel) fun h =>
  let h0 := neg h (eq6468 r) rfl
  let h1 := neg h (eq190 r) rfl
  h0.1 h1

theorem seed22017 (r : Model) : Yes (asgn r) (seeds 22017) :=
  moveClause r 22017 (sparseMask 0x1763039) (by decide +kernel) fun h =>
  let h0 := neg h (eq6468 r) rfl
  let h1 := pos h (eq188 r) rfl
  h1 h0.2

theorem seed22018 (r : Model) : Yes (asgn r) (seeds 22018) :=
  moveClause r 22018 (sparseMask 0x3038303b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6469 r) rfl
  let h1 := pos h (eq6467 r) rfl
  h1 h0.2

theorem seed22019 (r : Model) : Yes (asgn r) (seeds 22019) :=
  moveClause r 22019 (sparseMask 0x3037303a303c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6469 r) rfl
  let h1 := pos h (eq6468 r) rfl
  let h2 := neg h (eq6467 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22022 (r : Model) : Yes (asgn r) (seeds 22022) :=
  moveClause r 22022 (sparseMask 0x1f303d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6472 r) rfl
  let h1 := neg h (eq17 r) rfl
  h0.1 h1

theorem seed22023 (r : Model) : Yes (asgn r) (seeds 22023) :=
  moveClause r 22023 (sparseMask 0x26303d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6472 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.2

theorem seed22024 (r : Model) : Yes (asgn r) (seeds 22024) :=
  moveClause r 22024 (sparseMask 0x200025303e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6472 r) rfl
  let h1 := pos h (eq17 r) rfl
  let h2 := neg h (eq20 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22026 (r : Model) : Yes (asgn r) (seeds 22026) :=
  moveClause r 22026 (sparseMask 0x55303f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6473 r) rfl
  let h1 := neg h (eq44 r) rfl
  h0.1 h1

theorem seed22027 (r : Model) : Yes (asgn r) (seeds 22027) :=
  moveClause r 22027 (sparseMask 0x60303f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6473 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.2

theorem seed22028 (r : Model) : Yes (asgn r) (seeds 22028) :=
  moveClause r 22028 (sparseMask 0x56005f3040) (by decide +kernel) fun h =>
  let h0 := pos h (eq6473 r) rfl
  let h1 := pos h (eq44 r) rfl
  let h2 := neg h (eq49 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22029 (r : Model) : Yes (asgn r) (seeds 22029) :=
  moveClause r 22029 (sparseMask 0x303f3041) (by decide +kernel) fun h =>
  let h0 := neg h (eq6474 r) rfl
  let h1 := neg h (eq6473 r) rfl
  h0.1 h1

theorem seed22030 (r : Model) : Yes (asgn r) (seeds 22030) :=
  moveClause r 22030 (sparseMask 0x303d3041) (by decide +kernel) fun h =>
  let h0 := neg h (eq6474 r) rfl
  let h1 := neg h (eq6472 r) rfl
  h0.2 h1

theorem seed22031 (r : Model) : Yes (asgn r) (seeds 22031) :=
  moveClause r 22031 (sparseMask 0x303e30403042) (by decide +kernel) fun h =>
  let h0 := pos h (eq6474 r) rfl
  let h1 := pos h (eq6473 r) rfl
  let h2 := pos h (eq6472 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22033 (r : Model) : Yes (asgn r) (seeds 22033) :=
  moveClause r 22033 (sparseMask 0x9b3043) (by decide +kernel) fun h =>
  let h0 := neg h (eq6475 r) rfl
  let h1 := neg h (eq79 r) rfl
  h0.1 h1

theorem seed22034 (r : Model) : Yes (asgn r) (seeds 22034) :=
  moveClause r 22034 (sparseMask 0xa03043) (by decide +kernel) fun h =>
  let h0 := neg h (eq6475 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2

theorem seed22035 (r : Model) : Yes (asgn r) (seeds 22035) :=
  moveClause r 22035 (sparseMask 0x9c009f3044) (by decide +kernel) fun h =>
  let h0 := pos h (eq6475 r) rfl
  let h1 := pos h (eq79 r) rfl
  let h2 := neg h (eq81 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22036 (r : Model) : Yes (asgn r) (seeds 22036) :=
  moveClause r 22036 (sparseMask 0x30433045) (by decide +kernel) fun h =>
  let h0 := neg h (eq6476 r) rfl
  let h1 := neg h (eq6475 r) rfl
  h0.1 h1

theorem seed22037 (r : Model) : Yes (asgn r) (seeds 22037) :=
  moveClause r 22037 (sparseMask 0x30423045) (by decide +kernel) fun h =>
  let h0 := neg h (eq6476 r) rfl
  let h1 := pos h (eq6474 r) rfl
  h1 h0.2

theorem seed22038 (r : Model) : Yes (asgn r) (seeds 22038) :=
  moveClause r 22038 (sparseMask 0x304130443046) (by decide +kernel) fun h =>
  let h0 := pos h (eq6476 r) rfl
  let h1 := pos h (eq6475 r) rfl
  let h2 := neg h (eq6474 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22040 (r : Model) : Yes (asgn r) (seeds 22040) :=
  moveClause r 22040 (sparseMask 0xd53047) (by decide +kernel) fun h =>
  let h0 := neg h (eq6477 r) rfl
  let h1 := neg h (eq108 r) rfl
  h0.1 h1

theorem seed22041 (r : Model) : Yes (asgn r) (seeds 22041) :=
  moveClause r 22041 (sparseMask 0xda3047) (by decide +kernel) fun h =>
  let h0 := neg h (eq6477 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2

theorem seed22042 (r : Model) : Yes (asgn r) (seeds 22042) :=
  moveClause r 22042 (sparseMask 0xd600d93048) (by decide +kernel) fun h =>
  let h0 := pos h (eq6477 r) rfl
  let h1 := pos h (eq108 r) rfl
  let h2 := neg h (eq110 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22043 (r : Model) : Yes (asgn r) (seeds 22043) :=
  moveClause r 22043 (sparseMask 0x30473049) (by decide +kernel) fun h =>
  let h0 := neg h (eq6478 r) rfl
  let h1 := neg h (eq6477 r) rfl
  h0.1 h1

theorem seed22044 (r : Model) : Yes (asgn r) (seeds 22044) :=
  moveClause r 22044 (sparseMask 0x30463049) (by decide +kernel) fun h =>
  let h0 := neg h (eq6478 r) rfl
  let h1 := pos h (eq6476 r) rfl
  h1 h0.2

theorem seed22045 (r : Model) : Yes (asgn r) (seeds 22045) :=
  moveClause r 22045 (sparseMask 0x30453048304a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6478 r) rfl
  let h1 := pos h (eq6477 r) rfl
  let h2 := neg h (eq6476 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22047 (r : Model) : Yes (asgn r) (seeds 22047) :=
  moveClause r 22047 (sparseMask 0x10f304b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6479 r) rfl
  let h1 := neg h (eq137 r) rfl
  h0.1 h1

theorem seed22048 (r : Model) : Yes (asgn r) (seeds 22048) :=
  moveClause r 22048 (sparseMask 0x114304b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6479 r) rfl
  let h1 := pos h (eq139 r) rfl
  h1 h0.2

theorem seed22049 (r : Model) : Yes (asgn r) (seeds 22049) :=
  moveClause r 22049 (sparseMask 0x1100113304c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6479 r) rfl
  let h1 := pos h (eq137 r) rfl
  let h2 := neg h (eq139 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22050 (r : Model) : Yes (asgn r) (seeds 22050) :=
  moveClause r 22050 (sparseMask 0x304b304d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6480 r) rfl
  let h1 := neg h (eq6479 r) rfl
  h0.1 h1

theorem seed22051 (r : Model) : Yes (asgn r) (seeds 22051) :=
  moveClause r 22051 (sparseMask 0x304a304d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6480 r) rfl
  let h1 := pos h (eq6478 r) rfl
  h1 h0.2

theorem seed22052 (r : Model) : Yes (asgn r) (seeds 22052) :=
  moveClause r 22052 (sparseMask 0x3049304c304e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6480 r) rfl
  let h1 := pos h (eq6479 r) rfl
  let h2 := neg h (eq6478 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22054 (r : Model) : Yes (asgn r) (seeds 22054) :=
  moveClause r 22054 (sparseMask 0x61304f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6481 r) rfl
  let h1 := neg h (eq50 r) rfl
  h0.1 h1

theorem seed22055 (r : Model) : Yes (asgn r) (seeds 22055) :=
  moveClause r 22055 (sparseMask 0x58304f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6481 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2

theorem seed22056 (r : Model) : Yes (asgn r) (seeds 22056) :=
  moveClause r 22056 (sparseMask 0x5700623050) (by decide +kernel) fun h =>
  let h0 := pos h (eq6481 r) rfl
  let h1 := pos h (eq50 r) rfl
  let h2 := neg h (eq45 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22057 (r : Model) : Yes (asgn r) (seeds 22057) :=
  moveClause r 22057 (sparseMask 0x304f3051) (by decide +kernel) fun h =>
  let h0 := neg h (eq6482 r) rfl
  let h1 := neg h (eq6481 r) rfl
  h0.1 h1

theorem seed22058 (r : Model) : Yes (asgn r) (seeds 22058) :=
  moveClause r 22058 (sparseMask 0x304e3051) (by decide +kernel) fun h =>
  let h0 := neg h (eq6482 r) rfl
  let h1 := pos h (eq6480 r) rfl
  h1 h0.2

theorem seed22059 (r : Model) : Yes (asgn r) (seeds 22059) :=
  moveClause r 22059 (sparseMask 0x304d30503052) (by decide +kernel) fun h =>
  let h0 := pos h (eq6482 r) rfl
  let h1 := pos h (eq6481 r) rfl
  let h2 := neg h (eq6480 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22061 (r : Model) : Yes (asgn r) (seeds 22061) :=
  moveClause r 22061 (sparseMask 0x273053) (by decide +kernel) fun h =>
  let h0 := neg h (eq6483 r) rfl
  let h1 := neg h (eq21 r) rfl
  h0.1 h1

theorem seed22062 (r : Model) : Yes (asgn r) (seeds 22062) :=
  moveClause r 22062 (sparseMask 0x223053) (by decide +kernel) fun h =>
  let h0 := neg h (eq6483 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2

theorem seed22063 (r : Model) : Yes (asgn r) (seeds 22063) :=
  moveClause r 22063 (sparseMask 0x2100283054) (by decide +kernel) fun h =>
  let h0 := pos h (eq6483 r) rfl
  let h1 := pos h (eq21 r) rfl
  let h2 := neg h (eq18 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22064 (r : Model) : Yes (asgn r) (seeds 22064) :=
  moveClause r 22064 (sparseMask 0x30533055) (by decide +kernel) fun h =>
  let h0 := neg h (eq6484 r) rfl
  let h1 := neg h (eq6483 r) rfl
  h0.1 h1

theorem seed22065 (r : Model) : Yes (asgn r) (seeds 22065) :=
  moveClause r 22065 (sparseMask 0x30523055) (by decide +kernel) fun h =>
  let h0 := neg h (eq6484 r) rfl
  let h1 := pos h (eq6482 r) rfl
  h1 h0.2

theorem seed22066 (r : Model) : Yes (asgn r) (seeds 22066) :=
  moveClause r 22066 (sparseMask 0x305130543056) (by decide +kernel) fun h =>
  let h0 := pos h (eq6484 r) rfl
  let h1 := pos h (eq6483 r) rfl
  let h2 := neg h (eq6482 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22068 (r : Model) : Yes (asgn r) (seeds 22068) :=
  moveClause r 22068 (sparseMask 0x853057) (by decide +kernel) fun h =>
  let h0 := neg h (eq6485 r) rfl
  let h1 := neg h (eq68 r) rfl
  h0.1 h1

theorem seed22069 (r : Model) : Yes (asgn r) (seeds 22069) :=
  moveClause r 22069 (sparseMask 0x823057) (by decide +kernel) fun h =>
  let h0 := neg h (eq6485 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2

theorem seed22070 (r : Model) : Yes (asgn r) (seeds 22070) :=
  moveClause r 22070 (sparseMask 0x8100863058) (by decide +kernel) fun h =>
  let h0 := pos h (eq6485 r) rfl
  let h1 := pos h (eq68 r) rfl
  let h2 := neg h (eq66 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22071 (r : Model) : Yes (asgn r) (seeds 22071) :=
  moveClause r 22071 (sparseMask 0x30573059) (by decide +kernel) fun h =>
  let h0 := neg h (eq6486 r) rfl
  let h1 := neg h (eq6485 r) rfl
  h0.1 h1

theorem seed22072 (r : Model) : Yes (asgn r) (seeds 22072) :=
  moveClause r 22072 (sparseMask 0x30563059) (by decide +kernel) fun h =>
  let h0 := neg h (eq6486 r) rfl
  let h1 := pos h (eq6484 r) rfl
  h1 h0.2

theorem seed22073 (r : Model) : Yes (asgn r) (seeds 22073) :=
  moveClause r 22073 (sparseMask 0x30553058305a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6486 r) rfl
  let h1 := pos h (eq6485 r) rfl
  let h2 := neg h (eq6484 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22075 (r : Model) : Yes (asgn r) (seeds 22075) :=
  moveClause r 22075 (sparseMask 0xbf305b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6487 r) rfl
  let h1 := neg h (eq97 r) rfl
  h0.1 h1

theorem seed22076 (r : Model) : Yes (asgn r) (seeds 22076) :=
  moveClause r 22076 (sparseMask 0xbc305b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6487 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2

theorem seed22077 (r : Model) : Yes (asgn r) (seeds 22077) :=
  moveClause r 22077 (sparseMask 0xbb00c0305c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6487 r) rfl
  let h1 := pos h (eq97 r) rfl
  let h2 := neg h (eq95 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22078 (r : Model) : Yes (asgn r) (seeds 22078) :=
  moveClause r 22078 (sparseMask 0x305b305d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6488 r) rfl
  let h1 := neg h (eq6487 r) rfl
  h0.1 h1

theorem seed22079 (r : Model) : Yes (asgn r) (seeds 22079) :=
  moveClause r 22079 (sparseMask 0x305a305d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6488 r) rfl
  let h1 := pos h (eq6486 r) rfl
  h1 h0.2

theorem seed22080 (r : Model) : Yes (asgn r) (seeds 22080) :=
  moveClause r 22080 (sparseMask 0x3059305c305e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6488 r) rfl
  let h1 := pos h (eq6487 r) rfl
  let h2 := neg h (eq6486 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22082 (r : Model) : Yes (asgn r) (seeds 22082) :=
  moveClause r 22082 (sparseMask 0xf9305f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6489 r) rfl
  let h1 := neg h (eq126 r) rfl
  h0.1 h1

theorem seed22083 (r : Model) : Yes (asgn r) (seeds 22083) :=
  moveClause r 22083 (sparseMask 0xf6305f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6489 r) rfl
  let h1 := pos h (eq124 r) rfl
  h1 h0.2

theorem seed22084 (r : Model) : Yes (asgn r) (seeds 22084) :=
  moveClause r 22084 (sparseMask 0xf500fa3060) (by decide +kernel) fun h =>
  let h0 := pos h (eq6489 r) rfl
  let h1 := pos h (eq126 r) rfl
  let h2 := neg h (eq124 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22085 (r : Model) : Yes (asgn r) (seeds 22085) :=
  moveClause r 22085 (sparseMask 0x305f3061) (by decide +kernel) fun h =>
  let h0 := neg h (eq6490 r) rfl
  let h1 := neg h (eq6489 r) rfl
  h0.1 h1

theorem seed22086 (r : Model) : Yes (asgn r) (seeds 22086) :=
  moveClause r 22086 (sparseMask 0x305e3061) (by decide +kernel) fun h =>
  let h0 := neg h (eq6490 r) rfl
  let h1 := pos h (eq6488 r) rfl
  h1 h0.2

theorem seed22087 (r : Model) : Yes (asgn r) (seeds 22087) :=
  moveClause r 22087 (sparseMask 0x305d30603062) (by decide +kernel) fun h =>
  let h0 := pos h (eq6490 r) rfl
  let h1 := pos h (eq6489 r) rfl
  let h2 := neg h (eq6488 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22089 (r : Model) : Yes (asgn r) (seeds 22089) :=
  moveClause r 22089 (sparseMask 0x12b3063) (by decide +kernel) fun h =>
  let h0 := neg h (eq6491 r) rfl
  let h1 := neg h (eq151 r) rfl
  h0.1 h1

theorem seed22090 (r : Model) : Yes (asgn r) (seeds 22090) :=
  moveClause r 22090 (sparseMask 0x1283063) (by decide +kernel) fun h =>
  let h0 := neg h (eq6491 r) rfl
  let h1 := pos h (eq149 r) rfl
  h1 h0.2

theorem seed22091 (r : Model) : Yes (asgn r) (seeds 22091) :=
  moveClause r 22091 (sparseMask 0x30623065) (by decide +kernel) fun h =>
  let h0 := neg h (eq6492 r) rfl
  let h1 := pos h (eq6490 r) rfl
  h1 h0.2

theorem seed22092 (r : Model) : Yes (asgn r) (seeds 22092) :=
  moveClause r 22092 (sparseMask 0x306130643066) (by decide +kernel) fun h =>
  let h0 := pos h (eq6492 r) rfl
  let h1 := pos h (eq6491 r) rfl
  let h2 := neg h (eq6490 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22094 (r : Model) : Yes (asgn r) (seeds 22094) :=
  moveClause r 22094 (sparseMask 0x1573067) (by decide +kernel) fun h =>
  let h0 := neg h (eq6493 r) rfl
  let h1 := neg h (eq173 r) rfl
  h0.1 h1

theorem seed22095 (r : Model) : Yes (asgn r) (seeds 22095) :=
  moveClause r 22095 (sparseMask 0x1543067) (by decide +kernel) fun h =>
  let h0 := neg h (eq6493 r) rfl
  let h1 := pos h (eq171 r) rfl
  h1 h0.2

theorem seed22096 (r : Model) : Yes (asgn r) (seeds 22096) :=
  moveClause r 22096 (sparseMask 0x30663069) (by decide +kernel) fun h =>
  let h0 := neg h (eq6494 r) rfl
  let h1 := pos h (eq6492 r) rfl
  h1 h0.2

theorem seed22097 (r : Model) : Yes (asgn r) (seeds 22097) :=
  moveClause r 22097 (sparseMask 0x30653068306a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6494 r) rfl
  let h1 := pos h (eq6493 r) rfl
  let h2 := neg h (eq6492 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22099 (r : Model) : Yes (asgn r) (seeds 22099) :=
  moveClause r 22099 (sparseMask 0x17d306b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6495 r) rfl
  let h1 := neg h (eq192 r) rfl
  h0.1 h1

theorem seed22100 (r : Model) : Yes (asgn r) (seeds 22100) :=
  moveClause r 22100 (sparseMask 0x17a306b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6495 r) rfl
  let h1 := pos h (eq190 r) rfl
  h1 h0.2

theorem seed22101 (r : Model) : Yes (asgn r) (seeds 22101) :=
  moveClause r 22101 (sparseMask 0x3069306c306e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6496 r) rfl
  let h1 := pos h (eq6495 r) rfl
  let h2 := neg h (eq6494 r) rfl
  h0 ⟨h1,h2⟩

theorem seed22103 (r : Model) : Yes (asgn r) (seeds 22103) :=
  moveClause r 22103 (sparseMask 0x1ff306f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6499 r) rfl
  let h1 := neg h (eq257 r) rfl
  h0.1 h1

theorem seed22104 (r : Model) : Yes (asgn r) (seeds 22104) :=
  moveClause r 22104 (sparseMask 0x1e801ee01f401fa02003070) (by decide +kernel) fun h =>
  let h0 := pos h (eq6499 r) rfl
  let h1 := pos h (eq257 r) rfl
  let h2 := pos h (eq254 r) rfl
  let h3 := pos h (eq251 r) rfl
  let h4 := pos h (eq248 r) rfl
  let h5 := pos h (eq245 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22105 (r : Model) : Yes (asgn r) (seeds 22105) :=
  moveClause r 22105 (sparseMask 0x3133071) (by decide +kernel) fun h =>
  let h0 := neg h (eq6500 r) rfl
  let h1 := neg h (eq395 r) rfl
  h0.1 h1

theorem seed22106 (r : Model) : Yes (asgn r) (seeds 22106) :=
  moveClause r 22106 (sparseMask 0x2fc03020308030e03143072) (by decide +kernel) fun h =>
  let h0 := pos h (eq6500 r) rfl
  let h1 := pos h (eq395 r) rfl
  let h2 := pos h (eq392 r) rfl
  let h3 := pos h (eq389 r) rfl
  let h4 := pos h (eq386 r) rfl
  let h5 := pos h (eq383 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22107 (r : Model) : Yes (asgn r) (seeds 22107) :=
  moveClause r 22107 (sparseMask 0x40a04100416041c04223074) (by decide +kernel) fun h =>
  let h0 := pos h (eq6501 r) rfl
  let h1 := pos h (eq530 r) rfl
  let h2 := pos h (eq527 r) rfl
  let h3 := pos h (eq524 r) rfl
  let h4 := pos h (eq521 r) rfl
  let h5 := pos h (eq518 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22108 (r : Model) : Yes (asgn r) (seeds 22108) :=
  moveClause r 22108 (sparseMask 0x5d3075) (by decide +kernel) fun h =>
  let h0 := neg h (eq6502 r) rfl
  let h1 := neg h (eq48 r) rfl
  h0.2.1 h1

theorem seed22109 (r : Model) : Yes (asgn r) (seeds 22109) :=
  moveClause r 22109 (sparseMask 0x533075) (by decide +kernel) fun h =>
  let h0 := neg h (eq6502 r) rfl
  let h1 := neg h (eq43 r) rfl
  h0.2.2.1 h1

theorem seed22110 (r : Model) : Yes (asgn r) (seeds 22110) :=
  moveClause r 22110 (sparseMask 0x40004a0054005e00683076) (by decide +kernel) fun h =>
  let h0 := pos h (eq6502 r) rfl
  let h1 := pos h (eq53 r) rfl
  let h2 := pos h (eq48 r) rfl
  let h3 := pos h (eq43 r) rfl
  let h4 := pos h (eq38 r) rfl
  let h5 := pos h (eq33 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22111 (r : Model) : Yes (asgn r) (seeds 22111) :=
  moveClause r 22111 (sparseMask 0xa13077) (by decide +kernel) fun h =>
  let h0 := neg h (eq6503 r) rfl
  let h1 := neg h (eq82 r) rfl
  h0.1 h1

theorem seed22112 (r : Model) : Yes (asgn r) (seeds 22112) :=
  moveClause r 22112 (sparseMask 0x993077) (by decide +kernel) fun h =>
  let h0 := neg h (eq6503 r) rfl
  let h1 := neg h (eq78 r) rfl
  h0.2.2.1 h1

theorem seed22113 (r : Model) : Yes (asgn r) (seeds 22113) :=
  moveClause r 22113 (sparseMask 0x920096009a009e00a23078) (by decide +kernel) fun h =>
  let h0 := pos h (eq6503 r) rfl
  let h1 := pos h (eq82 r) rfl
  let h2 := pos h (eq80 r) rfl
  let h3 := pos h (eq78 r) rfl
  let h4 := pos h (eq76 r) rfl
  let h5 := pos h (eq74 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22114 (r : Model) : Yes (asgn r) (seeds 22114) :=
  moveClause r 22114 (sparseMask 0xcc00d000d400d800dc307a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6504 r) rfl
  let h1 := pos h (eq111 r) rfl
  let h2 := pos h (eq109 r) rfl
  let h3 := pos h (eq107 r) rfl
  let h4 := pos h (eq105 r) rfl
  let h5 := pos h (eq103 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22115 (r : Model) : Yes (asgn r) (seeds 22115) :=
  moveClause r 22115 (sparseMask 0x1ff307b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6505 r) rfl
  let h1 := neg h (eq257 r) rfl
  h0.1 h1

theorem seed22116 (r : Model) : Yes (asgn r) (seeds 22116) :=
  moveClause r 22116 (sparseMask 0x1f9307b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6505 r) rfl
  let h1 := neg h (eq254 r) rfl
  h0.2.1 h1

theorem seed22117 (r : Model) : Yes (asgn r) (seeds 22117) :=
  moveClause r 22117 (sparseMask 0x1e201ee01f401fa0200307c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6505 r) rfl
  let h1 := pos h (eq257 r) rfl
  let h2 := pos h (eq254 r) rfl
  let h3 := pos h (eq251 r) rfl
  let h4 := pos h (eq248 r) rfl
  let h5 := pos h (eq242 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22118 (r : Model) : Yes (asgn r) (seeds 22118) :=
  moveClause r 22118 (sparseMask 0x2f603020308030e0314307e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6506 r) rfl
  let h1 := pos h (eq395 r) rfl
  let h2 := pos h (eq392 r) rfl
  let h3 := pos h (eq389 r) rfl
  let h4 := pos h (eq386 r) rfl
  let h5 := pos h (eq380 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22119 (r : Model) : Yes (asgn r) (seeds 22119) :=
  moveClause r 22119 (sparseMask 0x40404100416041c04223080) (by decide +kernel) fun h =>
  let h0 := pos h (eq6507 r) rfl
  let h1 := pos h (eq530 r) rfl
  let h2 := pos h (eq527 r) rfl
  let h3 := pos h (eq524 r) rfl
  let h4 := pos h (eq521 r) rfl
  let h5 := pos h (eq515 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22120 (r : Model) : Yes (asgn r) (seeds 22120) :=
  moveClause r 22120 (sparseMask 0x36004a0054005e00683082) (by decide +kernel) fun h =>
  let h0 := pos h (eq6508 r) rfl
  let h1 := pos h (eq53 r) rfl
  let h2 := pos h (eq48 r) rfl
  let h3 := pos h (eq43 r) rfl
  let h4 := pos h (eq38 r) rfl
  let h5 := pos h (eq28 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22121 (r : Model) : Yes (asgn r) (seeds 22121) :=
  moveClause r 22121 (sparseMask 0x8e0096009a009e00a23084) (by decide +kernel) fun h =>
  let h0 := pos h (eq6509 r) rfl
  let h1 := pos h (eq82 r) rfl
  let h2 := pos h (eq80 r) rfl
  let h3 := pos h (eq78 r) rfl
  let h4 := pos h (eq76 r) rfl
  let h5 := pos h (eq72 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22122 (r : Model) : Yes (asgn r) (seeds 22122) :=
  moveClause r 22122 (sparseMask 0xc800d000d400d800dc3086) (by decide +kernel) fun h =>
  let h0 := pos h (eq6510 r) rfl
  let h1 := pos h (eq111 r) rfl
  let h2 := pos h (eq109 r) rfl
  let h3 := pos h (eq107 r) rfl
  let h4 := pos h (eq105 r) rfl
  let h5 := pos h (eq101 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22123 (r : Model) : Yes (asgn r) (seeds 22123) :=
  moveClause r 22123 (sparseMask 0x1e201e801f401fa02003088) (by decide +kernel) fun h =>
  let h0 := pos h (eq6511 r) rfl
  let h1 := pos h (eq257 r) rfl
  let h2 := pos h (eq254 r) rfl
  let h3 := pos h (eq251 r) rfl
  let h4 := pos h (eq245 r) rfl
  let h5 := pos h (eq242 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22124 (r : Model) : Yes (asgn r) (seeds 22124) :=
  moveClause r 22124 (sparseMask 0x3133089) (by decide +kernel) fun h =>
  let h0 := neg h (eq6512 r) rfl
  let h1 := neg h (eq395 r) rfl
  h0.1 h1

theorem seed22125 (r : Model) : Yes (asgn r) (seeds 22125) :=
  moveClause r 22125 (sparseMask 0x30d3089) (by decide +kernel) fun h =>
  let h0 := neg h (eq6512 r) rfl
  let h1 := neg h (eq392 r) rfl
  h0.2.1 h1

theorem seed22126 (r : Model) : Yes (asgn r) (seeds 22126) :=
  moveClause r 22126 (sparseMask 0x2f602fc0308030e0314308a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6512 r) rfl
  let h1 := pos h (eq395 r) rfl
  let h2 := pos h (eq392 r) rfl
  let h3 := pos h (eq389 r) rfl
  let h4 := pos h (eq383 r) rfl
  let h5 := pos h (eq380 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22127 (r : Model) : Yes (asgn r) (seeds 22127) :=
  moveClause r 22127 (sparseMask 0x404040a0416041c0422308c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6513 r) rfl
  let h1 := pos h (eq530 r) rfl
  let h2 := pos h (eq527 r) rfl
  let h3 := pos h (eq524 r) rfl
  let h4 := pos h (eq518 r) rfl
  let h5 := pos h (eq515 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22128 (r : Model) : Yes (asgn r) (seeds 22128) :=
  moveClause r 22128 (sparseMask 0x3600400054005e0068308e) (by decide +kernel) fun h =>
  let h0 := pos h (eq6514 r) rfl
  let h1 := pos h (eq53 r) rfl
  let h2 := pos h (eq48 r) rfl
  let h3 := pos h (eq43 r) rfl
  let h4 := pos h (eq33 r) rfl
  let h5 := pos h (eq28 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22129 (r : Model) : Yes (asgn r) (seeds 22129) :=
  moveClause r 22129 (sparseMask 0xa1308f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6515 r) rfl
  let h1 := neg h (eq82 r) rfl
  h0.1 h1

theorem seed22130 (r : Model) : Yes (asgn r) (seeds 22130) :=
  moveClause r 22130 (sparseMask 0x9d308f) (by decide +kernel) fun h =>
  let h0 := neg h (eq6515 r) rfl
  let h1 := neg h (eq80 r) rfl
  h0.2.1 h1

theorem seed22131 (r : Model) : Yes (asgn r) (seeds 22131) :=
  moveClause r 22131 (sparseMask 0x8e0092009a009e00a23090) (by decide +kernel) fun h =>
  let h0 := pos h (eq6515 r) rfl
  let h1 := pos h (eq82 r) rfl
  let h2 := pos h (eq80 r) rfl
  let h3 := pos h (eq78 r) rfl
  let h4 := pos h (eq74 r) rfl
  let h5 := pos h (eq72 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22132 (r : Model) : Yes (asgn r) (seeds 22132) :=
  moveClause r 22132 (sparseMask 0xc800cc00d400d800dc3092) (by decide +kernel) fun h =>
  let h0 := pos h (eq6516 r) rfl
  let h1 := pos h (eq111 r) rfl
  let h2 := pos h (eq109 r) rfl
  let h3 := pos h (eq107 r) rfl
  let h4 := pos h (eq103 r) rfl
  let h5 := pos h (eq101 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22133 (r : Model) : Yes (asgn r) (seeds 22133) :=
  moveClause r 22133 (sparseMask 0x1e201e801ee01fa02003094) (by decide +kernel) fun h =>
  let h0 := pos h (eq6517 r) rfl
  let h1 := pos h (eq257 r) rfl
  let h2 := pos h (eq254 r) rfl
  let h3 := pos h (eq248 r) rfl
  let h4 := pos h (eq245 r) rfl
  let h5 := pos h (eq242 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22134 (r : Model) : Yes (asgn r) (seeds 22134) :=
  moveClause r 22134 (sparseMask 0x2f602fc0302030e03143096) (by decide +kernel) fun h =>
  let h0 := pos h (eq6518 r) rfl
  let h1 := pos h (eq395 r) rfl
  let h2 := pos h (eq392 r) rfl
  let h3 := pos h (eq386 r) rfl
  let h4 := pos h (eq383 r) rfl
  let h5 := pos h (eq380 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22135 (r : Model) : Yes (asgn r) (seeds 22135) :=
  moveClause r 22135 (sparseMask 0x404040a0410041c04223098) (by decide +kernel) fun h =>
  let h0 := pos h (eq6519 r) rfl
  let h1 := pos h (eq530 r) rfl
  let h2 := pos h (eq527 r) rfl
  let h3 := pos h (eq521 r) rfl
  let h4 := pos h (eq518 r) rfl
  let h5 := pos h (eq515 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22136 (r : Model) : Yes (asgn r) (seeds 22136) :=
  moveClause r 22136 (sparseMask 0x360040004a005e0068309a) (by decide +kernel) fun h =>
  let h0 := pos h (eq6520 r) rfl
  let h1 := pos h (eq53 r) rfl
  let h2 := pos h (eq48 r) rfl
  let h3 := pos h (eq38 r) rfl
  let h4 := pos h (eq33 r) rfl
  let h5 := pos h (eq28 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22137 (r : Model) : Yes (asgn r) (seeds 22137) :=
  moveClause r 22137 (sparseMask 0xa1309b) (by decide +kernel) fun h =>
  let h0 := neg h (eq6521 r) rfl
  let h1 := neg h (eq82 r) rfl
  h0.1 h1

theorem seed22138 (r : Model) : Yes (asgn r) (seeds 22138) :=
  moveClause r 22138 (sparseMask 0x8e00920096009e00a2309c) (by decide +kernel) fun h =>
  let h0 := pos h (eq6521 r) rfl
  let h1 := pos h (eq82 r) rfl
  let h2 := pos h (eq80 r) rfl
  let h3 := pos h (eq76 r) rfl
  let h4 := pos h (eq74 r) rfl
  let h5 := pos h (eq72 r) rfl
  h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed22139 (r : Model) : Yes (asgn r) (seeds 22139) :=
  moveClause r 22139 (sparseMask 0xcb309d) (by decide +kernel) fun h =>
  let h0 := neg h (eq6522 r) rfl
  let h1 := neg h (eq103 r) rfl
  h0.2.2.2.1 h1

end ElevenFiveSAT
