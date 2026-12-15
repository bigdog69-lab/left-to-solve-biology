import SparseMask
import ElevenFiveTable
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed0 (r : Model) : Yes (asgn r) (seeds 0) :=
  moveClause r 0 0x9 (by decide +kernel) fun h =>
  let h0 := neg h (eq2 r) rfl
  let h1 := pos h (eq3 r) rfl
  h1 ((r.q.sub 0 1 h0))

theorem seed1 (r : Model) : Yes (asgn r) (seeds 1) :=
  moveClause r 1 0x11 (by decide +kernel) fun h =>
  let h0 := neg h (eq2 r) rfl
  let h1 := neg h (eq4 r) rfl
  r.q.asymm 0 1 h0 h1

theorem seed2 (r : Model) : Yes (asgn r) (seeds 2) :=
  moveClause r 2 0x480 (by decide +kernel) fun h =>
  let h0 := neg h (eq7 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.1

theorem seed3 (r : Model) : Yes (asgn r) (seeds 3) :=
  moveClause r 3 0x600 (by decide +kernel) fun h =>
  let h0 := neg h (eq7 r) rfl
  let h1 := pos h (eq6 r) rfl
  h1 h0.2

theorem seed4 (r : Model) : Yes (asgn r) (seeds 4) :=
  moveClause r 4 0x940 (by decide +kernel) fun h =>
  let h0 := pos h (eq7 r) rfl
  let h1 := neg h (eq5 r) rfl
  let h2 := neg h (eq6 r) rfl
  h0 ⟨h1,h2⟩

theorem seed5 (r : Model) : Yes (asgn r) (seeds 5) :=
  moveClause r 5 0x12000 (by decide +kernel) fun h =>
  let h0 := neg h (eq10 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.1

theorem seed6 (r : Model) : Yes (asgn r) (seeds 6) :=
  moveClause r 6 0x18000 (by decide +kernel) fun h =>
  let h0 := neg h (eq10 r) rfl
  let h1 := pos h (eq9 r) rfl
  h1 h0.2

theorem seed7 (r : Model) : Yes (asgn r) (seeds 7) :=
  moveClause r 7 0x25000 (by decide +kernel) fun h =>
  let h0 := pos h (eq10 r) rfl
  let h1 := neg h (eq8 r) rfl
  let h2 := neg h (eq9 r) rfl
  h0 ⟨h1,h2⟩

theorem seed8 (r : Model) : Yes (asgn r) (seeds 8) :=
  moveClause r 8 0x480000 (by decide +kernel) fun h =>
  let h0 := neg h (eq13 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.1

theorem seed9 (r : Model) : Yes (asgn r) (seeds 9) :=
  moveClause r 9 0x600000 (by decide +kernel) fun h =>
  let h0 := neg h (eq13 r) rfl
  let h1 := pos h (eq12 r) rfl
  h1 h0.2

theorem seed10 (r : Model) : Yes (asgn r) (seeds 10) :=
  moveClause r 10 0x940000 (by decide +kernel) fun h =>
  let h0 := pos h (eq13 r) rfl
  let h1 := neg h (eq11 r) rfl
  let h2 := neg h (eq12 r) rfl
  h0 ⟨h1,h2⟩

theorem seed11 (r : Model) : Yes (asgn r) (seeds 11) :=
  moveClause r 11 0x12000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq16 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.1

theorem seed12 (r : Model) : Yes (asgn r) (seeds 12) :=
  moveClause r 12 0x18000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq16 r) rfl
  let h1 := pos h (eq15 r) rfl
  h1 h0.2

theorem seed13 (r : Model) : Yes (asgn r) (seeds 13) :=
  moveClause r 13 0x25000000 (by decide +kernel) fun h =>
  let h0 := pos h (eq16 r) rfl
  let h1 := neg h (eq14 r) rfl
  let h2 := neg h (eq15 r) rfl
  h0 ⟨h1,h2⟩

theorem seed14 (r : Model) : Yes (asgn r) (seeds 14) :=
  moveClause r 14 0x480000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq19 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.1

theorem seed15 (r : Model) : Yes (asgn r) (seeds 15) :=
  moveClause r 15 0x600000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq19 r) rfl
  let h1 := pos h (eq18 r) rfl
  h1 h0.2

theorem seed16 (r : Model) : Yes (asgn r) (seeds 16) :=
  moveClause r 16 0x940000000 (by decide +kernel) fun h =>
  let h0 := pos h (eq19 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq18 r) rfl
  h0 ⟨h1,h2⟩

theorem seed17 (r : Model) : Yes (asgn r) (seeds 17) :=
  moveClause r 17 0x12000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq22 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.1

theorem seed18 (r : Model) : Yes (asgn r) (seeds 18) :=
  moveClause r 18 0x18000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq22 r) rfl
  let h1 := pos h (eq21 r) rfl
  h1 h0.2

theorem seed19 (r : Model) : Yes (asgn r) (seeds 19) :=
  moveClause r 19 0x25000000000 (by decide +kernel) fun h =>
  let h0 := pos h (eq22 r) rfl
  let h1 := neg h (eq20 r) rfl
  let h2 := neg h (eq21 r) rfl
  h0 ⟨h1,h2⟩

theorem seed20 (r : Model) : Yes (asgn r) (seeds 20) :=
  moveClause r 20 0x50000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq23 r) rfl
  let h1 := neg h (eq22 r) rfl
  h0.1 h1

theorem seed21 (r : Model) : Yes (asgn r) (seeds 21) :=
  moveClause r 21 0x40400000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq23 r) rfl
  let h1 := neg h (eq19 r) rfl
  h0.2.1 h1

theorem seed22 (r : Model) : Yes (asgn r) (seeds 22) :=
  moveClause r 22 0x40010000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq23 r) rfl
  let h1 := neg h (eq16 r) rfl
  h0.2.2.1 h1

theorem seed23 (r : Model) : Yes (asgn r) (seeds 23) :=
  moveClause r 23 0x40000400000 (by decide +kernel) fun h =>
  let h0 := neg h (eq23 r) rfl
  let h1 := neg h (eq13 r) rfl
  h0.2.2.2.1 h1

theorem seed24 (r : Model) : Yes (asgn r) (seeds 24) :=
  moveClause r 24 0x40000010000 (by decide +kernel) fun h =>
  let h0 := neg h (eq23 r) rfl
  let h1 := neg h (eq10 r) rfl
  h0.2.2.2.2.1 h1

theorem seed25 (r : Model) : Yes (asgn r) (seeds 25) :=
  moveClause r 25 0x40000000400 (by decide +kernel) fun h =>
  let h0 := neg h (eq23 r) rfl
  let h1 := neg h (eq7 r) rfl
  h0.2.2.2.2.2 h1

theorem seed26 (r : Model) : Yes (asgn r) (seeds 26) :=
  moveClause r 26 0xa0820820800 (by decide +kernel) fun h =>
  let h0 := pos h (eq23 r) rfl
  let h1 := pos h (eq22 r) rfl
  let h2 := pos h (eq19 r) rfl
  let h3 := pos h (eq16 r) rfl
  let h4 := pos h (eq13 r) rfl
  let h5 := pos h (eq10 r) rfl
  let h6 := pos h (eq7 r) rfl
  h0 ⟨h1,h2,h3,h4,h5,h6⟩

theorem seed27 (r : Model) : Yes (asgn r) (seeds 27) :=
  moveClause r 27 0x80000000001 (by decide +kernel) fun h =>
  let h0 := neg h (eq2 r) rfl
  let h1 := pos h (eq23 r) rfl
  h1 ⟨(fun x : q22 r => r.q.forward 0 1 10 h0 x.1 (swap r 1 10 x.2)),(fun x : q19 r => r.q.forward 0 1 9 h0 x.1 (swap r 1 9 x.2)),(fun x : q16 r => r.q.forward 0 1 8 h0 x.1 (swap r 1 8 x.2)),(fun x : q13 r => r.q.forward 0 1 7 h0 x.1 (swap r 1 7 x.2)),(fun x : q10 r => r.q.forward 0 1 6 h0 x.1 (swap r 1 6 x.2)),(fun x : q7 r => r.q.forward 0 1 5 h0 x.1 (swap r 1 5 x.2))⟩

theorem seed28 (r : Model) : Yes (asgn r) (seeds 28) :=
  moveClause r 28 0x5000000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq26 r) rfl
  h0.1 h1

theorem seed29 (r : Model) : Yes (asgn r) (seeds 29) :=
  moveClause r 29 0x4800000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := pos h (eq25 r) rfl
  h1 h0.2

theorem seed30 (r : Model) : Yes (asgn r) (seeds 30) :=
  moveClause r 30 0xa400000000000 (by decide +kernel) fun h =>
  let h0 := pos h (eq27 r) rfl
  let h1 := pos h (eq26 r) rfl
  let h2 := neg h (eq25 r) rfl
  h0 ⟨h1,h2⟩

theorem seed31 (r : Model) : Yes (asgn r) (seeds 31) :=
  moveClause r 31 0x10200000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq28 r) rfl
  let h1 := pos h (eq24 r) rfl
  h1 h0.1

theorem seed32 (r : Model) : Yes (asgn r) (seeds 32) :=
  moveClause r 32 0x18000000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq28 r) rfl
  let h1 := pos h (eq27 r) rfl
  h1 h0.2

theorem seed33 (r : Model) : Yes (asgn r) (seeds 33) :=
  moveClause r 33 0x24100000000000 (by decide +kernel) fun h =>
  let h0 := pos h (eq28 r) rfl
  let h1 := neg h (eq24 r) rfl
  let h2 := neg h (eq27 r) rfl
  h0 ⟨h1,h2⟩

theorem seed34 (r : Model) : Yes (asgn r) (seeds 34) :=
  moveClause r 34 0x1400000000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq31 r) rfl
  h0.1 h1

theorem seed35 (r : Model) : Yes (asgn r) (seeds 35) :=
  moveClause r 35 0x1200000000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := pos h (eq30 r) rfl
  h1 h0.2

theorem seed36 (r : Model) : Yes (asgn r) (seeds 36) :=
  moveClause r 36 0x2900000000000000 (by decide +kernel) fun h =>
  let h0 := pos h (eq32 r) rfl
  let h1 := pos h (eq31 r) rfl
  let h2 := neg h (eq30 r) rfl
  h0 ⟨h1,h2⟩

theorem seed37 (r : Model) : Yes (asgn r) (seeds 37) :=
  moveClause r 37 0x4080000000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq33 r) rfl
  let h1 := pos h (eq29 r) rfl
  h1 h0.1

theorem seed38 (r : Model) : Yes (asgn r) (seeds 38) :=
  moveClause r 38 0x6000000000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq33 r) rfl
  let h1 := pos h (eq32 r) rfl
  h1 h0.2

theorem seed39 (r : Model) : Yes (asgn r) (seeds 39) :=
  moveClause r 39 0x9040000000000000 (by decide +kernel) fun h =>
  let h0 := pos h (eq33 r) rfl
  let h1 := neg h (eq29 r) rfl
  let h2 := neg h (eq32 r) rfl
  h0 ⟨h1,h2⟩

theorem seed40 (r : Model) : Yes (asgn r) (seeds 40) :=
  moveClause r 40 0x500000000000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq36 r) rfl
  h0.1 h1

theorem seed41 (r : Model) : Yes (asgn r) (seeds 41) :=
  moveClause r 41 0x480000000000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := pos h (eq35 r) rfl
  h1 h0.2

theorem seed42 (r : Model) : Yes (asgn r) (seeds 42) :=
  moveClause r 42 0xa40000000000000000 (by decide +kernel) fun h =>
  let h0 := pos h (eq37 r) rfl
  let h1 := pos h (eq36 r) rfl
  let h2 := neg h (eq35 r) rfl
  h0 ⟨h1,h2⟩

theorem seed43 (r : Model) : Yes (asgn r) (seeds 43) :=
  moveClause r 43 0x1020000000000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq38 r) rfl
  let h1 := pos h (eq34 r) rfl
  h1 h0.1

theorem seed44 (r : Model) : Yes (asgn r) (seeds 44) :=
  moveClause r 44 0x1800000000000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq38 r) rfl
  let h1 := pos h (eq37 r) rfl
  h1 h0.2

theorem seed45 (r : Model) : Yes (asgn r) (seeds 45) :=
  moveClause r 45 0x2410000000000000000 (by decide +kernel) fun h =>
  let h0 := pos h (eq38 r) rfl
  let h1 := neg h (eq34 r) rfl
  let h2 := neg h (eq37 r) rfl
  h0 ⟨h1,h2⟩

theorem seed46 (r : Model) : Yes (asgn r) (seeds 46) :=
  moveClause r 46 0x140000000000000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq41 r) rfl
  h0.1 h1

theorem seed47 (r : Model) : Yes (asgn r) (seeds 47) :=
  moveClause r 47 0x120000000000000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := pos h (eq40 r) rfl
  h1 h0.2

theorem seed48 (r : Model) : Yes (asgn r) (seeds 48) :=
  moveClause r 48 0x290000000000000000000 (by decide +kernel) fun h =>
  let h0 := pos h (eq42 r) rfl
  let h1 := pos h (eq41 r) rfl
  let h2 := neg h (eq40 r) rfl
  h0 ⟨h1,h2⟩

theorem seed49 (r : Model) : Yes (asgn r) (seeds 49) :=
  moveClause r 49 0x408000000000000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq43 r) rfl
  let h1 := pos h (eq39 r) rfl
  h1 h0.1

theorem seed50 (r : Model) : Yes (asgn r) (seeds 50) :=
  moveClause r 50 0x600000000000000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq43 r) rfl
  let h1 := pos h (eq42 r) rfl
  h1 h0.2

theorem seed51 (r : Model) : Yes (asgn r) (seeds 51) :=
  moveClause r 51 0x904000000000000000000 (by decide +kernel) fun h =>
  let h0 := pos h (eq43 r) rfl
  let h1 := neg h (eq39 r) rfl
  let h2 := neg h (eq42 r) rfl
  h0 ⟨h1,h2⟩

theorem seed52 (r : Model) : Yes (asgn r) (seeds 52) :=
  moveClause r 52 0x50000000000000000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq46 r) rfl
  h0.1 h1

theorem seed53 (r : Model) : Yes (asgn r) (seeds 53) :=
  moveClause r 53 0x48000000000000000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := pos h (eq45 r) rfl
  h1 h0.2

theorem seed54 (r : Model) : Yes (asgn r) (seeds 54) :=
  moveClause r 54 0xa4000000000000000000000 (by decide +kernel) fun h =>
  let h0 := pos h (eq47 r) rfl
  let h1 := pos h (eq46 r) rfl
  let h2 := neg h (eq45 r) rfl
  h0 ⟨h1,h2⟩

theorem seed55 (r : Model) : Yes (asgn r) (seeds 55) :=
  moveClause r 55 0x102000000000000000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq48 r) rfl
  let h1 := pos h (eq44 r) rfl
  h1 h0.1

theorem seed56 (r : Model) : Yes (asgn r) (seeds 56) :=
  moveClause r 56 0x180000000000000000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq48 r) rfl
  let h1 := pos h (eq47 r) rfl
  h1 h0.2

theorem seed57 (r : Model) : Yes (asgn r) (seeds 57) :=
  moveClause r 57 0x241000000000000000000000 (by decide +kernel) fun h =>
  let h0 := pos h (eq48 r) rfl
  let h1 := neg h (eq44 r) rfl
  let h2 := neg h (eq47 r) rfl
  h0 ⟨h1,h2⟩

theorem seed58 (r : Model) : Yes (asgn r) (seeds 58) :=
  moveClause r 58 0x14000000000000000000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq51 r) rfl
  h0.1 h1

theorem seed59 (r : Model) : Yes (asgn r) (seeds 59) :=
  moveClause r 59 0x12000000000000000000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := pos h (eq50 r) rfl
  h1 h0.2

theorem seed60 (r : Model) : Yes (asgn r) (seeds 60) :=
  moveClause r 60 0x29000000000000000000000000 (by decide +kernel) fun h =>
  let h0 := pos h (eq52 r) rfl
  let h1 := pos h (eq51 r) rfl
  let h2 := neg h (eq50 r) rfl
  h0 ⟨h1,h2⟩

theorem seed61 (r : Model) : Yes (asgn r) (seeds 61) :=
  moveClause r 61 0x40800000000000000000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq53 r) rfl
  let h1 := pos h (eq49 r) rfl
  h1 h0.1

theorem seed62 (r : Model) : Yes (asgn r) (seeds 62) :=
  moveClause r 62 0x60000000000000000000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq53 r) rfl
  let h1 := pos h (eq52 r) rfl
  h1 h0.2

theorem seed63 (r : Model) : Yes (asgn r) (seeds 63) :=
  moveClause r 63 0x90400000000000000000000000 (by decide +kernel) fun h =>
  let h0 := pos h (eq53 r) rfl
  let h1 := neg h (eq49 r) rfl
  let h2 := neg h (eq52 r) rfl
  h0 ⟨h1,h2⟩

theorem seed64 (r : Model) : Yes (asgn r) (seeds 64) :=
  moveClause r 64 0x140000000000000000000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq54 r) rfl
  let h1 := neg h (eq53 r) rfl
  h0.1 h1

theorem seed65 (r : Model) : Yes (asgn r) (seeds 65) :=
  moveClause r 65 0x100100000000000000000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq54 r) rfl
  let h1 := neg h (eq48 r) rfl
  h0.2.1 h1

theorem seed66 (r : Model) : Yes (asgn r) (seeds 66) :=
  moveClause r 66 0x100000400000000000000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq54 r) rfl
  let h1 := neg h (eq43 r) rfl
  h0.2.2.1 h1

theorem seed67 (r : Model) : Yes (asgn r) (seeds 67) :=
  moveClause r 67 0x100000001000000000000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq54 r) rfl
  let h1 := neg h (eq38 r) rfl
  h0.2.2.2.1 h1

theorem seed68 (r : Model) : Yes (asgn r) (seeds 68) :=
  moveClause r 68 0x100000000004000000000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq54 r) rfl
  let h1 := neg h (eq33 r) rfl
  h0.2.2.2.2.1 h1

theorem seed69 (r : Model) : Yes (asgn r) (seeds 69) :=
  moveClause r 69 0x100000000000010000000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq54 r) rfl
  let h1 := neg h (eq28 r) rfl
  h0.2.2.2.2.2 h1

theorem seed70 (r : Model) : Yes (asgn r) (seeds 70) :=
  moveClause r 70 0x280200802008020000000000000 (by decide +kernel) fun h =>
  let h0 := pos h (eq54 r) rfl
  let h1 := pos h (eq53 r) rfl
  let h2 := pos h (eq48 r) rfl
  let h3 := pos h (eq43 r) rfl
  let h4 := pos h (eq38 r) rfl
  let h5 := pos h (eq33 r) rfl
  let h6 := pos h (eq28 r) rfl
  h0 ⟨h1,h2,h3,h4,h5,h6⟩

theorem seed71 (r : Model) : Yes (asgn r) (seeds 71) :=
  moveClause r 71 0x200000000000000000000000001 (by decide +kernel) fun h =>
  let h0 := neg h (eq2 r) rfl
  let h1 := pos h (eq54 r) rfl
  h1 ⟨(fun x : q53 r => r.q.back 0 1 10 h0 x.1 ⟨(swap r 0 10 x.2.2),x.2.1⟩),(fun x : q48 r => r.q.back 0 1 9 h0 x.1 ⟨(swap r 0 9 x.2.2),x.2.1⟩),(fun x : q43 r => r.q.back 0 1 8 h0 x.1 ⟨(swap r 0 8 x.2.2),x.2.1⟩),(fun x : q38 r => r.q.back 0 1 7 h0 x.1 ⟨(swap r 0 7 x.2.2),x.2.1⟩),(fun x : q33 r => r.q.back 0 1 6 h0 x.1 ⟨(swap r 0 6 x.2.2),x.2.1⟩),(fun x : q28 r => r.q.back 0 1 5 h0 x.1 ⟨(swap r 0 5 x.2.2),x.2.1⟩)⟩

theorem seed72 (r : Model) : Yes (asgn r) (seeds 72) :=
  moveClause r 72 0x2400000000000000000000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq55 r) rfl
  let h1 := pos h (eq56 r) rfl
  h1 ((r.q.sub 0 2 h0))

theorem seed73 (r : Model) : Yes (asgn r) (seeds 73) :=
  moveClause r 73 0x4400000000000000000000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq55 r) rfl
  let h1 := neg h (eq57 r) rfl
  r.q.asymm 0 2 h0 h1

theorem seed74 (r : Model) : Yes (asgn r) (seeds 74) :=
  moveClause r 74 0x40000000000000000000000000080 (by decide +kernel) fun h =>
  let h0 := neg h (eq59 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.1

theorem seed75 (r : Model) : Yes (asgn r) (seeds 75) :=
  moveClause r 75 0x90000000000000000000000000040 (by decide +kernel) fun h =>
  let h0 := pos h (eq59 r) rfl
  let h1 := neg h (eq5 r) rfl
  let h2 := neg h (eq58 r) rfl
  h0 ⟨h1,h2⟩

theorem seed76 (r : Model) : Yes (asgn r) (seeds 76) :=
  moveClause r 76 0x400000000000000000000000002000 (by decide +kernel) fun h =>
  let h0 := neg h (eq61 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.1

theorem seed77 (r : Model) : Yes (asgn r) (seeds 77) :=
  moveClause r 77 0x600000000000000000000000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq61 r) rfl
  let h1 := pos h (eq60 r) rfl
  h1 h0.2

theorem seed78 (r : Model) : Yes (asgn r) (seeds 78) :=
  moveClause r 78 0x900000000000000000000000001000 (by decide +kernel) fun h =>
  let h0 := pos h (eq61 r) rfl
  let h1 := neg h (eq8 r) rfl
  let h2 := neg h (eq60 r) rfl
  h0 ⟨h1,h2⟩

theorem seed79 (r : Model) : Yes (asgn r) (seeds 79) :=
  moveClause r 79 0x4000000000000000000000000080000 (by decide +kernel) fun h =>
  let h0 := neg h (eq63 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.1

theorem seed80 (r : Model) : Yes (asgn r) (seeds 80) :=
  moveClause r 80 0x6000000000000000000000000000000 (by decide +kernel) fun h =>
  let h0 := neg h (eq63 r) rfl
  let h1 := pos h (eq62 r) rfl
  h1 h0.2

theorem seed81 (r : Model) : Yes (asgn r) (seeds 81) :=
  moveClause r 81 0x9000000000000000000000000040000 (by decide +kernel) fun h =>
  let h0 := pos h (eq63 r) rfl
  let h1 := neg h (eq11 r) rfl
  let h2 := neg h (eq62 r) rfl
  h0 ⟨h1,h2⟩

theorem seed82 (r : Model) : Yes (asgn r) (seeds 82) :=
  moveClause r 82 (sparseMask 0x1a007f) (by decide +kernel) fun h =>
  let h0 := neg h (eq65 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.1

theorem seed83 (r : Model) : Yes (asgn r) (seeds 83) :=
  moveClause r 83 (sparseMask 0x7e007f) (by decide +kernel) fun h =>
  let h0 := neg h (eq65 r) rfl
  let h1 := pos h (eq64 r) rfl
  h1 h0.2

theorem seed84 (r : Model) : Yes (asgn r) (seeds 84) :=
  moveClause r 84 (sparseMask 0x19007d0080) (by decide +kernel) fun h =>
  let h0 := pos h (eq65 r) rfl
  let h1 := neg h (eq14 r) rfl
  let h2 := neg h (eq64 r) rfl
  h0 ⟨h1,h2⟩

theorem seed85 (r : Model) : Yes (asgn r) (seeds 85) :=
  moveClause r 85 (sparseMask 0x200083) (by decide +kernel) fun h =>
  let h0 := neg h (eq67 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.1

theorem seed86 (r : Model) : Yes (asgn r) (seeds 86) :=
  moveClause r 86 (sparseMask 0x820083) (by decide +kernel) fun h =>
  let h0 := neg h (eq67 r) rfl
  let h1 := pos h (eq66 r) rfl
  h1 h0.2

theorem seed87 (r : Model) : Yes (asgn r) (seeds 87) :=
  moveClause r 87 (sparseMask 0x1f00810084) (by decide +kernel) fun h =>
  let h0 := pos h (eq67 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq66 r) rfl
  h0 ⟨h1,h2⟩

theorem seed88 (r : Model) : Yes (asgn r) (seeds 88) :=
  moveClause r 88 (sparseMask 0x260087) (by decide +kernel) fun h =>
  let h0 := neg h (eq69 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.1

theorem seed89 (r : Model) : Yes (asgn r) (seeds 89) :=
  moveClause r 89 (sparseMask 0x860087) (by decide +kernel) fun h =>
  let h0 := neg h (eq69 r) rfl
  let h1 := pos h (eq68 r) rfl
  h1 h0.2

theorem seed90 (r : Model) : Yes (asgn r) (seeds 90) :=
  moveClause r 90 (sparseMask 0x2500850088) (by decide +kernel) fun h =>
  let h0 := pos h (eq69 r) rfl
  let h1 := neg h (eq20 r) rfl
  let h2 := neg h (eq68 r) rfl
  h0 ⟨h1,h2⟩

theorem seed91 (r : Model) : Yes (asgn r) (seeds 91) :=
  moveClause r 91 (sparseMask 0x870089) (by decide +kernel) fun h =>
  let h0 := neg h (eq70 r) rfl
  let h1 := neg h (eq69 r) rfl
  h0.1 h1

theorem seed92 (r : Model) : Yes (asgn r) (seeds 92) :=
  moveClause r 92 (sparseMask 0x830089) (by decide +kernel) fun h =>
  let h0 := neg h (eq70 r) rfl
  let h1 := neg h (eq67 r) rfl
  h0.2.1 h1

theorem seed93 (r : Model) : Yes (asgn r) (seeds 93) :=
  moveClause r 93 (sparseMask 0x7f0089) (by decide +kernel) fun h =>
  let h0 := neg h (eq70 r) rfl
  let h1 := neg h (eq65 r) rfl
  h0.2.2.1 h1

theorem seed94 (r : Model) : Yes (asgn r) (seeds 94) :=
  moveClause r 94 (sparseMask 0x7b0089) (by decide +kernel) fun h =>
  let h0 := neg h (eq70 r) rfl
  let h1 := neg h (eq63 r) rfl
  h0.2.2.2.1 h1

theorem seed95 (r : Model) : Yes (asgn r) (seeds 95) :=
  moveClause r 95 (sparseMask 0x770089) (by decide +kernel) fun h =>
  let h0 := neg h (eq70 r) rfl
  let h1 := neg h (eq61 r) rfl
  h0.2.2.2.2.1 h1

theorem seed96 (r : Model) : Yes (asgn r) (seeds 96) :=
  moveClause r 96 (sparseMask 0x730089) (by decide +kernel) fun h =>
  let h0 := neg h (eq70 r) rfl
  let h1 := neg h (eq59 r) rfl
  h0.2.2.2.2.2 h1

theorem seed97 (r : Model) : Yes (asgn r) (seeds 97) :=
  moveClause r 97 (sparseMask 0x740078007c008000840088008a) (by decide +kernel) fun h =>
  let h0 := pos h (eq70 r) rfl
  let h1 := pos h (eq69 r) rfl
  let h2 := pos h (eq67 r) rfl
  let h3 := pos h (eq65 r) rfl
  let h4 := pos h (eq63 r) rfl
  let h5 := pos h (eq61 r) rfl
  let h6 := pos h (eq59 r) rfl
  h0 ⟨h1,h2,h3,h4,h5,h6⟩

theorem seed98 (r : Model) : Yes (asgn r) (seeds 98) :=
  moveClause r 98 (sparseMask 0x6b008a) (by decide +kernel) fun h =>
  let h0 := neg h (eq55 r) rfl
  let h1 := pos h (eq70 r) rfl
  h1 ⟨(fun x : q69 r => r.q.forward 0 2 10 h0 x.1 (swap r 2 10 x.2)),(fun x : q67 r => r.q.forward 0 2 9 h0 x.1 (swap r 2 9 x.2)),(fun x : q65 r => r.q.forward 0 2 8 h0 x.1 (swap r 2 8 x.2)),(fun x : q63 r => r.q.forward 0 2 7 h0 x.1 (swap r 2 7 x.2)),(fun x : q61 r => r.q.forward 0 2 6 h0 x.1 (swap r 2 6 x.2)),(fun x : q59 r => r.q.forward 0 2 5 h0 x.1 (swap r 2 5 x.2))⟩

theorem seed99 (r : Model) : Yes (asgn r) (seeds 99) :=
  moveClause r 99 (sparseMask 0x34008d) (by decide +kernel) fun h =>
  let h0 := neg h (eq72 r) rfl
  let h1 := pos h (eq27 r) rfl
  h1 h0.1

theorem seed100 (r : Model) : Yes (asgn r) (seeds 100) :=
  moveClause r 100 (sparseMask 0x8c008d) (by decide +kernel) fun h =>
  let h0 := neg h (eq72 r) rfl
  let h1 := pos h (eq71 r) rfl
  h1 h0.2

theorem seed101 (r : Model) : Yes (asgn r) (seeds 101) :=
  moveClause r 101 (sparseMask 0x33008b008e) (by decide +kernel) fun h =>
  let h0 := pos h (eq72 r) rfl
  let h1 := neg h (eq27 r) rfl
  let h2 := neg h (eq71 r) rfl
  h0 ⟨h1,h2⟩

theorem seed102 (r : Model) : Yes (asgn r) (seeds 102) :=
  moveClause r 102 (sparseMask 0x3e0091) (by decide +kernel) fun h =>
  let h0 := neg h (eq74 r) rfl
  let h1 := pos h (eq32 r) rfl
  h1 h0.1

theorem seed103 (r : Model) : Yes (asgn r) (seeds 103) :=
  moveClause r 103 (sparseMask 0x900091) (by decide +kernel) fun h =>
  let h0 := neg h (eq74 r) rfl
  let h1 := pos h (eq73 r) rfl
  h1 h0.2

theorem seed104 (r : Model) : Yes (asgn r) (seeds 104) :=
  moveClause r 104 (sparseMask 0x3d008f0092) (by decide +kernel) fun h =>
  let h0 := pos h (eq74 r) rfl
  let h1 := neg h (eq32 r) rfl
  let h2 := neg h (eq73 r) rfl
  h0 ⟨h1,h2⟩

theorem seed105 (r : Model) : Yes (asgn r) (seeds 105) :=
  moveClause r 105 (sparseMask 0x480095) (by decide +kernel) fun h =>
  let h0 := neg h (eq76 r) rfl
  let h1 := pos h (eq37 r) rfl
  h1 h0.1

theorem seed106 (r : Model) : Yes (asgn r) (seeds 106) :=
  moveClause r 106 (sparseMask 0x940095) (by decide +kernel) fun h =>
  let h0 := neg h (eq76 r) rfl
  let h1 := pos h (eq75 r) rfl
  h1 h0.2

theorem seed107 (r : Model) : Yes (asgn r) (seeds 107) :=
  moveClause r 107 (sparseMask 0x4700930096) (by decide +kernel) fun h =>
  let h0 := pos h (eq76 r) rfl
  let h1 := neg h (eq37 r) rfl
  let h2 := neg h (eq75 r) rfl
  h0 ⟨h1,h2⟩

theorem seed108 (r : Model) : Yes (asgn r) (seeds 108) :=
  moveClause r 108 (sparseMask 0x520099) (by decide +kernel) fun h =>
  let h0 := neg h (eq78 r) rfl
  let h1 := pos h (eq42 r) rfl
  h1 h0.1

theorem seed109 (r : Model) : Yes (asgn r) (seeds 109) :=
  moveClause r 109 (sparseMask 0x980099) (by decide +kernel) fun h =>
  let h0 := neg h (eq78 r) rfl
  let h1 := pos h (eq77 r) rfl
  h1 h0.2

theorem seed110 (r : Model) : Yes (asgn r) (seeds 110) :=
  moveClause r 110 (sparseMask 0x510097009a) (by decide +kernel) fun h =>
  let h0 := pos h (eq78 r) rfl
  let h1 := neg h (eq42 r) rfl
  let h2 := neg h (eq77 r) rfl
  h0 ⟨h1,h2⟩

theorem seed111 (r : Model) : Yes (asgn r) (seeds 111) :=
  moveClause r 111 (sparseMask 0x5c009d) (by decide +kernel) fun h =>
  let h0 := neg h (eq80 r) rfl
  let h1 := pos h (eq47 r) rfl
  h1 h0.1

theorem seed112 (r : Model) : Yes (asgn r) (seeds 112) :=
  moveClause r 112 (sparseMask 0x9c009d) (by decide +kernel) fun h =>
  let h0 := neg h (eq80 r) rfl
  let h1 := pos h (eq79 r) rfl
  h1 h0.2

theorem seed113 (r : Model) : Yes (asgn r) (seeds 113) :=
  moveClause r 113 (sparseMask 0x5b009b009e) (by decide +kernel) fun h =>
  let h0 := pos h (eq80 r) rfl
  let h1 := neg h (eq47 r) rfl
  let h2 := neg h (eq79 r) rfl
  h0 ⟨h1,h2⟩

theorem seed114 (r : Model) : Yes (asgn r) (seeds 114) :=
  moveClause r 114 (sparseMask 0x6600a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq82 r) rfl
  let h1 := pos h (eq52 r) rfl
  h1 h0.1

theorem seed115 (r : Model) : Yes (asgn r) (seeds 115) :=
  moveClause r 115 (sparseMask 0xa000a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq82 r) rfl
  let h1 := pos h (eq81 r) rfl
  h1 h0.2

theorem seed116 (r : Model) : Yes (asgn r) (seeds 116) :=
  moveClause r 116 (sparseMask 0x65009f00a2) (by decide +kernel) fun h =>
  let h0 := pos h (eq82 r) rfl
  let h1 := neg h (eq52 r) rfl
  let h2 := neg h (eq81 r) rfl
  h0 ⟨h1,h2⟩

theorem seed117 (r : Model) : Yes (asgn r) (seeds 117) :=
  moveClause r 117 (sparseMask 0xa100a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq83 r) rfl
  let h1 := neg h (eq82 r) rfl
  h0.1 h1

theorem seed118 (r : Model) : Yes (asgn r) (seeds 118) :=
  moveClause r 118 (sparseMask 0x9d00a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq83 r) rfl
  let h1 := neg h (eq80 r) rfl
  h0.2.1 h1

theorem seed119 (r : Model) : Yes (asgn r) (seeds 119) :=
  moveClause r 119 (sparseMask 0x9900a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq83 r) rfl
  let h1 := neg h (eq78 r) rfl
  h0.2.2.1 h1

theorem seed120 (r : Model) : Yes (asgn r) (seeds 120) :=
  moveClause r 120 (sparseMask 0x9500a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq83 r) rfl
  let h1 := neg h (eq76 r) rfl
  h0.2.2.2.1 h1

theorem seed121 (r : Model) : Yes (asgn r) (seeds 121) :=
  moveClause r 121 (sparseMask 0x9100a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq83 r) rfl
  let h1 := neg h (eq74 r) rfl
  h0.2.2.2.2.1 h1

theorem seed122 (r : Model) : Yes (asgn r) (seeds 122) :=
  moveClause r 122 (sparseMask 0x8d00a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq83 r) rfl
  let h1 := neg h (eq72 r) rfl
  h0.2.2.2.2.2 h1

theorem seed123 (r : Model) : Yes (asgn r) (seeds 123) :=
  moveClause r 123 (sparseMask 0x8e00920096009a009e00a200a4) (by decide +kernel) fun h =>
  let h0 := pos h (eq83 r) rfl
  let h1 := pos h (eq82 r) rfl
  let h2 := pos h (eq80 r) rfl
  let h3 := pos h (eq78 r) rfl
  let h4 := pos h (eq76 r) rfl
  let h5 := pos h (eq74 r) rfl
  let h6 := pos h (eq72 r) rfl
  h0 ⟨h1,h2,h3,h4,h5,h6⟩

theorem seed124 (r : Model) : Yes (asgn r) (seeds 124) :=
  moveClause r 124 (sparseMask 0x6b00a4) (by decide +kernel) fun h =>
  let h0 := neg h (eq55 r) rfl
  let h1 := pos h (eq83 r) rfl
  h1 ⟨(fun x : q82 r => r.q.back 0 2 10 h0 x.2 ⟨(swap r 0 10 x.1.2),x.1.1⟩),(fun x : q80 r => r.q.back 0 2 9 h0 x.2 ⟨(swap r 0 9 x.1.2),x.1.1⟩),(fun x : q78 r => r.q.back 0 2 8 h0 x.2 ⟨(swap r 0 8 x.1.2),x.1.1⟩),(fun x : q76 r => r.q.back 0 2 7 h0 x.2 ⟨(swap r 0 7 x.1.2),x.1.1⟩),(fun x : q74 r => r.q.back 0 2 6 h0 x.2 ⟨(swap r 0 6 x.1.2),x.1.1⟩),(fun x : q72 r => r.q.back 0 2 5 h0 x.2 ⟨(swap r 0 5 x.1.2),x.1.1⟩)⟩

theorem seed125 (r : Model) : Yes (asgn r) (seeds 125) :=
  moveClause r 125 (sparseMask 0xa500a8) (by decide +kernel) fun h =>
  let h0 := neg h (eq84 r) rfl
  let h1 := pos h (eq85 r) rfl
  h1 ((r.q.sub 0 3 h0))

theorem seed126 (r : Model) : Yes (asgn r) (seeds 126) :=
  moveClause r 126 (sparseMask 0xa500a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq84 r) rfl
  let h1 := neg h (eq86 r) rfl
  r.q.asymm 0 3 h0 h1

theorem seed127 (r : Model) : Yes (asgn r) (seeds 127) :=
  moveClause r 127 (sparseMask 0x800ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq88 r) rfl
  let h1 := pos h (eq5 r) rfl
  h1 h0.1

theorem seed128 (r : Model) : Yes (asgn r) (seeds 128) :=
  moveClause r 128 (sparseMask 0xac00ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq88 r) rfl
  let h1 := pos h (eq87 r) rfl
  h1 h0.2

theorem seed129 (r : Model) : Yes (asgn r) (seeds 129) :=
  moveClause r 129 (sparseMask 0x700ab00ae) (by decide +kernel) fun h =>
  let h0 := pos h (eq88 r) rfl
  let h1 := neg h (eq5 r) rfl
  let h2 := neg h (eq87 r) rfl
  h0 ⟨h1,h2⟩

theorem seed130 (r : Model) : Yes (asgn r) (seeds 130) :=
  moveClause r 130 (sparseMask 0xe00b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq90 r) rfl
  let h1 := pos h (eq8 r) rfl
  h1 h0.1

theorem seed131 (r : Model) : Yes (asgn r) (seeds 131) :=
  moveClause r 131 (sparseMask 0xb000b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq90 r) rfl
  let h1 := pos h (eq89 r) rfl
  h1 h0.2

theorem seed132 (r : Model) : Yes (asgn r) (seeds 132) :=
  moveClause r 132 (sparseMask 0xd00af00b2) (by decide +kernel) fun h =>
  let h0 := pos h (eq90 r) rfl
  let h1 := neg h (eq8 r) rfl
  let h2 := neg h (eq89 r) rfl
  h0 ⟨h1,h2⟩

theorem seed133 (r : Model) : Yes (asgn r) (seeds 133) :=
  moveClause r 133 (sparseMask 0x1400b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq92 r) rfl
  let h1 := pos h (eq11 r) rfl
  h1 h0.1

theorem seed134 (r : Model) : Yes (asgn r) (seeds 134) :=
  moveClause r 134 (sparseMask 0xb400b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq92 r) rfl
  let h1 := pos h (eq91 r) rfl
  h1 h0.2

theorem seed135 (r : Model) : Yes (asgn r) (seeds 135) :=
  moveClause r 135 (sparseMask 0x1300b300b6) (by decide +kernel) fun h =>
  let h0 := pos h (eq92 r) rfl
  let h1 := neg h (eq11 r) rfl
  let h2 := neg h (eq91 r) rfl
  h0 ⟨h1,h2⟩

theorem seed136 (r : Model) : Yes (asgn r) (seeds 136) :=
  moveClause r 136 (sparseMask 0x1a00b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq94 r) rfl
  let h1 := pos h (eq14 r) rfl
  h1 h0.1

theorem seed137 (r : Model) : Yes (asgn r) (seeds 137) :=
  moveClause r 137 (sparseMask 0xb800b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq94 r) rfl
  let h1 := pos h (eq93 r) rfl
  h1 h0.2

theorem seed138 (r : Model) : Yes (asgn r) (seeds 138) :=
  moveClause r 138 (sparseMask 0x1900b700ba) (by decide +kernel) fun h =>
  let h0 := pos h (eq94 r) rfl
  let h1 := neg h (eq14 r) rfl
  let h2 := neg h (eq93 r) rfl
  h0 ⟨h1,h2⟩

theorem seed139 (r : Model) : Yes (asgn r) (seeds 139) :=
  moveClause r 139 (sparseMask 0x2000bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq96 r) rfl
  let h1 := pos h (eq17 r) rfl
  h1 h0.1

theorem seed140 (r : Model) : Yes (asgn r) (seeds 140) :=
  moveClause r 140 (sparseMask 0xbc00bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq96 r) rfl
  let h1 := pos h (eq95 r) rfl
  h1 h0.2

theorem seed141 (r : Model) : Yes (asgn r) (seeds 141) :=
  moveClause r 141 (sparseMask 0x1f00bb00be) (by decide +kernel) fun h =>
  let h0 := pos h (eq96 r) rfl
  let h1 := neg h (eq17 r) rfl
  let h2 := neg h (eq95 r) rfl
  h0 ⟨h1,h2⟩

theorem seed142 (r : Model) : Yes (asgn r) (seeds 142) :=
  moveClause r 142 (sparseMask 0x2600c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq98 r) rfl
  let h1 := pos h (eq20 r) rfl
  h1 h0.1

theorem seed143 (r : Model) : Yes (asgn r) (seeds 143) :=
  moveClause r 143 (sparseMask 0xc000c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq98 r) rfl
  let h1 := pos h (eq97 r) rfl
  h1 h0.2

theorem seed144 (r : Model) : Yes (asgn r) (seeds 144) :=
  moveClause r 144 (sparseMask 0x2500bf00c2) (by decide +kernel) fun h =>
  let h0 := pos h (eq98 r) rfl
  let h1 := neg h (eq20 r) rfl
  let h2 := neg h (eq97 r) rfl
  h0 ⟨h1,h2⟩

theorem seed145 (r : Model) : Yes (asgn r) (seeds 145) :=
  moveClause r 145 (sparseMask 0xc100c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq99 r) rfl
  let h1 := neg h (eq98 r) rfl
  h0.1 h1

theorem seed146 (r : Model) : Yes (asgn r) (seeds 146) :=
  moveClause r 146 (sparseMask 0xbd00c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq99 r) rfl
  let h1 := neg h (eq96 r) rfl
  h0.2.1 h1

theorem seed147 (r : Model) : Yes (asgn r) (seeds 147) :=
  moveClause r 147 (sparseMask 0xb900c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq99 r) rfl
  let h1 := neg h (eq94 r) rfl
  h0.2.2.1 h1

theorem seed148 (r : Model) : Yes (asgn r) (seeds 148) :=
  moveClause r 148 (sparseMask 0xb500c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq99 r) rfl
  let h1 := neg h (eq92 r) rfl
  h0.2.2.2.1 h1

theorem seed149 (r : Model) : Yes (asgn r) (seeds 149) :=
  moveClause r 149 (sparseMask 0xb100c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq99 r) rfl
  let h1 := neg h (eq90 r) rfl
  h0.2.2.2.2.1 h1

theorem seed150 (r : Model) : Yes (asgn r) (seeds 150) :=
  moveClause r 150 (sparseMask 0xad00c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq99 r) rfl
  let h1 := neg h (eq88 r) rfl
  h0.2.2.2.2.2 h1

theorem seed151 (r : Model) : Yes (asgn r) (seeds 151) :=
  moveClause r 151 (sparseMask 0xae00b200b600ba00be00c200c4) (by decide +kernel) fun h =>
  let h0 := pos h (eq99 r) rfl
  let h1 := pos h (eq98 r) rfl
  let h2 := pos h (eq96 r) rfl
  let h3 := pos h (eq94 r) rfl
  let h4 := pos h (eq92 r) rfl
  let h5 := pos h (eq90 r) rfl
  let h6 := pos h (eq88 r) rfl
  h0 ⟨h1,h2,h3,h4,h5,h6⟩

theorem seed152 (r : Model) : Yes (asgn r) (seeds 152) :=
  moveClause r 152 (sparseMask 0xa500c4) (by decide +kernel) fun h =>
  let h0 := neg h (eq84 r) rfl
  let h1 := pos h (eq99 r) rfl
  h1 ⟨(fun x : q98 r => r.q.forward 0 3 10 h0 x.1 (swap r 3 10 x.2)),(fun x : q96 r => r.q.forward 0 3 9 h0 x.1 (swap r 3 9 x.2)),(fun x : q94 r => r.q.forward 0 3 8 h0 x.1 (swap r 3 8 x.2)),(fun x : q92 r => r.q.forward 0 3 7 h0 x.1 (swap r 3 7 x.2)),(fun x : q90 r => r.q.forward 0 3 6 h0 x.1 (swap r 3 6 x.2)),(fun x : q88 r => r.q.forward 0 3 5 h0 x.1 (swap r 3 5 x.2))⟩

theorem seed153 (r : Model) : Yes (asgn r) (seeds 153) :=
  moveClause r 153 (sparseMask 0x3400c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq101 r) rfl
  let h1 := pos h (eq27 r) rfl
  h1 h0.1

theorem seed154 (r : Model) : Yes (asgn r) (seeds 154) :=
  moveClause r 154 (sparseMask 0xc600c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq101 r) rfl
  let h1 := pos h (eq100 r) rfl
  h1 h0.2

theorem seed155 (r : Model) : Yes (asgn r) (seeds 155) :=
  moveClause r 155 (sparseMask 0x3300c500c8) (by decide +kernel) fun h =>
  let h0 := pos h (eq101 r) rfl
  let h1 := neg h (eq27 r) rfl
  let h2 := neg h (eq100 r) rfl
  h0 ⟨h1,h2⟩

theorem seed156 (r : Model) : Yes (asgn r) (seeds 156) :=
  moveClause r 156 (sparseMask 0x3e00cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq103 r) rfl
  let h1 := pos h (eq32 r) rfl
  h1 h0.1

theorem seed157 (r : Model) : Yes (asgn r) (seeds 157) :=
  moveClause r 157 (sparseMask 0xca00cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq103 r) rfl
  let h1 := pos h (eq102 r) rfl
  h1 h0.2

theorem seed158 (r : Model) : Yes (asgn r) (seeds 158) :=
  moveClause r 158 (sparseMask 0x3d00c900cc) (by decide +kernel) fun h =>
  let h0 := pos h (eq103 r) rfl
  let h1 := neg h (eq32 r) rfl
  let h2 := neg h (eq102 r) rfl
  h0 ⟨h1,h2⟩

theorem seed159 (r : Model) : Yes (asgn r) (seeds 159) :=
  moveClause r 159 (sparseMask 0x4800cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq105 r) rfl
  let h1 := pos h (eq37 r) rfl
  h1 h0.1

theorem seed160 (r : Model) : Yes (asgn r) (seeds 160) :=
  moveClause r 160 (sparseMask 0xce00cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq105 r) rfl
  let h1 := pos h (eq104 r) rfl
  h1 h0.2

theorem seed161 (r : Model) : Yes (asgn r) (seeds 161) :=
  moveClause r 161 (sparseMask 0x4700cd00d0) (by decide +kernel) fun h =>
  let h0 := pos h (eq105 r) rfl
  let h1 := neg h (eq37 r) rfl
  let h2 := neg h (eq104 r) rfl
  h0 ⟨h1,h2⟩

theorem seed162 (r : Model) : Yes (asgn r) (seeds 162) :=
  moveClause r 162 (sparseMask 0x5200d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq107 r) rfl
  let h1 := pos h (eq42 r) rfl
  h1 h0.1

theorem seed163 (r : Model) : Yes (asgn r) (seeds 163) :=
  moveClause r 163 (sparseMask 0xd200d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq107 r) rfl
  let h1 := pos h (eq106 r) rfl
  h1 h0.2

theorem seed164 (r : Model) : Yes (asgn r) (seeds 164) :=
  moveClause r 164 (sparseMask 0x5100d100d4) (by decide +kernel) fun h =>
  let h0 := pos h (eq107 r) rfl
  let h1 := neg h (eq42 r) rfl
  let h2 := neg h (eq106 r) rfl
  h0 ⟨h1,h2⟩

theorem seed165 (r : Model) : Yes (asgn r) (seeds 165) :=
  moveClause r 165 (sparseMask 0x5c00d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq109 r) rfl
  let h1 := pos h (eq47 r) rfl
  h1 h0.1

theorem seed166 (r : Model) : Yes (asgn r) (seeds 166) :=
  moveClause r 166 (sparseMask 0xd600d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq109 r) rfl
  let h1 := pos h (eq108 r) rfl
  h1 h0.2

theorem seed167 (r : Model) : Yes (asgn r) (seeds 167) :=
  moveClause r 167 (sparseMask 0x5b00d500d8) (by decide +kernel) fun h =>
  let h0 := pos h (eq109 r) rfl
  let h1 := neg h (eq47 r) rfl
  let h2 := neg h (eq108 r) rfl
  h0 ⟨h1,h2⟩

theorem seed168 (r : Model) : Yes (asgn r) (seeds 168) :=
  moveClause r 168 (sparseMask 0x6600db) (by decide +kernel) fun h =>
  let h0 := neg h (eq111 r) rfl
  let h1 := pos h (eq52 r) rfl
  h1 h0.1

theorem seed169 (r : Model) : Yes (asgn r) (seeds 169) :=
  moveClause r 169 (sparseMask 0xda00db) (by decide +kernel) fun h =>
  let h0 := neg h (eq111 r) rfl
  let h1 := pos h (eq110 r) rfl
  h1 h0.2

theorem seed170 (r : Model) : Yes (asgn r) (seeds 170) :=
  moveClause r 170 (sparseMask 0x6500d900dc) (by decide +kernel) fun h =>
  let h0 := pos h (eq111 r) rfl
  let h1 := neg h (eq52 r) rfl
  let h2 := neg h (eq110 r) rfl
  h0 ⟨h1,h2⟩

theorem seed171 (r : Model) : Yes (asgn r) (seeds 171) :=
  moveClause r 171 (sparseMask 0xdb00dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq112 r) rfl
  let h1 := neg h (eq111 r) rfl
  h0.1 h1

theorem seed172 (r : Model) : Yes (asgn r) (seeds 172) :=
  moveClause r 172 (sparseMask 0xd700dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq112 r) rfl
  let h1 := neg h (eq109 r) rfl
  h0.2.1 h1

theorem seed173 (r : Model) : Yes (asgn r) (seeds 173) :=
  moveClause r 173 (sparseMask 0xd300dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq112 r) rfl
  let h1 := neg h (eq107 r) rfl
  h0.2.2.1 h1

theorem seed174 (r : Model) : Yes (asgn r) (seeds 174) :=
  moveClause r 174 (sparseMask 0xcf00dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq112 r) rfl
  let h1 := neg h (eq105 r) rfl
  h0.2.2.2.1 h1

theorem seed175 (r : Model) : Yes (asgn r) (seeds 175) :=
  moveClause r 175 (sparseMask 0xcb00dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq112 r) rfl
  let h1 := neg h (eq103 r) rfl
  h0.2.2.2.2.1 h1

theorem seed176 (r : Model) : Yes (asgn r) (seeds 176) :=
  moveClause r 176 (sparseMask 0xc700dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq112 r) rfl
  let h1 := neg h (eq101 r) rfl
  h0.2.2.2.2.2 h1

theorem seed177 (r : Model) : Yes (asgn r) (seeds 177) :=
  moveClause r 177 (sparseMask 0xc800cc00d000d400d800dc00de) (by decide +kernel) fun h =>
  let h0 := pos h (eq112 r) rfl
  let h1 := pos h (eq111 r) rfl
  let h2 := pos h (eq109 r) rfl
  let h3 := pos h (eq107 r) rfl
  let h4 := pos h (eq105 r) rfl
  let h5 := pos h (eq103 r) rfl
  let h6 := pos h (eq101 r) rfl
  h0 ⟨h1,h2,h3,h4,h5,h6⟩

theorem seed178 (r : Model) : Yes (asgn r) (seeds 178) :=
  moveClause r 178 (sparseMask 0xa500de) (by decide +kernel) fun h =>
  let h0 := neg h (eq84 r) rfl
  let h1 := pos h (eq112 r) rfl
  h1 ⟨(fun x : q111 r => r.q.back 0 3 10 h0 x.2 ⟨(swap r 0 10 x.1.2),x.1.1⟩),(fun x : q109 r => r.q.back 0 3 9 h0 x.2 ⟨(swap r 0 9 x.1.2),x.1.1⟩),(fun x : q107 r => r.q.back 0 3 8 h0 x.2 ⟨(swap r 0 8 x.1.2),x.1.1⟩),(fun x : q105 r => r.q.back 0 3 7 h0 x.2 ⟨(swap r 0 7 x.1.2),x.1.1⟩),(fun x : q103 r => r.q.back 0 3 6 h0 x.2 ⟨(swap r 0 6 x.1.2),x.1.1⟩),(fun x : q101 r => r.q.back 0 3 5 h0 x.2 ⟨(swap r 0 5 x.1.2),x.1.1⟩)⟩

theorem seed179 (r : Model) : Yes (asgn r) (seeds 179) :=
  moveClause r 179 (sparseMask 0xdf00e2) (by decide +kernel) fun h =>
  let h0 := neg h (eq113 r) rfl
  let h1 := pos h (eq114 r) rfl
  h1 ((r.q.sub 0 4 h0))

end ElevenFiveSAT
