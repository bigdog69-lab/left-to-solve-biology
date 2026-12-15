import ElevenTriTable
namespace ElevenTriSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
theorem seed0 (r : Model) : Yes (asgn r) (seeds 0) := by
  suffices h : Yes (asgn r) 0x11 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 0 = 0x11 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq2 r) (by decide)
  have h1 := neg h (eq4 r) (by decide)
  exact r.q.asymm 0 1 h0 h1

theorem seed1 (r : Model) : Yes (asgn r) (seeds 1) := by
  suffices h : Yes (asgn r) 0x9400 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1 = 0x9400 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq10 r) (by decide)
  have h1 := neg h (eq8 r) (by decide)
  have h2 := neg h (eq9 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed2 (r : Model) : Yes (asgn r) (seeds 2) := by
  suffices h : Yes (asgn r) 0x250000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 2 = 0x250000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq13 r) (by decide)
  have h1 := neg h (eq11 r) (by decide)
  have h2 := neg h (eq12 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed3 (r : Model) : Yes (asgn r) (seeds 3) := by
  suffices h : Yes (asgn r) 0x9400000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 3 = 0x9400000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq16 r) (by decide)
  have h1 := neg h (eq14 r) (by decide)
  have h2 := neg h (eq15 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed4 (r : Model) : Yes (asgn r) (seeds 4) := by
  suffices h : Yes (asgn r) 0x250000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 4 = 0x250000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq19 r) (by decide)
  have h1 := neg h (eq17 r) (by decide)
  have h2 := neg h (eq18 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed5 (r : Model) : Yes (asgn r) (seeds 5) := by
  suffices h : Yes (asgn r) 0x4800000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 5 = 0x4800000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq22 r) (by decide)
  have h1 := pos h (eq20 r) (by decide)
  exact h1 h0.1

theorem seed6 (r : Model) : Yes (asgn r) (seeds 6) := by
  suffices h : Yes (asgn r) 0x9400000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 6 = 0x9400000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq22 r) (by decide)
  have h1 := neg h (eq20 r) (by decide)
  have h2 := neg h (eq21 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed7 (r : Model) : Yes (asgn r) (seeds 7) := by
  suffices h : Yes (asgn r) 0x120000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 7 = 0x120000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq25 r) (by decide)
  have h1 := pos h (eq23 r) (by decide)
  exact h1 h0.1

theorem seed8 (r : Model) : Yes (asgn r) (seeds 8) := by
  suffices h : Yes (asgn r) 0x250000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 8 = 0x250000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq25 r) (by decide)
  have h1 := neg h (eq23 r) (by decide)
  have h2 := neg h (eq24 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed9 (r : Model) : Yes (asgn r) (seeds 9) := by
  suffices h : Yes (asgn r) 0x9400000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 9 = 0x9400000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq28 r) (by decide)
  have h1 := neg h (eq26 r) (by decide)
  have h2 := neg h (eq27 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed10 (r : Model) : Yes (asgn r) (seeds 10) := by
  suffices h : Yes (asgn r) 0x14000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 10 = 0x14000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq29 r) (by decide)
  have h1 := neg h (eq28 r) (by decide)
  exact h0.1 h1

theorem seed11 (r : Model) : Yes (asgn r) (seeds 11) := by
  suffices h : Yes (asgn r) 0x10100000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 11 = 0x10100000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq29 r) (by decide)
  have h1 := neg h (eq25 r) (by decide)
  exact h0.2.1 h1

theorem seed12 (r : Model) : Yes (asgn r) (seeds 12) := by
  suffices h : Yes (asgn r) 0x10004000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 12 = 0x10004000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq29 r) (by decide)
  have h1 := neg h (eq22 r) (by decide)
  exact h0.2.2.1 h1

theorem seed13 (r : Model) : Yes (asgn r) (seeds 13) := by
  suffices h : Yes (asgn r) 0x10000100000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 13 = 0x10000100000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq29 r) (by decide)
  have h1 := neg h (eq19 r) (by decide)
  exact h0.2.2.2.1 h1

theorem seed14 (r : Model) : Yes (asgn r) (seeds 14) := by
  suffices h : Yes (asgn r) 0x10000004000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 14 = 0x10000004000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq29 r) (by decide)
  have h1 := neg h (eq16 r) (by decide)
  exact h0.2.2.2.2.1 h1

theorem seed15 (r : Model) : Yes (asgn r) (seeds 15) := by
  suffices h : Yes (asgn r) 0x10000000100000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 15 = 0x10000000100000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq29 r) (by decide)
  have h1 := neg h (eq13 r) (by decide)
  exact h0.2.2.2.2.2.1 h1

theorem seed16 (r : Model) : Yes (asgn r) (seeds 16) := by
  suffices h : Yes (asgn r) 0x10000000004000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 16 = 0x10000000004000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq29 r) (by decide)
  have h1 := neg h (eq10 r) (by decide)
  exact h0.2.2.2.2.2.2.1 h1

theorem seed17 (r : Model) : Yes (asgn r) (seeds 17) := by
  suffices h : Yes (asgn r) 0x20000000000001 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 17 = 0x20000000000001 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq2 r) (by decide)
  have h1 := pos h (eq29 r) (by decide)
  exact h1 ⟨(fun x : q28 r => r.q.forward 0 1 10 h0 x.1 (swap r 1 10 x.2)),(fun x : q25 r => r.q.forward 0 1 9 h0 x.1 (swap r 1 9 x.2)),(fun x : q22 r => r.q.forward 0 1 8 h0 x.1 (swap r 1 8 x.2)),(fun x : q19 r => r.q.forward 0 1 7 h0 x.1 (swap r 1 7 x.2)),(fun x : q16 r => r.q.forward 0 1 6 h0 x.1 (swap r 1 6 x.2)),(fun x : q13 r => r.q.forward 0 1 5 h0 x.1 (swap r 1 5 x.2)),(fun x : q10 r => r.q.forward 0 1 4 h0 x.1 (swap r 1 4 x.2)),(fun x : q7 r => r.q.forward 0 1 3 h0 x.1 (swap r 1 3 x.2))⟩

theorem seed18 (r : Model) : Yes (asgn r) (seeds 18) := by
  suffices h : Yes (asgn r) 0x1400000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 18 = 0x1400000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq33 r) (by decide)
  have h1 := neg h (eq32 r) (by decide)
  exact h0.1 h1

theorem seed19 (r : Model) : Yes (asgn r) (seeds 19) := by
  suffices h : Yes (asgn r) 0x2900000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 19 = 0x2900000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq33 r) (by decide)
  have h1 := pos h (eq32 r) (by decide)
  have h2 := neg h (eq31 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed20 (r : Model) : Yes (asgn r) (seeds 20) := by
  suffices h : Yes (asgn r) 0x9040000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 20 = 0x9040000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq34 r) (by decide)
  have h1 := neg h (eq30 r) (by decide)
  have h2 := neg h (eq33 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed21 (r : Model) : Yes (asgn r) (seeds 21) := by
  suffices h : Yes (asgn r) 0x500000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 21 = 0x500000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq38 r) (by decide)
  have h1 := neg h (eq37 r) (by decide)
  exact h0.1 h1

theorem seed22 (r : Model) : Yes (asgn r) (seeds 22) := by
  suffices h : Yes (asgn r) 0x480000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 22 = 0x480000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq38 r) (by decide)
  have h1 := pos h (eq36 r) (by decide)
  exact h1 h0.2

theorem seed23 (r : Model) : Yes (asgn r) (seeds 23) := by
  suffices h : Yes (asgn r) 0xa40000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 23 = 0xa40000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq38 r) (by decide)
  have h1 := pos h (eq37 r) (by decide)
  have h2 := neg h (eq36 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed24 (r : Model) : Yes (asgn r) (seeds 24) := by
  suffices h : Yes (asgn r) 0x2410000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 24 = 0x2410000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq39 r) (by decide)
  have h1 := neg h (eq35 r) (by decide)
  have h2 := neg h (eq38 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed25 (r : Model) : Yes (asgn r) (seeds 25) := by
  suffices h : Yes (asgn r) 0x140000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 25 = 0x140000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq43 r) (by decide)
  have h1 := neg h (eq42 r) (by decide)
  exact h0.1 h1

theorem seed26 (r : Model) : Yes (asgn r) (seeds 26) := by
  suffices h : Yes (asgn r) 0x120000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 26 = 0x120000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq43 r) (by decide)
  have h1 := pos h (eq41 r) (by decide)
  exact h1 h0.2

theorem seed27 (r : Model) : Yes (asgn r) (seeds 27) := by
  suffices h : Yes (asgn r) 0x290000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 27 = 0x290000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq43 r) (by decide)
  have h1 := pos h (eq42 r) (by decide)
  have h2 := neg h (eq41 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed28 (r : Model) : Yes (asgn r) (seeds 28) := by
  suffices h : Yes (asgn r) 0x904000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 28 = 0x904000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq44 r) (by decide)
  have h1 := neg h (eq40 r) (by decide)
  have h2 := neg h (eq43 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed29 (r : Model) : Yes (asgn r) (seeds 29) := by
  suffices h : Yes (asgn r) 0x50000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 29 = 0x50000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq48 r) (by decide)
  have h1 := neg h (eq47 r) (by decide)
  exact h0.1 h1

theorem seed30 (r : Model) : Yes (asgn r) (seeds 30) := by
  suffices h : Yes (asgn r) 0x48000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 30 = 0x48000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq48 r) (by decide)
  have h1 := pos h (eq46 r) (by decide)
  exact h1 h0.2

theorem seed31 (r : Model) : Yes (asgn r) (seeds 31) := by
  suffices h : Yes (asgn r) 0xa4000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 31 = 0xa4000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq48 r) (by decide)
  have h1 := pos h (eq47 r) (by decide)
  have h2 := neg h (eq46 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed32 (r : Model) : Yes (asgn r) (seeds 32) := by
  suffices h : Yes (asgn r) 0x241000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 32 = 0x241000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq49 r) (by decide)
  have h1 := neg h (eq45 r) (by decide)
  have h2 := neg h (eq48 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed33 (r : Model) : Yes (asgn r) (seeds 33) := by
  suffices h : Yes (asgn r) 0x14000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 33 = 0x14000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq53 r) (by decide)
  have h1 := neg h (eq52 r) (by decide)
  exact h0.1 h1

theorem seed34 (r : Model) : Yes (asgn r) (seeds 34) := by
  suffices h : Yes (asgn r) 0x12000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 34 = 0x12000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq53 r) (by decide)
  have h1 := pos h (eq51 r) (by decide)
  exact h1 h0.2

theorem seed35 (r : Model) : Yes (asgn r) (seeds 35) := by
  suffices h : Yes (asgn r) 0x29000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 35 = 0x29000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq53 r) (by decide)
  have h1 := pos h (eq52 r) (by decide)
  have h2 := neg h (eq51 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed36 (r : Model) : Yes (asgn r) (seeds 36) := by
  suffices h : Yes (asgn r) 0x90400000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 36 = 0x90400000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq54 r) (by decide)
  have h1 := neg h (eq50 r) (by decide)
  have h2 := neg h (eq53 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed37 (r : Model) : Yes (asgn r) (seeds 37) := by
  suffices h : Yes (asgn r) 0x5000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 37 = 0x5000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq58 r) (by decide)
  have h1 := neg h (eq57 r) (by decide)
  exact h0.1 h1

theorem seed38 (r : Model) : Yes (asgn r) (seeds 38) := by
  suffices h : Yes (asgn r) 0x4800000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 38 = 0x4800000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq58 r) (by decide)
  have h1 := pos h (eq56 r) (by decide)
  exact h1 h0.2

theorem seed39 (r : Model) : Yes (asgn r) (seeds 39) := by
  suffices h : Yes (asgn r) 0xa400000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 39 = 0xa400000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq58 r) (by decide)
  have h1 := pos h (eq57 r) (by decide)
  have h2 := neg h (eq56 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed40 (r : Model) : Yes (asgn r) (seeds 40) := by
  suffices h : Yes (asgn r) 0x24100000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 40 = 0x24100000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq59 r) (by decide)
  have h1 := neg h (eq55 r) (by decide)
  have h2 := neg h (eq58 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed41 (r : Model) : Yes (asgn r) (seeds 41) := by
  suffices h : Yes (asgn r) 0x1400000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 41 = 0x1400000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq63 r) (by decide)
  have h1 := neg h (eq62 r) (by decide)
  exact h0.1 h1

theorem seed42 (r : Model) : Yes (asgn r) (seeds 42) := by
  suffices h : Yes (asgn r) 0x1200000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 42 = 0x1200000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq63 r) (by decide)
  have h1 := pos h (eq61 r) (by decide)
  exact h1 h0.2

theorem seed43 (r : Model) : Yes (asgn r) (seeds 43) := by
  suffices h : Yes (asgn r) 0x9040000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 43 = 0x9040000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq64 r) (by decide)
  have h1 := neg h (eq60 r) (by decide)
  have h2 := neg h (eq63 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed44 (r : Model) : Yes (asgn r) (seeds 44) := by
  suffices h : Yes (asgn r) 0x480000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 44 = 0x480000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq68 r) (by decide)
  have h1 := pos h (eq66 r) (by decide)
  exact h1 h0.2

theorem seed45 (r : Model) : Yes (asgn r) (seeds 45) := by
  suffices h : Yes (asgn r) 0x1004000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 45 = 0x1004000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq70 r) (by decide)
  have h1 := neg h (eq64 r) (by decide)
  exact h0.2.1 h1

theorem seed46 (r : Model) : Yes (asgn r) (seeds 46) := by
  suffices h : Yes (asgn r) 0x1000010000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 46 = 0x1000010000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq70 r) (by decide)
  have h1 := neg h (eq59 r) (by decide)
  exact h0.2.2.1 h1

theorem seed47 (r : Model) : Yes (asgn r) (seeds 47) := by
  suffices h : Yes (asgn r) 0x1000000040000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 47 = 0x1000000040000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq70 r) (by decide)
  have h1 := neg h (eq54 r) (by decide)
  exact h0.2.2.2.1 h1

theorem seed48 (r : Model) : Yes (asgn r) (seeds 48) := by
  suffices h : Yes (asgn r) 0x1000000000100000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 48 = 0x1000000000100000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq70 r) (by decide)
  have h1 := neg h (eq49 r) (by decide)
  exact h0.2.2.2.2.1 h1

theorem seed49 (r : Model) : Yes (asgn r) (seeds 49) := by
  suffices h : Yes (asgn r) 0x1000000000000400000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 49 = 0x1000000000000400000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq70 r) (by decide)
  have h1 := neg h (eq44 r) (by decide)
  exact h0.2.2.2.2.2.1 h1

theorem seed50 (r : Model) : Yes (asgn r) (seeds 50) := by
  suffices h : Yes (asgn r) 0x1000000000000001000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 50 = 0x1000000000000001000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq70 r) (by decide)
  have h1 := neg h (eq39 r) (by decide)
  exact h0.2.2.2.2.2.2.1 h1

theorem seed51 (r : Model) : Yes (asgn r) (seeds 51) := by
  suffices h : Yes (asgn r) 0x1000000000000000004000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 51 = 0x1000000000000000004000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq70 r) (by decide)
  have h1 := neg h (eq34 r) (by decide)
  exact h0.2.2.2.2.2.2.2 h1

theorem seed52 (r : Model) : Yes (asgn r) (seeds 52) := by
  suffices h : Yes (asgn r) 0x2000000000000000000000000000000001 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 52 = 0x2000000000000000000000000000000001 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq2 r) (by decide)
  have h1 := pos h (eq70 r) (by decide)
  exact h1 ⟨(fun x : q69 r => r.q.back 0 1 10 h0 x.1 ⟨(swap r 0 10 x.2.2),x.2.1⟩),(fun x : q64 r => r.q.back 0 1 9 h0 x.1 ⟨(swap r 0 9 x.2.2),x.2.1⟩),(fun x : q59 r => r.q.back 0 1 8 h0 x.1 ⟨(swap r 0 8 x.2.2),x.2.1⟩),(fun x : q54 r => r.q.back 0 1 7 h0 x.1 ⟨(swap r 0 7 x.2.2),x.2.1⟩),(fun x : q49 r => r.q.back 0 1 6 h0 x.1 ⟨(swap r 0 6 x.2.2),x.2.1⟩),(fun x : q44 r => r.q.back 0 1 5 h0 x.1 ⟨(swap r 0 5 x.2.2),x.2.1⟩),(fun x : q39 r => r.q.back 0 1 4 h0 x.1 ⟨(swap r 0 4 x.2.2),x.2.1⟩),(fun x : q34 r => r.q.back 0 1 3 h0 x.1 ⟨(swap r 0 3 x.2.2),x.2.1⟩)⟩

theorem seed53 (r : Model) : Yes (asgn r) (seeds 53) := by
  suffices h : Yes (asgn r) 0x44000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 53 = 0x44000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq71 r) (by decide)
  have h1 := neg h (eq73 r) (by decide)
  exact r.q.asymm 0 2 h0 h1

theorem seed54 (r : Model) : Yes (asgn r) (seeds 54) := by
  suffices h : Yes (asgn r) 0x9000000000000000000000000000000010000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 54 = 0x9000000000000000000000000000000010000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq79 r) (by decide)
  have h1 := neg h (eq11 r) (by decide)
  have h2 := neg h (eq78 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed55 (r : Model) : Yes (asgn r) (seeds 55) := by
  suffices h : Yes (asgn r) 0x90000000000000000000000000000000400000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 55 = 0x90000000000000000000000000000000400000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq81 r) (by decide)
  have h1 := neg h (eq14 r) (by decide)
  have h2 := neg h (eq80 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed56 (r : Model) : Yes (asgn r) (seeds 56) := by
  suffices h : Yes (asgn r) 0x900000000000000000000000000000010000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 56 = 0x900000000000000000000000000000010000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq83 r) (by decide)
  have h1 := neg h (eq17 r) (by decide)
  have h2 := neg h (eq82 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed57 (r : Model) : Yes (asgn r) (seeds 57) := by
  suffices h : Yes (asgn r) 0x4000000000000000000000000000000800000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 57 = 0x4000000000000000000000000000000800000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq85 r) (by decide)
  have h1 := pos h (eq20 r) (by decide)
  exact h1 h0.1

theorem seed58 (r : Model) : Yes (asgn r) (seeds 58) := by
  suffices h : Yes (asgn r) 0x9000000000000000000000000000000400000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 58 = 0x9000000000000000000000000000000400000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq85 r) (by decide)
  have h1 := neg h (eq20 r) (by decide)
  have h2 := neg h (eq84 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed59 (r : Model) : Yes (asgn r) (seeds 59) := by
  suffices h : Yes (asgn r) 0x90000000000000000000000000000010000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 59 = 0x90000000000000000000000000000010000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq87 r) (by decide)
  have h1 := neg h (eq23 r) (by decide)
  have h2 := neg h (eq86 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed60 (r : Model) : Yes (asgn r) (seeds 60) := by
  suffices h : Yes (asgn r) 0x900000000000000000000000000000400000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 60 = 0x900000000000000000000000000000400000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq89 r) (by decide)
  have h1 := neg h (eq26 r) (by decide)
  have h2 := neg h (eq88 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed61 (r : Model) : Yes (asgn r) (seeds 61) := by
  suffices h : Yes (asgn r) 0x1400000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 61 = 0x1400000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq90 r) (by decide)
  have h1 := neg h (eq89 r) (by decide)
  exact h0.1 h1

theorem seed62 (r : Model) : Yes (asgn r) (seeds 62) := by
  suffices h : Yes (asgn r) 0x1040000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 62 = 0x1040000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq90 r) (by decide)
  have h1 := neg h (eq87 r) (by decide)
  exact h0.2.1 h1

theorem seed63 (r : Model) : Yes (asgn r) (seeds 63) := by
  suffices h : Yes (asgn r) 0x1004000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 63 = 0x1004000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq90 r) (by decide)
  have h1 := neg h (eq85 r) (by decide)
  exact h0.2.2.1 h1

theorem seed64 (r : Model) : Yes (asgn r) (seeds 64) := by
  suffices h : Yes (asgn r) 0x1000400000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 64 = 0x1000400000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq90 r) (by decide)
  have h1 := neg h (eq83 r) (by decide)
  exact h0.2.2.2.1 h1

theorem seed65 (r : Model) : Yes (asgn r) (seeds 65) := by
  suffices h : Yes (asgn r) 0x1000040000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 65 = 0x1000040000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq90 r) (by decide)
  have h1 := neg h (eq81 r) (by decide)
  exact h0.2.2.2.2.1 h1

theorem seed66 (r : Model) : Yes (asgn r) (seeds 66) := by
  suffices h : Yes (asgn r) 0x1000004000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 66 = 0x1000004000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq90 r) (by decide)
  have h1 := neg h (eq79 r) (by decide)
  exact h0.2.2.2.2.2.1 h1

theorem seed67 (r : Model) : Yes (asgn r) (seeds 67) := by
  suffices h : Yes (asgn r) 0x2000000004000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 67 = 0x2000000004000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq71 r) (by decide)
  have h1 := pos h (eq90 r) (by decide)
  exact h1 ⟨(fun x : q89 r => r.q.forward 0 2 10 h0 x.1 (swap r 2 10 x.2)),(fun x : q87 r => r.q.forward 0 2 9 h0 x.1 (swap r 2 9 x.2)),(fun x : q85 r => r.q.forward 0 2 8 h0 x.1 (swap r 2 8 x.2)),(fun x : q83 r => r.q.forward 0 2 7 h0 x.1 (swap r 2 7 x.2)),(fun x : q81 r => r.q.forward 0 2 6 h0 x.1 (swap r 2 6 x.2)),(fun x : q79 r => r.q.forward 0 2 5 h0 x.1 (swap r 2 5 x.2)),(fun x : q77 r => r.q.forward 0 2 4 h0 x.1 (swap r 2 4 x.2)),(fun x : q75 r => r.q.forward 0 2 3 h0 x.1 (swap r 2 3 x.2))⟩

theorem seed68 (r : Model) : Yes (asgn r) (seeds 68) := by
  suffices h : Yes (asgn r) 0x24000000000000000000000000001000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 68 = 0x24000000000000000000000000001000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq92 r) (by decide)
  have h1 := neg h (eq33 r) (by decide)
  have h2 := neg h (eq91 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed69 (r : Model) : Yes (asgn r) (seeds 69) := by
  suffices h : Yes (asgn r) 0x240000000000000000000000000400000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 69 = 0x240000000000000000000000000400000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq94 r) (by decide)
  have h1 := neg h (eq38 r) (by decide)
  have h2 := neg h (eq93 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed70 (r : Model) : Yes (asgn r) (seeds 70) := by
  suffices h : Yes (asgn r) 0x2400000000000000000000000100000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 70 = 0x2400000000000000000000000100000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq96 r) (by decide)
  have h1 := neg h (eq43 r) (by decide)
  have h2 := neg h (eq95 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed71 (r : Model) : Yes (asgn r) (seeds 71) := by
  suffices h : Yes (asgn r) 0x24000000000000000000000040000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 71 = 0x24000000000000000000000040000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq98 r) (by decide)
  have h1 := neg h (eq48 r) (by decide)
  have h2 := neg h (eq97 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed72 (r : Model) : Yes (asgn r) (seeds 72) := by
  suffices h : Yes (asgn r) 0x240000000000000000000010000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 72 = 0x240000000000000000000010000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq100 r) (by decide)
  have h1 := neg h (eq53 r) (by decide)
  have h2 := neg h (eq99 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed73 (r : Model) : Yes (asgn r) (seeds 73) := by
  suffices h : Yes (asgn r) 0x2400000000000000000004000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 73 = 0x2400000000000000000004000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq102 r) (by decide)
  have h1 := neg h (eq58 r) (by decide)
  have h2 := neg h (eq101 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed74 (r : Model) : Yes (asgn r) (seeds 74) := by
  suffices h : Yes (asgn r) 0x24000000000000000001000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 74 = 0x24000000000000000001000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq104 r) (by decide)
  have h1 := neg h (eq63 r) (by decide)
  have h2 := neg h (eq103 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed75 (r : Model) : Yes (asgn r) (seeds 75) := by
  suffices h : Yes (asgn r) 0x110000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 75 = 0x110000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq107 r) (by decide)
  have h1 := neg h (eq104 r) (by decide)
  exact h0.2.1 h1

theorem seed76 (r : Model) : Yes (asgn r) (seeds 76) := by
  suffices h : Yes (asgn r) 0x101000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 76 = 0x101000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq107 r) (by decide)
  have h1 := neg h (eq102 r) (by decide)
  exact h0.2.2.1 h1

theorem seed77 (r : Model) : Yes (asgn r) (seeds 77) := by
  suffices h : Yes (asgn r) 0x100100000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 77 = 0x100100000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq107 r) (by decide)
  have h1 := neg h (eq100 r) (by decide)
  exact h0.2.2.2.1 h1

theorem seed78 (r : Model) : Yes (asgn r) (seeds 78) := by
  suffices h : Yes (asgn r) 0x100010000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 78 = 0x100010000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq107 r) (by decide)
  have h1 := neg h (eq98 r) (by decide)
  exact h0.2.2.2.2.1 h1

theorem seed79 (r : Model) : Yes (asgn r) (seeds 79) := by
  suffices h : Yes (asgn r) 0x100001000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 79 = 0x100001000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq107 r) (by decide)
  have h1 := neg h (eq96 r) (by decide)
  exact h0.2.2.2.2.2.1 h1

theorem seed80 (r : Model) : Yes (asgn r) (seeds 80) := by
  suffices h : Yes (asgn r) 0x100000100000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 80 = 0x100000100000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq107 r) (by decide)
  have h1 := neg h (eq94 r) (by decide)
  exact h0.2.2.2.2.2.2.1 h1

theorem seed81 (r : Model) : Yes (asgn r) (seeds 81) := by
  suffices h : Yes (asgn r) 0x100000010000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 81 = 0x100000010000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq107 r) (by decide)
  have h1 := neg h (eq92 r) (by decide)
  exact h0.2.2.2.2.2.2.2 h1

theorem seed82 (r : Model) : Yes (asgn r) (seeds 82) := by
  suffices h : Yes (asgn r) 0x200000000000000004000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 82 = 0x200000000000000004000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq71 r) (by decide)
  have h1 := pos h (eq107 r) (by decide)
  exact h1 ⟨(fun x : q106 r => r.q.back 0 2 10 h0 x.2 ⟨(swap r 0 10 x.1.2),x.1.1⟩),(fun x : q104 r => r.q.back 0 2 9 h0 x.2 ⟨(swap r 0 9 x.1.2),x.1.1⟩),(fun x : q102 r => r.q.back 0 2 8 h0 x.2 ⟨(swap r 0 8 x.1.2),x.1.1⟩),(fun x : q100 r => r.q.back 0 2 7 h0 x.2 ⟨(swap r 0 7 x.1.2),x.1.1⟩),(fun x : q98 r => r.q.back 0 2 6 h0 x.2 ⟨(swap r 0 6 x.1.2),x.1.1⟩),(fun x : q96 r => r.q.back 0 2 5 h0 x.2 ⟨(swap r 0 5 x.1.2),x.1.1⟩),(fun x : q94 r => r.q.back 0 2 4 h0 x.2 ⟨(swap r 0 4 x.1.2),x.1.1⟩),(fun x : q92 r => r.q.back 0 2 3 h0 x.2 ⟨(swap r 0 3 x.1.2),x.1.1⟩)⟩

theorem seed83 (r : Model) : Yes (asgn r) (seeds 83) := by
  suffices h : Yes (asgn r) 0x600000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 83 = 0x600000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq32 r) (by decide)
  have h1 := pos h (eq31 r) (by decide)
  exact h1 ((r.q.sub 0 3 h0))

theorem seed84 (r : Model) : Yes (asgn r) (seeds 84) := by
  suffices h : Yes (asgn r) 0x400000000000000000000000000000000000400000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 84 = 0x400000000000000000000000000000000000400000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq32 r) (by decide)
  have h1 := neg h (eq108 r) (by decide)
  exact r.q.asymm 0 3 h0 h1

theorem seed85 (r : Model) : Yes (asgn r) (seeds 85) := by
  suffices h : Yes (asgn r) 0x24000000000000000000000000000000000000000000000010000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 85 = 0x24000000000000000000000000000000000000000000000010000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq112 r) (by decide)
  have h1 := neg h (eq11 r) (by decide)
  have h2 := neg h (eq111 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed86 (r : Model) : Yes (asgn r) (seeds 86) := by
  suffices h : Yes (asgn r) 0x240000000000000000000000000000000000000000000000400000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 86 = 0x240000000000000000000000000000000000000000000000400000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq114 r) (by decide)
  have h1 := neg h (eq14 r) (by decide)
  have h2 := neg h (eq113 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed87 (r : Model) : Yes (asgn r) (seeds 87) := by
  suffices h : Yes (asgn r) 0x2400000000000000000000000000000000000000000000010000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 87 = 0x2400000000000000000000000000000000000000000000010000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq116 r) (by decide)
  have h1 := neg h (eq17 r) (by decide)
  have h2 := neg h (eq115 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed88 (r : Model) : Yes (asgn r) (seeds 88) := by
  suffices h : Yes (asgn r) 0x24000000000000000000000000000000000000000000000400000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 88 = 0x24000000000000000000000000000000000000000000000400000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq118 r) (by decide)
  have h1 := neg h (eq20 r) (by decide)
  have h2 := neg h (eq117 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed89 (r : Model) : Yes (asgn r) (seeds 89) := by
  suffices h : Yes (asgn r) 0x180000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 89 = 0x180000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq120 r) (by decide)
  have h1 := pos h (eq119 r) (by decide)
  exact h1 h0.2

theorem seed90 (r : Model) : Yes (asgn r) (seeds 90) := by
  suffices h : Yes (asgn r) 0x240000000000000000000000000000000000000000000010000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 90 = 0x240000000000000000000000000000000000000000000010000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq120 r) (by decide)
  have h1 := neg h (eq23 r) (by decide)
  have h2 := neg h (eq119 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed91 (r : Model) : Yes (asgn r) (seeds 91) := by
  suffices h : Yes (asgn r) 0x1000000000000000000000000000000000000000000000800000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 91 = 0x1000000000000000000000000000000000000000000000800000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq122 r) (by decide)
  have h1 := pos h (eq26 r) (by decide)
  exact h1 h0.1

theorem seed92 (r : Model) : Yes (asgn r) (seeds 92) := by
  suffices h : Yes (asgn r) 0x1800000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 92 = 0x1800000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq122 r) (by decide)
  have h1 := pos h (eq121 r) (by decide)
  exact h1 h0.2

theorem seed93 (r : Model) : Yes (asgn r) (seeds 93) := by
  suffices h : Yes (asgn r) 0x2400000000000000000000000000000000000000000000400000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 93 = 0x2400000000000000000000000000000000000000000000400000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq122 r) (by decide)
  have h1 := neg h (eq26 r) (by decide)
  have h2 := neg h (eq121 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed94 (r : Model) : Yes (asgn r) (seeds 94) := by
  suffices h : Yes (asgn r) 0x5000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 94 = 0x5000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq123 r) (by decide)
  have h1 := neg h (eq122 r) (by decide)
  exact h0.1 h1

theorem seed95 (r : Model) : Yes (asgn r) (seeds 95) := by
  suffices h : Yes (asgn r) 0x4100000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 95 = 0x4100000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq123 r) (by decide)
  have h1 := neg h (eq120 r) (by decide)
  exact h0.2.1 h1

theorem seed96 (r : Model) : Yes (asgn r) (seeds 96) := by
  suffices h : Yes (asgn r) 0x4010000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 96 = 0x4010000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq123 r) (by decide)
  have h1 := neg h (eq118 r) (by decide)
  exact h0.2.2.1 h1

theorem seed97 (r : Model) : Yes (asgn r) (seeds 97) := by
  suffices h : Yes (asgn r) 0x4001000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 97 = 0x4001000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq123 r) (by decide)
  have h1 := neg h (eq116 r) (by decide)
  exact h0.2.2.2.1 h1

theorem seed98 (r : Model) : Yes (asgn r) (seeds 98) := by
  suffices h : Yes (asgn r) 0x4000100000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 98 = 0x4000100000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq123 r) (by decide)
  have h1 := neg h (eq114 r) (by decide)
  exact h0.2.2.2.2.1 h1

theorem seed99 (r : Model) : Yes (asgn r) (seeds 99) := by
  suffices h : Yes (asgn r) 0x4000010000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 99 = 0x4000010000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq123 r) (by decide)
  have h1 := neg h (eq112 r) (by decide)
  exact h0.2.2.2.2.2.1 h1

theorem seed100 (r : Model) : Yes (asgn r) (seeds 100) := by
  suffices h : Yes (asgn r) 0x8000000000000000000000000000000000000000000400000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 100 = 0x8000000000000000000000000000000000000000000400000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq32 r) (by decide)
  have h1 := pos h (eq123 r) (by decide)
  exact h1 ⟨(fun x : q122 r => r.q.forward 0 3 10 h0 x.1 (swap r 3 10 x.2)),(fun x : q120 r => r.q.forward 0 3 9 h0 x.1 (swap r 3 9 x.2)),(fun x : q118 r => r.q.forward 0 3 8 h0 x.1 (swap r 3 8 x.2)),(fun x : q116 r => r.q.forward 0 3 7 h0 x.1 (swap r 3 7 x.2)),(fun x : q114 r => r.q.forward 0 3 6 h0 x.1 (swap r 3 6 x.2)),(fun x : q112 r => r.q.forward 0 3 5 h0 x.1 (swap r 3 5 x.2)),(fun x : q110 r => r.q.forward 0 3 4 h0 x.1 (swap r 3 4 x.2))⟩

theorem seed101 (r : Model) : Yes (asgn r) (seeds 101) := by
  suffices h : Yes (asgn r) 0x60000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 101 = 0x60000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq125 r) (by decide)
  have h1 := pos h (eq124 r) (by decide)
  exact h1 h0.2

theorem seed102 (r : Model) : Yes (asgn r) (seeds 102) := by
  suffices h : Yes (asgn r) 0x90000000000000000000000000000000000000000400000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 102 = 0x90000000000000000000000000000000000000000400000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq125 r) (by decide)
  have h1 := neg h (eq38 r) (by decide)
  have h2 := neg h (eq124 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed103 (r : Model) : Yes (asgn r) (seeds 103) := by
  suffices h : Yes (asgn r) 0x600000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 103 = 0x600000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq127 r) (by decide)
  have h1 := pos h (eq126 r) (by decide)
  exact h1 h0.2

theorem seed104 (r : Model) : Yes (asgn r) (seeds 104) := by
  suffices h : Yes (asgn r) 0x6000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 104 = 0x6000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq129 r) (by decide)
  have h1 := pos h (eq128 r) (by decide)
  exact h1 h0.2

theorem seed105 (r : Model) : Yes (asgn r) (seeds 105) := by
  suffices h : Yes (asgn r) 0x60000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 105 = 0x60000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq131 r) (by decide)
  have h1 := pos h (eq130 r) (by decide)
  exact h1 h0.2

theorem seed106 (r : Model) : Yes (asgn r) (seeds 106) := by
  suffices h : Yes (asgn r) 0x400000000000000000000000000000000008000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 106 = 0x400000000000000000000000000000000008000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq133 r) (by decide)
  have h1 := pos h (eq58 r) (by decide)
  exact h1 h0.1

theorem seed107 (r : Model) : Yes (asgn r) (seeds 107) := by
  suffices h : Yes (asgn r) 0x4000000000000000000000000000000002000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 107 = 0x4000000000000000000000000000000002000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq135 r) (by decide)
  have h1 := pos h (eq63 r) (by decide)
  exact h1 h0.1

theorem seed108 (r : Model) : Yes (asgn r) (seeds 108) := by
  suffices h : Yes (asgn r) 0x40000000000000000000000000000000800000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 108 = 0x40000000000000000000000000000000800000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq137 r) (by decide)
  have h1 := pos h (eq68 r) (by decide)
  exact h1 h0.1

theorem seed109 (r : Model) : Yes (asgn r) (seeds 109) := by
  suffices h : Yes (asgn r) 0x100000040000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 109 = 0x100000040000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq138 r) (by decide)
  have h1 := neg h (eq125 r) (by decide)
  exact h0.2.2.2.2.2.2 h1

theorem seed110 (r : Model) : Yes (asgn r) (seeds 110) := by
  suffices h : Yes (asgn r) 0x288888880000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 110 = 0x288888880000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq138 r) (by decide)
  have h1 := pos h (eq137 r) (by decide)
  have h2 := pos h (eq135 r) (by decide)
  have h3 := pos h (eq133 r) (by decide)
  have h4 := pos h (eq131 r) (by decide)
  have h5 := pos h (eq129 r) (by decide)
  have h6 := pos h (eq127 r) (by decide)
  have h7 := pos h (eq125 r) (by decide)
  exact h0 ⟨h1,h2,h3,h4,h5,h6,h7⟩

theorem seed111 (r : Model) : Yes (asgn r) (seeds 111) := by
  suffices h : Yes (asgn r) 0x200000000000000000000000000000000000000000000000000400000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 111 = 0x200000000000000000000000000000000000000000000000000400000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq32 r) (by decide)
  have h1 := pos h (eq138 r) (by decide)
  exact h1 ⟨(fun x : q137 r => r.q.back 0 3 10 h0 x.2 ⟨(swap r 0 10 x.1.2),x.1.1⟩),(fun x : q135 r => r.q.back 0 3 9 h0 x.2 ⟨(swap r 0 9 x.1.2),x.1.1⟩),(fun x : q133 r => r.q.back 0 3 8 h0 x.2 ⟨(swap r 0 8 x.1.2),x.1.1⟩),(fun x : q131 r => r.q.back 0 3 7 h0 x.2 ⟨(swap r 0 7 x.1.2),x.1.1⟩),(fun x : q129 r => r.q.back 0 3 6 h0 x.2 ⟨(swap r 0 6 x.1.2),x.1.1⟩),(fun x : q127 r => r.q.back 0 3 5 h0 x.2 ⟨(swap r 0 5 x.1.2),x.1.1⟩),(fun x : q125 r => r.q.back 0 3 4 h0 x.2 ⟨(swap r 0 4 x.1.2),x.1.1⟩)⟩

theorem seed112 (r : Model) : Yes (asgn r) (seeds 112) := by
  suffices h : Yes (asgn r) 0x180000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 112 = 0x180000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq37 r) (by decide)
  have h1 := pos h (eq36 r) (by decide)
  exact h1 ((r.q.sub 0 4 h0))

theorem seed113 (r : Model) : Yes (asgn r) (seeds 113) := by
  suffices h : Yes (asgn r) 0x400000000000000000000000000000000000000000000000100000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 113 = 0x400000000000000000000000000000000000000000000000100000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq37 r) (by decide)
  have h1 := neg h (eq139 r) (by decide)
  exact r.q.asymm 0 4 h0 h1

theorem seed114 (r : Model) : Yes (asgn r) (seeds 114) := by
  suffices h : Yes (asgn r) 0x9000000000000000000000000000000000000000000000000000000000000010000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 114 = 0x9000000000000000000000000000000000000000000000000000000000000010000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq142 r) (by decide)
  have h1 := neg h (eq11 r) (by decide)
  have h2 := neg h (eq141 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed115 (r : Model) : Yes (asgn r) (seeds 115) := by
  suffices h : Yes (asgn r) 0x90000000000000000000000000000000000000000000000000000000000000400000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 115 = 0x90000000000000000000000000000000000000000000000000000000000000400000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq144 r) (by decide)
  have h1 := neg h (eq14 r) (by decide)
  have h2 := neg h (eq143 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed116 (r : Model) : Yes (asgn r) (seeds 116) := by
  suffices h : Yes (asgn r) 0x900000000000000000000000000000000000000000000000000000000000010000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 116 = 0x900000000000000000000000000000000000000000000000000000000000010000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq146 r) (by decide)
  have h1 := neg h (eq17 r) (by decide)
  have h2 := neg h (eq145 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed117 (r : Model) : Yes (asgn r) (seeds 117) := by
  suffices h : Yes (asgn r) 0x9000000000000000000000000000000000000000000000000000000000000400000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 117 = 0x9000000000000000000000000000000000000000000000000000000000000400000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq148 r) (by decide)
  have h1 := neg h (eq20 r) (by decide)
  have h2 := neg h (eq147 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed118 (r : Model) : Yes (asgn r) (seeds 118) := by
  suffices h : Yes (asgn r) 0x90000000000000000000000000000000000000000000000000000000000010000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 118 = 0x90000000000000000000000000000000000000000000000000000000000010000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq150 r) (by decide)
  have h1 := neg h (eq23 r) (by decide)
  have h2 := neg h (eq149 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed119 (r : Model) : Yes (asgn r) (seeds 119) := by
  suffices h : Yes (asgn r) 0x900000000000000000000000000000000000000000000000000000000000400000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 119 = 0x900000000000000000000000000000000000000000000000000000000000400000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq152 r) (by decide)
  have h1 := neg h (eq26 r) (by decide)
  have h2 := neg h (eq151 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed120 (r : Model) : Yes (asgn r) (seeds 120) := by
  suffices h : Yes (asgn r) 0x1400000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 120 = 0x1400000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq153 r) (by decide)
  have h1 := neg h (eq152 r) (by decide)
  exact h0.1 h1

theorem seed121 (r : Model) : Yes (asgn r) (seeds 121) := by
  suffices h : Yes (asgn r) 0x1040000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 121 = 0x1040000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq153 r) (by decide)
  have h1 := neg h (eq150 r) (by decide)
  exact h0.2.1 h1

theorem seed122 (r : Model) : Yes (asgn r) (seeds 122) := by
  suffices h : Yes (asgn r) 0x1004000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 122 = 0x1004000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq153 r) (by decide)
  have h1 := neg h (eq148 r) (by decide)
  exact h0.2.2.1 h1

theorem seed123 (r : Model) : Yes (asgn r) (seeds 123) := by
  suffices h : Yes (asgn r) 0x1000400000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 123 = 0x1000400000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq153 r) (by decide)
  have h1 := neg h (eq146 r) (by decide)
  exact h0.2.2.2.1 h1

theorem seed124 (r : Model) : Yes (asgn r) (seeds 124) := by
  suffices h : Yes (asgn r) 0x1000040000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 124 = 0x1000040000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq153 r) (by decide)
  have h1 := neg h (eq144 r) (by decide)
  exact h0.2.2.2.2.1 h1

theorem seed125 (r : Model) : Yes (asgn r) (seeds 125) := by
  suffices h : Yes (asgn r) 0x1000004000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 125 = 0x1000004000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq153 r) (by decide)
  have h1 := neg h (eq142 r) (by decide)
  exact h0.2.2.2.2.2.1 h1

theorem seed126 (r : Model) : Yes (asgn r) (seeds 126) := by
  suffices h : Yes (asgn r) 0x2000000000000000000000000000000000000000000000000000000100000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 126 = 0x2000000000000000000000000000000000000000000000000000000100000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq37 r) (by decide)
  have h1 := pos h (eq153 r) (by decide)
  exact h1 ⟨(fun x : q152 r => r.q.forward 0 4 10 h0 x.1 (swap r 4 10 x.2)),(fun x : q150 r => r.q.forward 0 4 9 h0 x.1 (swap r 4 9 x.2)),(fun x : q148 r => r.q.forward 0 4 8 h0 x.1 (swap r 4 8 x.2)),(fun x : q146 r => r.q.forward 0 4 7 h0 x.1 (swap r 4 7 x.2)),(fun x : q144 r => r.q.forward 0 4 6 h0 x.1 (swap r 4 6 x.2)),(fun x : q142 r => r.q.forward 0 4 5 h0 x.1 (swap r 4 5 x.2)),(fun x : q140 r => r.q.forward 0 4 3 h0 x.1 x.2)⟩

theorem seed127 (r : Model) : Yes (asgn r) (seeds 127) := by
  suffices h : Yes (asgn r) 0x18000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 127 = 0x18000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq155 r) (by decide)
  have h1 := pos h (eq154 r) (by decide)
  exact h1 h0.2

theorem seed128 (r : Model) : Yes (asgn r) (seeds 128) := by
  suffices h : Yes (asgn r) 0x24000000000000000000000000000000000000000000000000000100000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 128 = 0x24000000000000000000000000000000000000000000000000000100000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq155 r) (by decide)
  have h1 := neg h (eq43 r) (by decide)
  have h2 := neg h (eq154 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed129 (r : Model) : Yes (asgn r) (seeds 129) := by
  suffices h : Yes (asgn r) 0x180000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 129 = 0x180000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq157 r) (by decide)
  have h1 := pos h (eq156 r) (by decide)
  exact h1 h0.2

theorem seed130 (r : Model) : Yes (asgn r) (seeds 130) := by
  suffices h : Yes (asgn r) 0x1000000000000000000000000000000000000000000000000020000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 130 = 0x1000000000000000000000000000000000000000000000000020000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq159 r) (by decide)
  have h1 := pos h (eq53 r) (by decide)
  exact h1 h0.1

theorem seed131 (r : Model) : Yes (asgn r) (seeds 131) := by
  suffices h : Yes (asgn r) 0x1800000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 131 = 0x1800000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq159 r) (by decide)
  have h1 := pos h (eq158 r) (by decide)
  exact h1 h0.2

theorem seed132 (r : Model) : Yes (asgn r) (seeds 132) := by
  suffices h : Yes (asgn r) 0x10000000000000000000000000000000000000000000000008000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 132 = 0x10000000000000000000000000000000000000000000000008000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq161 r) (by decide)
  have h1 := pos h (eq58 r) (by decide)
  exact h1 h0.1

theorem seed133 (r : Model) : Yes (asgn r) (seeds 133) := by
  suffices h : Yes (asgn r) 0x18000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 133 = 0x18000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq161 r) (by decide)
  have h1 := pos h (eq160 r) (by decide)
  exact h1 h0.2

theorem seed134 (r : Model) : Yes (asgn r) (seeds 134) := by
  suffices h : Yes (asgn r) 0x100000000000000000000000000000000000000000000002000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 134 = 0x100000000000000000000000000000000000000000000002000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq163 r) (by decide)
  have h1 := pos h (eq63 r) (by decide)
  exact h1 h0.1

theorem seed135 (r : Model) : Yes (asgn r) (seeds 135) := by
  suffices h : Yes (asgn r) 0x1000000000000000000000000000000000000000000000800000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 135 = 0x1000000000000000000000000000000000000000000000800000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq165 r) (by decide)
  have h1 := pos h (eq68 r) (by decide)
  exact h1 h0.1

theorem seed136 (r : Model) : Yes (asgn r) (seeds 136) := by
  suffices h : Yes (asgn r) 0x4000010000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 136 = 0x4000010000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq166 r) (by decide)
  have h1 := neg h (eq155 r) (by decide)
  exact h0.2.2.2.2.2 h1

theorem seed137 (r : Model) : Yes (asgn r) (seeds 137) := by
  suffices h : Yes (asgn r) 0xa222220000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 137 = 0xa222220000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq166 r) (by decide)
  have h1 := pos h (eq165 r) (by decide)
  have h2 := pos h (eq163 r) (by decide)
  have h3 := pos h (eq161 r) (by decide)
  have h4 := pos h (eq159 r) (by decide)
  have h5 := pos h (eq157 r) (by decide)
  have h6 := pos h (eq155 r) (by decide)
  exact h0 ⟨h1,h2,h3,h4,h5,h6⟩

theorem seed138 (r : Model) : Yes (asgn r) (seeds 138) := by
  suffices h : Yes (asgn r) 0x8000000000000000000000000000000000000000000000000000000000000100000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 138 = 0x8000000000000000000000000000000000000000000000000000000000000100000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq37 r) (by decide)
  have h1 := pos h (eq166 r) (by decide)
  exact h1 ⟨(fun x : q165 r => r.q.back 0 4 10 h0 x.2 ⟨(swap r 0 10 x.1.2),x.1.1⟩),(fun x : q163 r => r.q.back 0 4 9 h0 x.2 ⟨(swap r 0 9 x.1.2),x.1.1⟩),(fun x : q161 r => r.q.back 0 4 8 h0 x.2 ⟨(swap r 0 8 x.1.2),x.1.1⟩),(fun x : q159 r => r.q.back 0 4 7 h0 x.2 ⟨(swap r 0 7 x.1.2),x.1.1⟩),(fun x : q157 r => r.q.back 0 4 6 h0 x.2 ⟨(swap r 0 6 x.1.2),x.1.1⟩),(fun x : q155 r => r.q.back 0 4 5 h0 x.2 ⟨(swap r 0 5 x.1.2),x.1.1⟩)⟩

theorem seed139 (r : Model) : Yes (asgn r) (seeds 139) := by
  suffices h : Yes (asgn r) 0x60000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 139 = 0x60000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq42 r) (by decide)
  have h1 := pos h (eq41 r) (by decide)
  exact h1 ((r.q.sub 0 5 h0))

theorem seed140 (r : Model) : Yes (asgn r) (seeds 140) := by
  suffices h : Yes (asgn r) 0x10000000000000000000000000000000000000000000000000000000000040000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 140 = 0x10000000000000000000000000000000000000000000000000000000000040000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq42 r) (by decide)
  have h1 := neg h (eq167 r) (by decide)
  exact r.q.asymm 0 5 h0 h1

theorem seed141 (r : Model) : Yes (asgn r) (seeds 141) := by
  suffices h : Yes (asgn r) 0x240000000000000000000000000000000000000000000000000000000000000000000000000400000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 141 = 0x240000000000000000000000000000000000000000000000000000000000000000000000000400000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq171 r) (by decide)
  have h1 := neg h (eq14 r) (by decide)
  have h2 := neg h (eq170 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed142 (r : Model) : Yes (asgn r) (seeds 142) := by
  suffices h : Yes (asgn r) 0x2400000000000000000000000000000000000000000000000000000000000000000000000010000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 142 = 0x2400000000000000000000000000000000000000000000000000000000000000000000000010000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq173 r) (by decide)
  have h1 := neg h (eq17 r) (by decide)
  have h2 := neg h (eq172 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed143 (r : Model) : Yes (asgn r) (seeds 143) := by
  suffices h : Yes (asgn r) 0x24000000000000000000000000000000000000000000000000000000000000000000000000400000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 143 = 0x24000000000000000000000000000000000000000000000000000000000000000000000000400000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq175 r) (by decide)
  have h1 := neg h (eq20 r) (by decide)
  have h2 := neg h (eq174 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed144 (r : Model) : Yes (asgn r) (seeds 144) := by
  suffices h : Yes (asgn r) 0x180000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 144 = 0x180000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq177 r) (by decide)
  have h1 := pos h (eq176 r) (by decide)
  exact h1 h0.2

theorem seed145 (r : Model) : Yes (asgn r) (seeds 145) := by
  suffices h : Yes (asgn r) 0x240000000000000000000000000000000000000000000000000000000000000000000000010000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 145 = 0x240000000000000000000000000000000000000000000000000000000000000000000000010000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq177 r) (by decide)
  have h1 := neg h (eq23 r) (by decide)
  have h2 := neg h (eq176 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed146 (r : Model) : Yes (asgn r) (seeds 146) := by
  suffices h : Yes (asgn r) 0x2400000000000000000000000000000000000000000000000000000000000000000000000400000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 146 = 0x2400000000000000000000000000000000000000000000000000000000000000000000000400000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq179 r) (by decide)
  have h1 := neg h (eq26 r) (by decide)
  have h2 := neg h (eq178 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed147 (r : Model) : Yes (asgn r) (seeds 147) := by
  suffices h : Yes (asgn r) 0x5000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 147 = 0x5000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq180 r) (by decide)
  have h1 := neg h (eq179 r) (by decide)
  exact h0.1 h1

theorem seed148 (r : Model) : Yes (asgn r) (seeds 148) := by
  suffices h : Yes (asgn r) 0x4100000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 148 = 0x4100000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq180 r) (by decide)
  have h1 := neg h (eq177 r) (by decide)
  exact h0.2.1 h1

theorem seed149 (r : Model) : Yes (asgn r) (seeds 149) := by
  suffices h : Yes (asgn r) 0x4010000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 149 = 0x4010000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq180 r) (by decide)
  have h1 := neg h (eq175 r) (by decide)
  exact h0.2.2.1 h1

theorem seed150 (r : Model) : Yes (asgn r) (seeds 150) := by
  suffices h : Yes (asgn r) 0x4001000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 150 = 0x4001000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq180 r) (by decide)
  have h1 := neg h (eq173 r) (by decide)
  exact h0.2.2.2.1 h1

theorem seed151 (r : Model) : Yes (asgn r) (seeds 151) := by
  suffices h : Yes (asgn r) 0x4000100000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 151 = 0x4000100000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq180 r) (by decide)
  have h1 := neg h (eq171 r) (by decide)
  exact h0.2.2.2.2.1 h1

theorem seed152 (r : Model) : Yes (asgn r) (seeds 152) := by
  suffices h : Yes (asgn r) 0x8000000000000000000000000000000000000000000000000000000000000000040000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 152 = 0x8000000000000000000000000000000000000000000000000000000000000000040000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq42 r) (by decide)
  have h1 := pos h (eq180 r) (by decide)
  exact h1 ⟨(fun x : q179 r => r.q.forward 0 5 10 h0 x.1 (swap r 5 10 x.2)),(fun x : q177 r => r.q.forward 0 5 9 h0 x.1 (swap r 5 9 x.2)),(fun x : q175 r => r.q.forward 0 5 8 h0 x.1 (swap r 5 8 x.2)),(fun x : q173 r => r.q.forward 0 5 7 h0 x.1 (swap r 5 7 x.2)),(fun x : q171 r => r.q.forward 0 5 6 h0 x.1 (swap r 5 6 x.2)),(fun x : q169 r => r.q.forward 0 5 4 h0 x.1 x.2),(fun x : q168 r => r.q.forward 0 5 3 h0 x.1 x.2)⟩

theorem seed153 (r : Model) : Yes (asgn r) (seeds 153) := by
  suffices h : Yes (asgn r) 0x60000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 153 = 0x60000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq182 r) (by decide)
  have h1 := pos h (eq181 r) (by decide)
  exact h1 h0.2

theorem seed154 (r : Model) : Yes (asgn r) (seeds 154) := by
  suffices h : Yes (asgn r) 0x90000000000000000000000000000000000000000000000000000000000000040000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 154 = 0x90000000000000000000000000000000000000000000000000000000000000040000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq182 r) (by decide)
  have h1 := neg h (eq48 r) (by decide)
  have h2 := neg h (eq181 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed155 (r : Model) : Yes (asgn r) (seeds 155) := by
  suffices h : Yes (asgn r) 0x400000000000000000000000000000000000000000000000000000000000020000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 155 = 0x400000000000000000000000000000000000000000000000000000000000020000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq184 r) (by decide)
  have h1 := pos h (eq53 r) (by decide)
  exact h1 h0.1

theorem seed156 (r : Model) : Yes (asgn r) (seeds 156) := by
  suffices h : Yes (asgn r) 0x4000000000000000000000000000000000000000000000000000000000008000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 156 = 0x4000000000000000000000000000000000000000000000000000000000008000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq186 r) (by decide)
  have h1 := pos h (eq58 r) (by decide)
  exact h1 h0.1

theorem seed157 (r : Model) : Yes (asgn r) (seeds 157) := by
  suffices h : Yes (asgn r) 0x40000000000000000000000000000000000000000000000000000000002000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 157 = 0x40000000000000000000000000000000000000000000000000000000002000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq188 r) (by decide)
  have h1 := pos h (eq63 r) (by decide)
  exact h1 h0.1

theorem seed158 (r : Model) : Yes (asgn r) (seeds 158) := by
  suffices h : Yes (asgn r) 0x400000000000000000000000000000000000000000000000000000000800000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 158 = 0x400000000000000000000000000000000000000000000000000000000800000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq190 r) (by decide)
  have h1 := pos h (eq68 r) (by decide)
  exact h1 h0.1

theorem seed159 (r : Model) : Yes (asgn r) (seeds 159) := by
  suffices h : Yes (asgn r) 0x1000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 159 = 0x1000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq191 r) (by decide)
  have h1 := neg h (eq182 r) (by decide)
  exact h0.2.2.2.2 h1

theorem seed160 (r : Model) : Yes (asgn r) (seeds 160) := by
  suffices h : Yes (asgn r) 0x2888880000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 160 = 0x2888880000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq191 r) (by decide)
  have h1 := pos h (eq190 r) (by decide)
  have h2 := pos h (eq188 r) (by decide)
  have h3 := pos h (eq186 r) (by decide)
  have h4 := pos h (eq184 r) (by decide)
  have h5 := pos h (eq182 r) (by decide)
  exact h0 ⟨h1,h2,h3,h4,h5⟩

theorem seed161 (r : Model) : Yes (asgn r) (seeds 161) := by
  suffices h : Yes (asgn r) 0x2000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 161 = 0x2000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq42 r) (by decide)
  have h1 := pos h (eq191 r) (by decide)
  exact h1 ⟨(fun x : q190 r => r.q.back 0 5 10 h0 x.2 ⟨(swap r 0 10 x.1.2),x.1.1⟩),(fun x : q188 r => r.q.back 0 5 9 h0 x.2 ⟨(swap r 0 9 x.1.2),x.1.1⟩),(fun x : q186 r => r.q.back 0 5 8 h0 x.2 ⟨(swap r 0 8 x.1.2),x.1.1⟩),(fun x : q184 r => r.q.back 0 5 7 h0 x.2 ⟨(swap r 0 7 x.1.2),x.1.1⟩),(fun x : q182 r => r.q.back 0 5 6 h0 x.2 ⟨(swap r 0 6 x.1.2),x.1.1⟩)⟩

theorem seed162 (r : Model) : Yes (asgn r) (seeds 162) := by
  suffices h : Yes (asgn r) 0x18000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 162 = 0x18000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq47 r) (by decide)
  have h1 := pos h (eq46 r) (by decide)
  exact h1 ((r.q.sub 0 6 h0))

theorem seed163 (r : Model) : Yes (asgn r) (seeds 163) := by
  suffices h : Yes (asgn r) 0x4000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 163 = 0x4000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq47 r) (by decide)
  have h1 := neg h (eq192 r) (by decide)
  exact r.q.asymm 0 6 h0 h1

theorem seed164 (r : Model) : Yes (asgn r) (seeds 164) := by
  suffices h : Yes (asgn r) 0x90000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 164 = 0x90000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq197 r) (by decide)
  have h1 := neg h (eq17 r) (by decide)
  have h2 := neg h (eq196 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed165 (r : Model) : Yes (asgn r) (seeds 165) := by
  suffices h : Yes (asgn r) 0x900000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 165 = 0x900000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq199 r) (by decide)
  have h1 := neg h (eq20 r) (by decide)
  have h2 := neg h (eq198 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed166 (r : Model) : Yes (asgn r) (seeds 166) := by
  suffices h : Yes (asgn r) 0x9000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 166 = 0x9000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq201 r) (by decide)
  have h1 := neg h (eq23 r) (by decide)
  have h2 := neg h (eq200 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed167 (r : Model) : Yes (asgn r) (seeds 167) := by
  suffices h : Yes (asgn r) 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 167 = 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq203 r) (by decide)
  have h1 := pos h (eq26 r) (by decide)
  exact h1 h0.1

theorem seed168 (r : Model) : Yes (asgn r) (seeds 168) := by
  suffices h : Yes (asgn r) 0x90000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 168 = 0x90000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq203 r) (by decide)
  have h1 := neg h (eq26 r) (by decide)
  have h2 := neg h (eq202 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed169 (r : Model) : Yes (asgn r) (seeds 169) := by
  suffices h : Yes (asgn r) 0x140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 169 = 0x140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq204 r) (by decide)
  have h1 := neg h (eq203 r) (by decide)
  exact h0.1 h1

theorem seed170 (r : Model) : Yes (asgn r) (seeds 170) := by
  suffices h : Yes (asgn r) 0x104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 170 = 0x104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq204 r) (by decide)
  have h1 := neg h (eq201 r) (by decide)
  exact h0.2.1 h1

theorem seed171 (r : Model) : Yes (asgn r) (seeds 171) := by
  suffices h : Yes (asgn r) 0x100400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 171 = 0x100400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq204 r) (by decide)
  have h1 := neg h (eq199 r) (by decide)
  exact h0.2.2.1 h1

theorem seed172 (r : Model) : Yes (asgn r) (seeds 172) := by
  suffices h : Yes (asgn r) 0x100040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 172 = 0x100040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq204 r) (by decide)
  have h1 := neg h (eq197 r) (by decide)
  exact h0.2.2.2.1 h1

theorem seed173 (r : Model) : Yes (asgn r) (seeds 173) := by
  suffices h : Yes (asgn r) 0x200000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 173 = 0x200000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq47 r) (by decide)
  have h1 := pos h (eq204 r) (by decide)
  exact h1 ⟨(fun x : q203 r => r.q.forward 0 6 10 h0 x.1 (swap r 6 10 x.2)),(fun x : q201 r => r.q.forward 0 6 9 h0 x.1 (swap r 6 9 x.2)),(fun x : q199 r => r.q.forward 0 6 8 h0 x.1 (swap r 6 8 x.2)),(fun x : q197 r => r.q.forward 0 6 7 h0 x.1 (swap r 6 7 x.2)),(fun x : q195 r => r.q.forward 0 6 5 h0 x.1 x.2),(fun x : q194 r => r.q.forward 0 6 4 h0 x.1 x.2),(fun x : q193 r => r.q.forward 0 6 3 h0 x.1 x.2)⟩

theorem seed174 (r : Model) : Yes (asgn r) (seeds 174) := by
  suffices h : Yes (asgn r) 0x2400000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 174 = 0x2400000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq206 r) (by decide)
  have h1 := neg h (eq53 r) (by decide)
  have h2 := neg h (eq205 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed175 (r : Model) : Yes (asgn r) (seeds 175) := by
  suffices h : Yes (asgn r) 0x101000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 175 = 0x101000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq213 r) (by decide)
  have h1 := neg h (eq206 r) (by decide)
  exact h0.2.2.2 h1

theorem seed176 (r : Model) : Yes (asgn r) (seeds 176) := by
  suffices h : Yes (asgn r) 0x200000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 176 = 0x200000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq47 r) (by decide)
  have h1 := pos h (eq213 r) (by decide)
  exact h1 ⟨(fun x : q212 r => r.q.back 0 6 10 h0 x.2 ⟨(swap r 0 10 x.1.2),x.1.1⟩),(fun x : q210 r => r.q.back 0 6 9 h0 x.2 ⟨(swap r 0 9 x.1.2),x.1.1⟩),(fun x : q208 r => r.q.back 0 6 8 h0 x.2 ⟨(swap r 0 8 x.1.2),x.1.1⟩),(fun x : q206 r => r.q.back 0 6 7 h0 x.2 ⟨(swap r 0 7 x.1.2),x.1.1⟩)⟩

theorem seed177 (r : Model) : Yes (asgn r) (seeds 177) := by
  suffices h : Yes (asgn r) 0x6000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 177 = 0x6000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq52 r) (by decide)
  have h1 := pos h (eq51 r) (by decide)
  exact h1 ((r.q.sub 0 7 h0))

theorem seed178 (r : Model) : Yes (asgn r) (seeds 178) := by
  suffices h : Yes (asgn r) 0x400000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 178 = 0x400000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq52 r) (by decide)
  have h1 := neg h (eq214 r) (by decide)
  exact r.q.asymm 0 7 h0 h1

theorem seed179 (r : Model) : Yes (asgn r) (seeds 179) := by
  suffices h : Yes (asgn r) 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 179 = 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq215 r) (by decide)
  have h1 := pos h (eq5 r) (by decide)
  exact h1 h0.1

end ElevenTriSAT
