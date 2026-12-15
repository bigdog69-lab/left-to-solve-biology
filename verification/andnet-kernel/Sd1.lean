import Table
namespace NineSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
theorem seed180 (r : Model) : Yes (asgn r) (seeds 180) := by
  suffices h : Yes (asgn r) 0x5000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 180 = 0x5000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq183 r) (by decide)
  have h1 := neg h (eq182 r) (by decide)
  exact h0.1 h1

theorem seed181 (r : Model) : Yes (asgn r) (seeds 181) := by
  suffices h : Yes (asgn r) 0x4000000000000000000000000000000000000000000000000000000000000000000000000000200 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 181 = 0x4000000000000000000000000000000000000000000000000000000000000000000000000000200 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq183 r) (by decide)
  have h1 := pos h (eq6 r) (by decide)
  exact h1 h0.2

theorem seed182 (r : Model) : Yes (asgn r) (seeds 182) := by
  suffices h : Yes (asgn r) 0xa000000000000000000000000000000000000000000000000000000000000000000000000000100 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 182 = 0xa000000000000000000000000000000000000000000000000000000000000000000000000000100 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq183 r) (by decide)
  have h1 := pos h (eq182 r) (by decide)
  have h2 := neg h (eq6 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed183 (r : Model) : Yes (asgn r) (seeds 183) := by
  suffices h : Yes (asgn r) 0x24000000000000000000000000000000000000000000000000000000000000000000000000000040 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 183 = 0x24000000000000000000000000000000000000000000000000000000000000000000000000000040 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq184 r) (by decide)
  have h1 := neg h (eq5 r) (by decide)
  have h2 := neg h (eq183 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed184 (r : Model) : Yes (asgn r) (seeds 184) := by
  suffices h : Yes (asgn r) 0x140000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 184 = 0x140000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq186 r) (by decide)
  have h1 := neg h (eq185 r) (by decide)
  exact h0.1 h1

theorem seed185 (r : Model) : Yes (asgn r) (seeds 185) := by
  suffices h : Yes (asgn r) 0x100000000000000000000000000000000000000000000000000000000000000000000000000008000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 185 = 0x100000000000000000000000000000000000000000000000000000000000000000000000000008000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq186 r) (by decide)
  have h1 := pos h (eq9 r) (by decide)
  exact h1 h0.2

theorem seed186 (r : Model) : Yes (asgn r) (seeds 186) := by
  suffices h : Yes (asgn r) 0x280000000000000000000000000000000000000000000000000000000000000000000000000004000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 186 = 0x280000000000000000000000000000000000000000000000000000000000000000000000000004000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq186 r) (by decide)
  have h1 := pos h (eq185 r) (by decide)
  have h2 := neg h (eq9 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed187 (r : Model) : Yes (asgn r) (seeds 187) := by
  suffices h : Yes (asgn r) 0x400000000000000000000000000000000000000000000000000000000000000000000000000002000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 187 = 0x400000000000000000000000000000000000000000000000000000000000000000000000000002000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq187 r) (by decide)
  have h1 := pos h (eq8 r) (by decide)
  exact h1 h0.1

theorem seed188 (r : Model) : Yes (asgn r) (seeds 188) := by
  suffices h : Yes (asgn r) 0x900000000000000000000000000000000000000000000000000000000000000000000000000001000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 188 = 0x900000000000000000000000000000000000000000000000000000000000000000000000000001000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq187 r) (by decide)
  have h1 := neg h (eq8 r) (by decide)
  have h2 := neg h (eq186 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed189 (r : Model) : Yes (asgn r) (seeds 189) := by
  suffices h : Yes (asgn r) 0x5000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 189 = 0x5000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq189 r) (by decide)
  have h1 := neg h (eq188 r) (by decide)
  exact h0.1 h1

theorem seed190 (r : Model) : Yes (asgn r) (seeds 190) := by
  suffices h : Yes (asgn r) 0x4000000000000000000000000000000000000000000000000000000000000000000000000000200000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 190 = 0x4000000000000000000000000000000000000000000000000000000000000000000000000000200000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq189 r) (by decide)
  have h1 := pos h (eq12 r) (by decide)
  exact h1 h0.2

theorem seed191 (r : Model) : Yes (asgn r) (seeds 191) := by
  suffices h : Yes (asgn r) 0xa000000000000000000000000000000000000000000000000000000000000000000000000000100000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 191 = 0xa000000000000000000000000000000000000000000000000000000000000000000000000000100000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq189 r) (by decide)
  have h1 := pos h (eq188 r) (by decide)
  have h2 := neg h (eq12 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed192 (r : Model) : Yes (asgn r) (seeds 192) := by
  suffices h : Yes (asgn r) 0x24000000000000000000000000000000000000000000000000000000000000000000000000000040000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 192 = 0x24000000000000000000000000000000000000000000000000000000000000000000000000000040000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq190 r) (by decide)
  have h1 := neg h (eq11 r) (by decide)
  have h2 := neg h (eq189 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed193 (r : Model) : Yes (asgn r) (seeds 193) := by
  suffices h : Yes (asgn r) 0x140000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 193 = 0x140000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq192 r) (by decide)
  have h1 := neg h (eq191 r) (by decide)
  exact h0.1 h1

theorem seed194 (r : Model) : Yes (asgn r) (seeds 194) := by
  suffices h : Yes (asgn r) 0x100000000000000000000000000000000000000000000000000000000000000000000000000008000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 194 = 0x100000000000000000000000000000000000000000000000000000000000000000000000000008000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq192 r) (by decide)
  have h1 := pos h (eq15 r) (by decide)
  exact h1 h0.2

theorem seed195 (r : Model) : Yes (asgn r) (seeds 195) := by
  suffices h : Yes (asgn r) 0x280000000000000000000000000000000000000000000000000000000000000000000000000004000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 195 = 0x280000000000000000000000000000000000000000000000000000000000000000000000000004000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq192 r) (by decide)
  have h1 := pos h (eq191 r) (by decide)
  have h2 := neg h (eq15 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed196 (r : Model) : Yes (asgn r) (seeds 196) := by
  suffices h : Yes (asgn r) 0x900000000000000000000000000000000000000000000000000000000000000000000000000001000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 196 = 0x900000000000000000000000000000000000000000000000000000000000000000000000000001000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq193 r) (by decide)
  have h1 := neg h (eq14 r) (by decide)
  have h2 := neg h (eq192 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed197 (r : Model) : Yes (asgn r) (seeds 197) := by
  suffices h : Yes (asgn r) 0x5000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 197 = 0x5000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq195 r) (by decide)
  have h1 := neg h (eq194 r) (by decide)
  exact h0.1 h1

theorem seed198 (r : Model) : Yes (asgn r) (seeds 198) := by
  suffices h : Yes (asgn r) 0x4000000000000000000000000000000000000000000000000000000000000000000000000000200000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 198 = 0x4000000000000000000000000000000000000000000000000000000000000000000000000000200000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq195 r) (by decide)
  have h1 := pos h (eq18 r) (by decide)
  exact h1 h0.2

theorem seed199 (r : Model) : Yes (asgn r) (seeds 199) := by
  suffices h : Yes (asgn r) 0xa000000000000000000000000000000000000000000000000000000000000000000000000000100000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 199 = 0xa000000000000000000000000000000000000000000000000000000000000000000000000000100000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq195 r) (by decide)
  have h1 := pos h (eq194 r) (by decide)
  have h2 := neg h (eq18 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed200 (r : Model) : Yes (asgn r) (seeds 200) := by
  suffices h : Yes (asgn r) 0x24000000000000000000000000000000000000000000000000000000000000000000000000000040000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 200 = 0x24000000000000000000000000000000000000000000000000000000000000000000000000000040000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq196 r) (by decide)
  have h1 := neg h (eq17 r) (by decide)
  have h2 := neg h (eq195 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed201 (r : Model) : Yes (asgn r) (seeds 201) := by
  suffices h : Yes (asgn r) 0x140000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 201 = 0x140000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq198 r) (by decide)
  have h1 := neg h (eq197 r) (by decide)
  exact h0.1 h1

theorem seed202 (r : Model) : Yes (asgn r) (seeds 202) := by
  suffices h : Yes (asgn r) 0x100000000000000000000000000000000000000000000000000000000000000000000000000008000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 202 = 0x100000000000000000000000000000000000000000000000000000000000000000000000000008000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq198 r) (by decide)
  have h1 := pos h (eq21 r) (by decide)
  exact h1 h0.2

theorem seed203 (r : Model) : Yes (asgn r) (seeds 203) := by
  suffices h : Yes (asgn r) 0x280000000000000000000000000000000000000000000000000000000000000000000000000004000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 203 = 0x280000000000000000000000000000000000000000000000000000000000000000000000000004000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq198 r) (by decide)
  have h1 := pos h (eq197 r) (by decide)
  have h2 := neg h (eq21 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed204 (r : Model) : Yes (asgn r) (seeds 204) := by
  suffices h : Yes (asgn r) 0x900000000000000000000000000000000000000000000000000000000000000000000000000001000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 204 = 0x900000000000000000000000000000000000000000000000000000000000000000000000000001000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq199 r) (by decide)
  have h1 := neg h (eq20 r) (by decide)
  have h2 := neg h (eq198 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed205 (r : Model) : Yes (asgn r) (seeds 205) := by
  suffices h : Yes (asgn r) 0x1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 205 = 0x1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq200 r) (by decide)
  have h1 := neg h (eq199 r) (by decide)
  exact h0.1 h1

theorem seed206 (r : Model) : Yes (asgn r) (seeds 206) := by
  suffices h : Yes (asgn r) 0x1010000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 206 = 0x1010000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq200 r) (by decide)
  have h1 := neg h (eq196 r) (by decide)
  exact h0.2.1 h1

theorem seed207 (r : Model) : Yes (asgn r) (seeds 207) := by
  suffices h : Yes (asgn r) 0x1000400000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 207 = 0x1000400000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq200 r) (by decide)
  have h1 := neg h (eq193 r) (by decide)
  exact h0.2.2.1 h1

theorem seed208 (r : Model) : Yes (asgn r) (seeds 208) := by
  suffices h : Yes (asgn r) 0x1000010000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 208 = 0x1000010000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq200 r) (by decide)
  have h1 := neg h (eq190 r) (by decide)
  exact h0.2.2.2.1 h1

theorem seed209 (r : Model) : Yes (asgn r) (seeds 209) := by
  suffices h : Yes (asgn r) 0x1000000400000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 209 = 0x1000000400000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq200 r) (by decide)
  have h1 := neg h (eq187 r) (by decide)
  exact h0.2.2.2.2.1 h1

theorem seed210 (r : Model) : Yes (asgn r) (seeds 210) := by
  suffices h : Yes (asgn r) 0x1000000010000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 210 = 0x1000000010000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq200 r) (by decide)
  have h1 := neg h (eq184 r) (by decide)
  exact h0.2.2.2.2.2 h1

theorem seed211 (r : Model) : Yes (asgn r) (seeds 211) := by
  suffices h : Yes (asgn r) 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000010 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 211 = 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000010 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq4 r) (by decide)
  have h1 := pos h (eq200 r) (by decide)
  exact h1 ⟨(fun x : q199 r => r.q.back 1 0 8 h0 x.1 ⟨(swap r 1 8 x.2.2),x.2.1⟩),(fun x : q196 r => r.q.back 1 0 7 h0 x.1 ⟨(swap r 1 7 x.2.2),x.2.1⟩),(fun x : q193 r => r.q.back 1 0 6 h0 x.1 ⟨(swap r 1 6 x.2.2),x.2.1⟩),(fun x : q190 r => r.q.back 1 0 5 h0 x.1 ⟨(swap r 1 5 x.2.2),x.2.1⟩),(fun x : q187 r => r.q.back 1 0 4 h0 x.1 ⟨(swap r 1 4 x.2.2),x.2.1⟩),(fun x : q184 r => r.q.back 1 0 3 h0 x.1 ⟨(swap r 1 3 x.2.2),x.2.1⟩)⟩

theorem seed212 (r : Model) : Yes (asgn r) (seeds 212) := by
  suffices h : Yes (asgn r) 0x44000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 212 = 0x44000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq201 r) (by decide)
  have h1 := neg h (eq203 r) (by decide)
  exact r.q.asymm 1 2 h0 h1

theorem seed213 (r : Model) : Yes (asgn r) (seeds 213) := by
  suffices h : Yes (asgn r) 0x200000000000000000000000000000000000000000000000000000000000004000000000000000100000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 213 = 0x200000000000000000000000000000000000000000000000000000000000004000000000000000100000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq204 r) (by decide)
  have h1 := neg h (eq24 r) (by decide)
  have h2 := neg h (eq58 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed214 (r : Model) : Yes (asgn r) (seeds 214) := by
  suffices h : Yes (asgn r) 0x800000000000000000000000000000000000000000000000000000000000040000000000000010000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 214 = 0x800000000000000000000000000000000000000000000000000000000000040000000000000010000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq205 r) (by decide)
  have h1 := neg h (eq29 r) (by decide)
  have h2 := neg h (eq60 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed215 (r : Model) : Yes (asgn r) (seeds 215) := by
  suffices h : Yes (asgn r) 0x2000000000000000000000000000000000000000000000000000000000000400000000000004000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 215 = 0x2000000000000000000000000000000000000000000000000000000000000400000000000004000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq206 r) (by decide)
  have h1 := neg h (eq34 r) (by decide)
  have h2 := neg h (eq62 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed216 (r : Model) : Yes (asgn r) (seeds 216) := by
  suffices h : Yes (asgn r) 0x8000000000000000000000000000000000000000000000000000000000004000000000001000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 216 = 0x8000000000000000000000000000000000000000000000000000000000004000000000001000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq207 r) (by decide)
  have h1 := neg h (eq39 r) (by decide)
  have h2 := neg h (eq64 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed217 (r : Model) : Yes (asgn r) (seeds 217) := by
  suffices h : Yes (asgn r) 0x20000000000000000000000000000000000000000000000000000000000040000000000400000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 217 = 0x20000000000000000000000000000000000000000000000000000000000040000000000400000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq208 r) (by decide)
  have h1 := neg h (eq44 r) (by decide)
  have h2 := neg h (eq66 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed218 (r : Model) : Yes (asgn r) (seeds 218) := by
  suffices h : Yes (asgn r) 0x80000000000000000000000000000000000000000000000000000000000400000000100000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 218 = 0x80000000000000000000000000000000000000000000000000000000000400000000100000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq209 r) (by decide)
  have h1 := neg h (eq49 r) (by decide)
  have h2 := neg h (eq68 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed219 (r : Model) : Yes (asgn r) (seeds 219) := by
  suffices h : Yes (asgn r) 0x140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 219 = 0x140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq210 r) (by decide)
  have h1 := neg h (eq209 r) (by decide)
  exact h0.1 h1

theorem seed220 (r : Model) : Yes (asgn r) (seeds 220) := by
  suffices h : Yes (asgn r) 0x110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 220 = 0x110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq210 r) (by decide)
  have h1 := neg h (eq208 r) (by decide)
  exact h0.2.1 h1

theorem seed221 (r : Model) : Yes (asgn r) (seeds 221) := by
  suffices h : Yes (asgn r) 0x104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 221 = 0x104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq210 r) (by decide)
  have h1 := neg h (eq207 r) (by decide)
  exact h0.2.2.1 h1

theorem seed222 (r : Model) : Yes (asgn r) (seeds 222) := by
  suffices h : Yes (asgn r) 0x101000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 222 = 0x101000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq210 r) (by decide)
  have h1 := neg h (eq206 r) (by decide)
  exact h0.2.2.2.1 h1

theorem seed223 (r : Model) : Yes (asgn r) (seeds 223) := by
  suffices h : Yes (asgn r) 0x100400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 223 = 0x100400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq210 r) (by decide)
  have h1 := neg h (eq205 r) (by decide)
  exact h0.2.2.2.2.1 h1

theorem seed224 (r : Model) : Yes (asgn r) (seeds 224) := by
  suffices h : Yes (asgn r) 0x100100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 224 = 0x100100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq210 r) (by decide)
  have h1 := neg h (eq204 r) (by decide)
  exact h0.2.2.2.2.2 h1

theorem seed225 (r : Model) : Yes (asgn r) (seeds 225) := by
  suffices h : Yes (asgn r) 0x200004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 225 = 0x200004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq201 r) (by decide)
  have h1 := pos h (eq210 r) (by decide)
  exact h1 ⟨(fun x : q209 r => r.q.forward 1 2 8 h0 x.1 (swap r 2 8 x.2)),(fun x : q208 r => r.q.forward 1 2 7 h0 x.1 (swap r 2 7 x.2)),(fun x : q207 r => r.q.forward 1 2 6 h0 x.1 (swap r 2 6 x.2)),(fun x : q206 r => r.q.forward 1 2 5 h0 x.1 (swap r 2 5 x.2)),(fun x : q205 r => r.q.forward 1 2 4 h0 x.1 (swap r 2 4 x.2)),(fun x : q204 r => r.q.forward 1 2 3 h0 x.1 (swap r 2 3 x.2))⟩

theorem seed226 (r : Model) : Yes (asgn r) (seeds 226) := by
  suffices h : Yes (asgn r) 0x800000000000100000000000000000000000000000000000000000000040000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 226 = 0x800000000000100000000000000000000000000000000000000000000040000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq212 r) (by decide)
  have h1 := neg h (eq73 r) (by decide)
  have h2 := neg h (eq186 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed227 (r : Model) : Yes (asgn r) (seeds 227) := by
  suffices h : Yes (asgn r) 0x2000000000004000000000000000000000000000000000000000000000400000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 227 = 0x2000000000004000000000000000000000000000000000000000000000400000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq213 r) (by decide)
  have h1 := neg h (eq75 r) (by decide)
  have h2 := neg h (eq189 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed228 (r : Model) : Yes (asgn r) (seeds 228) := by
  suffices h : Yes (asgn r) 0x8000000000100000000000000000000000000000000000000000000004000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 228 = 0x8000000000100000000000000000000000000000000000000000000004000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq214 r) (by decide)
  have h1 := neg h (eq77 r) (by decide)
  have h2 := neg h (eq192 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed229 (r : Model) : Yes (asgn r) (seeds 229) := by
  suffices h : Yes (asgn r) 0x20000000004000000000000000000000000000000000000000000000040000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 229 = 0x20000000004000000000000000000000000000000000000000000000040000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq215 r) (by decide)
  have h1 := neg h (eq79 r) (by decide)
  have h2 := neg h (eq195 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed230 (r : Model) : Yes (asgn r) (seeds 230) := by
  suffices h : Yes (asgn r) 0x80000000100000000000000000000000000000000000000000000000400000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 230 = 0x80000000100000000000000000000000000000000000000000000000400000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq216 r) (by decide)
  have h1 := neg h (eq81 r) (by decide)
  have h2 := neg h (eq198 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed231 (r : Model) : Yes (asgn r) (seeds 231) := by
  suffices h : Yes (asgn r) 0x140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 231 = 0x140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq217 r) (by decide)
  have h1 := neg h (eq216 r) (by decide)
  exact h0.1 h1

theorem seed232 (r : Model) : Yes (asgn r) (seeds 232) := by
  suffices h : Yes (asgn r) 0x110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 232 = 0x110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq217 r) (by decide)
  have h1 := neg h (eq215 r) (by decide)
  exact h0.2.1 h1

theorem seed233 (r : Model) : Yes (asgn r) (seeds 233) := by
  suffices h : Yes (asgn r) 0x104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 233 = 0x104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq217 r) (by decide)
  have h1 := neg h (eq214 r) (by decide)
  exact h0.2.2.1 h1

theorem seed234 (r : Model) : Yes (asgn r) (seeds 234) := by
  suffices h : Yes (asgn r) 0x101000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 234 = 0x101000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq217 r) (by decide)
  have h1 := neg h (eq213 r) (by decide)
  exact h0.2.2.2.1 h1

theorem seed235 (r : Model) : Yes (asgn r) (seeds 235) := by
  suffices h : Yes (asgn r) 0x100400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 235 = 0x100400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq217 r) (by decide)
  have h1 := neg h (eq212 r) (by decide)
  exact h0.2.2.2.2.1 h1

theorem seed236 (r : Model) : Yes (asgn r) (seeds 236) := by
  suffices h : Yes (asgn r) 0x200000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 236 = 0x200000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq201 r) (by decide)
  have h1 := pos h (eq217 r) (by decide)
  exact h1 ⟨(fun x : q216 r => r.q.back 1 2 8 h0 x.1 ⟨(swap r 1 8 x.2.2),x.2.1⟩),(fun x : q215 r => r.q.back 1 2 7 h0 x.1 ⟨(swap r 1 7 x.2.2),x.2.1⟩),(fun x : q214 r => r.q.back 1 2 6 h0 x.1 ⟨(swap r 1 6 x.2.2),x.2.1⟩),(fun x : q213 r => r.q.back 1 2 5 h0 x.1 ⟨(swap r 1 5 x.2.2),x.2.1⟩),(fun x : q212 r => r.q.back 1 2 4 h0 x.1 ⟨(swap r 1 4 x.2.2),x.2.1⟩),(fun x : q211 r => r.q.back 1 2 3 h0 x.1 ⟨(swap r 1 3 x.2.2),x.2.1⟩)⟩

theorem seed237 (r : Model) : Yes (asgn r) (seeds 237) := by
  suffices h : Yes (asgn r) 0x1000000000000000000000000000000000000000000000000000000000000000000000000000200 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 237 = 0x1000000000000000000000000000000000000000000000000000000000000000000000000000200 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq182 r) (by decide)
  have h1 := pos h (eq6 r) (by decide)
  exact h1 ((r.q.sub 1 3 h0))

theorem seed238 (r : Model) : Yes (asgn r) (seeds 238) := by
  suffices h : Yes (asgn r) 0x400000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 238 = 0x400000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq182 r) (by decide)
  have h1 := neg h (eq218 r) (by decide)
  exact r.q.asymm 1 3 h0 h1

theorem seed239 (r : Model) : Yes (asgn r) (seeds 239) := by
  suffices h : Yes (asgn r) 0x2000000000000000000000000000000000000000000000000000000040000000000000000000000000010000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 239 = 0x2000000000000000000000000000000000000000000000000000000040000000000000000000000000010000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq219 r) (by decide)
  have h1 := neg h (eq29 r) (by decide)
  have h2 := neg h (eq85 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed240 (r : Model) : Yes (asgn r) (seeds 240) := by
  suffices h : Yes (asgn r) 0x8000000000000000000000000000000000000000000000000000000100000000000000000000000004000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 240 = 0x8000000000000000000000000000000000000000000000000000000100000000000000000000000004000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq220 r) (by decide)
  have h1 := neg h (eq34 r) (by decide)
  have h2 := neg h (eq87 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed241 (r : Model) : Yes (asgn r) (seeds 241) := by
  suffices h : Yes (asgn r) 0x20000000000000000000000000000000000000000000000000000000400000000000000000000001000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 241 = 0x20000000000000000000000000000000000000000000000000000000400000000000000000000001000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq221 r) (by decide)
  have h1 := neg h (eq39 r) (by decide)
  have h2 := neg h (eq89 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed242 (r : Model) : Yes (asgn r) (seeds 242) := by
  suffices h : Yes (asgn r) 0x80000000000000000000000000000000000000000000000000000001000000000000000000000400000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 242 = 0x80000000000000000000000000000000000000000000000000000001000000000000000000000400000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq222 r) (by decide)
  have h1 := neg h (eq44 r) (by decide)
  have h2 := neg h (eq91 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed243 (r : Model) : Yes (asgn r) (seeds 243) := by
  suffices h : Yes (asgn r) 0x200000000000000000000000000000000000000000000000000000004000000000000000000100000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 243 = 0x200000000000000000000000000000000000000000000000000000004000000000000000000100000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq223 r) (by decide)
  have h1 := neg h (eq49 r) (by decide)
  have h2 := neg h (eq93 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed244 (r : Model) : Yes (asgn r) (seeds 244) := by
  suffices h : Yes (asgn r) 0x500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 244 = 0x500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq224 r) (by decide)
  have h1 := neg h (eq223 r) (by decide)
  exact h0.1 h1

theorem seed245 (r : Model) : Yes (asgn r) (seeds 245) := by
  suffices h : Yes (asgn r) 0x440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 245 = 0x440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq224 r) (by decide)
  have h1 := neg h (eq222 r) (by decide)
  exact h0.2.1 h1

theorem seed246 (r : Model) : Yes (asgn r) (seeds 246) := by
  suffices h : Yes (asgn r) 0x410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 246 = 0x410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq224 r) (by decide)
  have h1 := neg h (eq221 r) (by decide)
  exact h0.2.2.1 h1

theorem seed247 (r : Model) : Yes (asgn r) (seeds 247) := by
  suffices h : Yes (asgn r) 0x404000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 247 = 0x404000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq224 r) (by decide)
  have h1 := neg h (eq220 r) (by decide)
  exact h0.2.2.2.1 h1

theorem seed248 (r : Model) : Yes (asgn r) (seeds 248) := by
  suffices h : Yes (asgn r) 0x401000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 248 = 0x401000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq224 r) (by decide)
  have h1 := neg h (eq219 r) (by decide)
  exact h0.2.2.2.2 h1

theorem seed249 (r : Model) : Yes (asgn r) (seeds 249) := by
  suffices h : Yes (asgn r) 0x800000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 249 = 0x800000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq182 r) (by decide)
  have h1 := pos h (eq224 r) (by decide)
  exact h1 ⟨(fun x : q223 r => r.q.forward 1 3 8 h0 x.1 (swap r 3 8 x.2)),(fun x : q222 r => r.q.forward 1 3 7 h0 x.1 (swap r 3 7 x.2)),(fun x : q221 r => r.q.forward 1 3 6 h0 x.1 (swap r 3 6 x.2)),(fun x : q220 r => r.q.forward 1 3 5 h0 x.1 (swap r 3 5 x.2)),(fun x : q219 r => r.q.forward 1 3 4 h0 x.1 (swap r 3 4 x.2))⟩

theorem seed250 (r : Model) : Yes (asgn r) (seeds 250) := by
  suffices h : Yes (asgn r) 0x40000000000000000000000000000000000000000000000000000000000000000000000000008000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 250 = 0x40000000000000000000000000000000000000000000000000000000000000000000000000008000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq185 r) (by decide)
  have h1 := pos h (eq9 r) (by decide)
  exact h1 ((r.q.sub 1 4 h0))

theorem seed251 (r : Model) : Yes (asgn r) (seeds 251) := by
  suffices h : Yes (asgn r) 0x1000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 251 = 0x1000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq185 r) (by decide)
  have h1 := neg h (eq231 r) (by decide)
  exact r.q.asymm 1 4 h0 h1

theorem seed252 (r : Model) : Yes (asgn r) (seeds 252) := by
  suffices h : Yes (asgn r) 0x8000000000000000000000000000000000000000000000000000000000040000000000000000000000000000100000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 252 = 0x8000000000000000000000000000000000000000000000000000000000040000000000000000000000000000100000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq232 r) (by decide)
  have h1 := neg h (eq24 r) (by decide)
  have h2 := neg h (eq85 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed253 (r : Model) : Yes (asgn r) (seeds 253) := by
  suffices h : Yes (asgn r) 0x20000000000000000000000000000000000000000000000000000040000000000000000000000000000004000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 253 = 0x20000000000000000000000000000000000000000000000000000040000000000000000000000000000004000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq233 r) (by decide)
  have h1 := neg h (eq34 r) (by decide)
  have h2 := neg h (eq109 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed254 (r : Model) : Yes (asgn r) (seeds 254) := by
  suffices h : Yes (asgn r) 0x80000000000000000000000000000000000000000000000000000100000000000000000000000000001000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 254 = 0x80000000000000000000000000000000000000000000000000000100000000000000000000000000001000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq234 r) (by decide)
  have h1 := neg h (eq39 r) (by decide)
  have h2 := neg h (eq111 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed255 (r : Model) : Yes (asgn r) (seeds 255) := by
  suffices h : Yes (asgn r) 0x200000000000000000000000000000000000000000000000000001000000000000000000000000000400000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 255 = 0x200000000000000000000000000000000000000000000000000001000000000000000000000000000400000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq235 r) (by decide)
  have h1 := neg h (eq44 r) (by decide)
  have h2 := neg h (eq113 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed256 (r : Model) : Yes (asgn r) (seeds 256) := by
  suffices h : Yes (asgn r) 0x800000000000000000000000000000000000000000000000000010000000000000000000000000100000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 256 = 0x800000000000000000000000000000000000000000000000000010000000000000000000000000100000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq236 r) (by decide)
  have h1 := neg h (eq49 r) (by decide)
  have h2 := neg h (eq115 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed257 (r : Model) : Yes (asgn r) (seeds 257) := by
  suffices h : Yes (asgn r) 0x1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 257 = 0x1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq237 r) (by decide)
  have h1 := neg h (eq236 r) (by decide)
  exact h0.1 h1

theorem seed258 (r : Model) : Yes (asgn r) (seeds 258) := by
  suffices h : Yes (asgn r) 0x1100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 258 = 0x1100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq237 r) (by decide)
  have h1 := neg h (eq235 r) (by decide)
  exact h0.2.1 h1

theorem seed259 (r : Model) : Yes (asgn r) (seeds 259) := by
  suffices h : Yes (asgn r) 0x1040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 259 = 0x1040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq237 r) (by decide)
  have h1 := neg h (eq234 r) (by decide)
  exact h0.2.2.1 h1

theorem seed260 (r : Model) : Yes (asgn r) (seeds 260) := by
  suffices h : Yes (asgn r) 0x1010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 260 = 0x1010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq237 r) (by decide)
  have h1 := neg h (eq233 r) (by decide)
  exact h0.2.2.2.1 h1

theorem seed261 (r : Model) : Yes (asgn r) (seeds 261) := by
  suffices h : Yes (asgn r) 0x1004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 261 = 0x1004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq237 r) (by decide)
  have h1 := neg h (eq232 r) (by decide)
  exact h0.2.2.2.2 h1

theorem seed262 (r : Model) : Yes (asgn r) (seeds 262) := by
  suffices h : Yes (asgn r) 0x2000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 262 = 0x2000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq185 r) (by decide)
  have h1 := pos h (eq237 r) (by decide)
  exact h1 ⟨(fun x : q236 r => r.q.forward 1 4 8 h0 x.1 (swap r 4 8 x.2)),(fun x : q235 r => r.q.forward 1 4 7 h0 x.1 (swap r 4 7 x.2)),(fun x : q234 r => r.q.forward 1 4 6 h0 x.1 (swap r 4 6 x.2)),(fun x : q233 r => r.q.forward 1 4 5 h0 x.1 (swap r 4 5 x.2)),(fun x : q232 r => r.q.forward 1 4 3 h0 x.1 x.2)⟩

theorem seed263 (r : Model) : Yes (asgn r) (seeds 263) := by
  suffices h : Yes (asgn r) 0x8000000000000000000004000000000000000000000000000000400000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 263 = 0x8000000000000000000004000000000000000000000000000000400000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq238 r) (by decide)
  have h1 := neg h (eq118 r) (by decide)
  have h2 := neg h (eq189 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed264 (r : Model) : Yes (asgn r) (seeds 264) := by
  suffices h : Yes (asgn r) 0x14000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 264 = 0x14000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq242 r) (by decide)
  have h1 := neg h (eq238 r) (by decide)
  exact h0.2.2.2 h1

theorem seed265 (r : Model) : Yes (asgn r) (seeds 265) := by
  suffices h : Yes (asgn r) 0x20000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 265 = 0x20000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq185 r) (by decide)
  have h1 := pos h (eq242 r) (by decide)
  exact h1 ⟨(fun x : q241 r => r.q.back 1 4 8 h0 x.1 ⟨(swap r 1 8 x.2.2),x.2.1⟩),(fun x : q240 r => r.q.back 1 4 7 h0 x.1 ⟨(swap r 1 7 x.2.2),x.2.1⟩),(fun x : q239 r => r.q.back 1 4 6 h0 x.1 ⟨(swap r 1 6 x.2.2),x.2.1⟩),(fun x : q238 r => r.q.back 1 4 5 h0 x.1 ⟨(swap r 1 5 x.2.2),x.2.1⟩)⟩

theorem seed266 (r : Model) : Yes (asgn r) (seeds 266) := by
  suffices h : Yes (asgn r) 0x1000000000000000000000000000000000000000000000000000000000000000000000000000200000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 266 = 0x1000000000000000000000000000000000000000000000000000000000000000000000000000200000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq188 r) (by decide)
  have h1 := pos h (eq12 r) (by decide)
  exact h1 ((r.q.sub 1 5 h0))

theorem seed267 (r : Model) : Yes (asgn r) (seeds 267) := by
  suffices h : Yes (asgn r) 0x40000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 267 = 0x40000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq188 r) (by decide)
  have h1 := neg h (eq243 r) (by decide)
  exact r.q.asymm 1 5 h0 h1

theorem seed268 (r : Model) : Yes (asgn r) (seeds 268) := by
  suffices h : Yes (asgn r) 0x200000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000100000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 268 = 0x200000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000100000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq244 r) (by decide)
  have h1 := neg h (eq24 r) (by decide)
  have h2 := neg h (eq87 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed269 (r : Model) : Yes (asgn r) (seeds 269) := by
  suffices h : Yes (asgn r) 0x800000000000000000000000000000000000000000000000000000000040000000000000000000000000000000010000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 269 = 0x800000000000000000000000000000000000000000000000000000000040000000000000000000000000000000010000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq245 r) (by decide)
  have h1 := neg h (eq29 r) (by decide)
  have h2 := neg h (eq109 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed270 (r : Model) : Yes (asgn r) (seeds 270) := by
  suffices h : Yes (asgn r) 0x2000000000000000000000000000000000000000000000000010000000000000000000000000000000000001000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 270 = 0x2000000000000000000000000000000000000000000000000010000000000000000000000000000000000001000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq246 r) (by decide)
  have h1 := neg h (eq39 r) (by decide)
  have h2 := neg h (eq130 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed271 (r : Model) : Yes (asgn r) (seeds 271) := by
  suffices h : Yes (asgn r) 0x8000000000000000000000000000000000000000000000000040000000000000000000000000000000000400000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 271 = 0x8000000000000000000000000000000000000000000000000040000000000000000000000000000000000400000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq247 r) (by decide)
  have h1 := neg h (eq44 r) (by decide)
  have h2 := neg h (eq132 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed272 (r : Model) : Yes (asgn r) (seeds 272) := by
  suffices h : Yes (asgn r) 0x20000000000000000000000000000000000000000000000000400000000000000000000000000000000100000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 272 = 0x20000000000000000000000000000000000000000000000000400000000000000000000000000000000100000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq248 r) (by decide)
  have h1 := neg h (eq49 r) (by decide)
  have h2 := neg h (eq134 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed273 (r : Model) : Yes (asgn r) (seeds 273) := by
  suffices h : Yes (asgn r) 0x50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 273 = 0x50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq249 r) (by decide)
  have h1 := neg h (eq248 r) (by decide)
  exact h0.1 h1

theorem seed274 (r : Model) : Yes (asgn r) (seeds 274) := by
  suffices h : Yes (asgn r) 0x44000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 274 = 0x44000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq249 r) (by decide)
  have h1 := neg h (eq247 r) (by decide)
  exact h0.2.1 h1

theorem seed275 (r : Model) : Yes (asgn r) (seeds 275) := by
  suffices h : Yes (asgn r) 0x41000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 275 = 0x41000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq249 r) (by decide)
  have h1 := neg h (eq246 r) (by decide)
  exact h0.2.2.1 h1

theorem seed276 (r : Model) : Yes (asgn r) (seeds 276) := by
  suffices h : Yes (asgn r) 0x40400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 276 = 0x40400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq249 r) (by decide)
  have h1 := neg h (eq245 r) (by decide)
  exact h0.2.2.2.1 h1

theorem seed277 (r : Model) : Yes (asgn r) (seeds 277) := by
  suffices h : Yes (asgn r) 0x40100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 277 = 0x40100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq249 r) (by decide)
  have h1 := neg h (eq244 r) (by decide)
  exact h0.2.2.2.2 h1

theorem seed278 (r : Model) : Yes (asgn r) (seeds 278) := by
  suffices h : Yes (asgn r) 0x80000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 278 = 0x80000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq188 r) (by decide)
  have h1 := pos h (eq249 r) (by decide)
  exact h1 ⟨(fun x : q248 r => r.q.forward 1 5 8 h0 x.1 (swap r 5 8 x.2)),(fun x : q247 r => r.q.forward 1 5 7 h0 x.1 (swap r 5 7 x.2)),(fun x : q246 r => r.q.forward 1 5 6 h0 x.1 (swap r 5 6 x.2)),(fun x : q245 r => r.q.forward 1 5 4 h0 x.1 x.2),(fun x : q244 r => r.q.forward 1 5 3 h0 x.1 x.2)⟩

theorem seed279 (r : Model) : Yes (asgn r) (seeds 279) := by
  suffices h : Yes (asgn r) 0x200000000000000000000000100000000000000000000000010000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 279 = 0x200000000000000000000000100000000000000000000000010000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq250 r) (by decide)
  have h1 := neg h (eq137 r) (by decide)
  have h2 := neg h (eq192 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed280 (r : Model) : Yes (asgn r) (seeds 280) := by
  suffices h : Yes (asgn r) 0x500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 280 = 0x500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq253 r) (by decide)
  have h1 := neg h (eq250 r) (by decide)
  exact h0.2.2 h1

theorem seed281 (r : Model) : Yes (asgn r) (seeds 281) := by
  suffices h : Yes (asgn r) 0x800000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 281 = 0x800000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq188 r) (by decide)
  have h1 := pos h (eq253 r) (by decide)
  exact h1 ⟨(fun x : q252 r => r.q.back 1 5 8 h0 x.1 ⟨(swap r 1 8 x.2.2),x.2.1⟩),(fun x : q251 r => r.q.back 1 5 7 h0 x.1 ⟨(swap r 1 7 x.2.2),x.2.1⟩),(fun x : q250 r => r.q.back 1 5 6 h0 x.1 ⟨(swap r 1 6 x.2.2),x.2.1⟩)⟩

theorem seed282 (r : Model) : Yes (asgn r) (seeds 282) := by
  suffices h : Yes (asgn r) 0x40000000000000000000000000000000000000000000000000000000000000000000000000008000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 282 = 0x40000000000000000000000000000000000000000000000000000000000000000000000000008000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq191 r) (by decide)
  have h1 := pos h (eq15 r) (by decide)
  exact h1 ((r.q.sub 1 6 h0))

theorem seed283 (r : Model) : Yes (asgn r) (seeds 283) := by
  suffices h : Yes (asgn r) 0x1000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 283 = 0x1000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq191 r) (by decide)
  have h1 := neg h (eq254 r) (by decide)
  exact r.q.asymm 1 6 h0 h1

theorem seed284 (r : Model) : Yes (asgn r) (seeds 284) := by
  suffices h : Yes (asgn r) 0x8000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000100000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 284 = 0x8000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000100000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq255 r) (by decide)
  have h1 := neg h (eq24 r) (by decide)
  have h2 := neg h (eq89 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed285 (r : Model) : Yes (asgn r) (seeds 285) := by
  suffices h : Yes (asgn r) 0x20000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000010000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 285 = 0x20000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000010000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq256 r) (by decide)
  have h1 := neg h (eq29 r) (by decide)
  have h2 := neg h (eq111 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed286 (r : Model) : Yes (asgn r) (seeds 286) := by
  suffices h : Yes (asgn r) 0x80000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000004000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 286 = 0x80000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000004000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq257 r) (by decide)
  have h1 := neg h (eq34 r) (by decide)
  have h2 := neg h (eq130 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed287 (r : Model) : Yes (asgn r) (seeds 287) := by
  suffices h : Yes (asgn r) 0x200000000000000000000000000000000000000000000000040000000000000000000000000000000000000000400000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 287 = 0x200000000000000000000000000000000000000000000000040000000000000000000000000000000000000000400000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq258 r) (by decide)
  have h1 := neg h (eq44 r) (by decide)
  have h2 := neg h (eq148 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed288 (r : Model) : Yes (asgn r) (seeds 288) := by
  suffices h : Yes (asgn r) 0x800000000000000000000000000000000000000000000000400000000000000000000000000000000000000100000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 288 = 0x800000000000000000000000000000000000000000000000400000000000000000000000000000000000000100000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq259 r) (by decide)
  have h1 := neg h (eq49 r) (by decide)
  have h2 := neg h (eq150 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed289 (r : Model) : Yes (asgn r) (seeds 289) := by
  suffices h : Yes (asgn r) 0x1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 289 = 0x1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq260 r) (by decide)
  have h1 := neg h (eq259 r) (by decide)
  exact h0.1 h1

theorem seed290 (r : Model) : Yes (asgn r) (seeds 290) := by
  suffices h : Yes (asgn r) 0x1100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 290 = 0x1100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq260 r) (by decide)
  have h1 := neg h (eq258 r) (by decide)
  exact h0.2.1 h1

theorem seed291 (r : Model) : Yes (asgn r) (seeds 291) := by
  suffices h : Yes (asgn r) 0x1040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 291 = 0x1040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq260 r) (by decide)
  have h1 := neg h (eq257 r) (by decide)
  exact h0.2.2.1 h1

theorem seed292 (r : Model) : Yes (asgn r) (seeds 292) := by
  suffices h : Yes (asgn r) 0x1010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 292 = 0x1010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq260 r) (by decide)
  have h1 := neg h (eq256 r) (by decide)
  exact h0.2.2.2.1 h1

theorem seed293 (r : Model) : Yes (asgn r) (seeds 293) := by
  suffices h : Yes (asgn r) 0x1004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 293 = 0x1004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq260 r) (by decide)
  have h1 := neg h (eq255 r) (by decide)
  exact h0.2.2.2.2 h1

theorem seed294 (r : Model) : Yes (asgn r) (seeds 294) := by
  suffices h : Yes (asgn r) 0x2000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 294 = 0x2000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq191 r) (by decide)
  have h1 := pos h (eq260 r) (by decide)
  exact h1 ⟨(fun x : q259 r => r.q.forward 1 6 8 h0 x.1 (swap r 6 8 x.2)),(fun x : q258 r => r.q.forward 1 6 7 h0 x.1 (swap r 6 7 x.2)),(fun x : q257 r => r.q.forward 1 6 5 h0 x.1 x.2),(fun x : q256 r => r.q.forward 1 6 4 h0 x.1 x.2),(fun x : q255 r => r.q.forward 1 6 3 h0 x.1 x.2)⟩

theorem seed295 (r : Model) : Yes (asgn r) (seeds 295) := by
  suffices h : Yes (asgn r) 0x8000000000000000000000000004000000000000000000010000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 295 = 0x8000000000000000000000000004000000000000000000010000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq261 r) (by decide)
  have h1 := neg h (eq153 r) (by decide)
  have h2 := neg h (eq195 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed296 (r : Model) : Yes (asgn r) (seeds 296) := by
  suffices h : Yes (asgn r) 0x14000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 296 = 0x14000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq263 r) (by decide)
  have h1 := neg h (eq261 r) (by decide)
  exact h0.2 h1

theorem seed297 (r : Model) : Yes (asgn r) (seeds 297) := by
  suffices h : Yes (asgn r) 0x20000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 297 = 0x20000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq191 r) (by decide)
  have h1 := pos h (eq263 r) (by decide)
  exact h1 ⟨(fun x : q262 r => r.q.back 1 6 8 h0 x.1 ⟨(swap r 1 8 x.2.2),x.2.1⟩),(fun x : q261 r => r.q.back 1 6 7 h0 x.1 ⟨(swap r 1 7 x.2.2),x.2.1⟩)⟩

theorem seed298 (r : Model) : Yes (asgn r) (seeds 298) := by
  suffices h : Yes (asgn r) 0x1000000000000000000000000000000000000000000000000000000000000000000000000000200000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 298 = 0x1000000000000000000000000000000000000000000000000000000000000000000000000000200000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq194 r) (by decide)
  have h1 := pos h (eq18 r) (by decide)
  exact h1 ((r.q.sub 1 7 h0))

theorem seed299 (r : Model) : Yes (asgn r) (seeds 299) := by
  suffices h : Yes (asgn r) 0x40000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 299 = 0x40000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq194 r) (by decide)
  have h1 := neg h (eq264 r) (by decide)
  exact r.q.asymm 1 7 h0 h1

theorem seed300 (r : Model) : Yes (asgn r) (seeds 300) := by
  suffices h : Yes (asgn r) 0x200000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000100000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 300 = 0x200000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000100000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq265 r) (by decide)
  have h1 := neg h (eq24 r) (by decide)
  have h2 := neg h (eq91 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed301 (r : Model) : Yes (asgn r) (seeds 301) := by
  suffices h : Yes (asgn r) 0x800000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000010000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 301 = 0x800000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000010000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq266 r) (by decide)
  have h1 := neg h (eq29 r) (by decide)
  have h2 := neg h (eq113 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed302 (r : Model) : Yes (asgn r) (seeds 302) := by
  suffices h : Yes (asgn r) 0x2000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000004000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 302 = 0x2000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000004000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq267 r) (by decide)
  have h1 := neg h (eq34 r) (by decide)
  have h2 := neg h (eq132 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed303 (r : Model) : Yes (asgn r) (seeds 303) := by
  suffices h : Yes (asgn r) 0x8000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000001000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 303 = 0x8000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000001000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq268 r) (by decide)
  have h1 := neg h (eq39 r) (by decide)
  have h2 := neg h (eq148 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed304 (r : Model) : Yes (asgn r) (seeds 304) := by
  suffices h : Yes (asgn r) 0x20000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000100000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 304 = 0x20000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000100000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq269 r) (by decide)
  have h1 := neg h (eq49 r) (by decide)
  have h2 := neg h (eq163 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed305 (r : Model) : Yes (asgn r) (seeds 305) := by
  suffices h : Yes (asgn r) 0x50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 305 = 0x50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq270 r) (by decide)
  have h1 := neg h (eq269 r) (by decide)
  exact h0.1 h1

theorem seed306 (r : Model) : Yes (asgn r) (seeds 306) := by
  suffices h : Yes (asgn r) 0x44000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 306 = 0x44000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq270 r) (by decide)
  have h1 := neg h (eq268 r) (by decide)
  exact h0.2.1 h1

theorem seed307 (r : Model) : Yes (asgn r) (seeds 307) := by
  suffices h : Yes (asgn r) 0x41000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 307 = 0x41000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq270 r) (by decide)
  have h1 := neg h (eq267 r) (by decide)
  exact h0.2.2.1 h1

theorem seed308 (r : Model) : Yes (asgn r) (seeds 308) := by
  suffices h : Yes (asgn r) 0x40400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 308 = 0x40400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq270 r) (by decide)
  have h1 := neg h (eq266 r) (by decide)
  exact h0.2.2.2.1 h1

theorem seed309 (r : Model) : Yes (asgn r) (seeds 309) := by
  suffices h : Yes (asgn r) 0x40100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 309 = 0x40100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq270 r) (by decide)
  have h1 := neg h (eq265 r) (by decide)
  exact h0.2.2.2.2 h1

theorem seed310 (r : Model) : Yes (asgn r) (seeds 310) := by
  suffices h : Yes (asgn r) 0x80000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 310 = 0x80000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq194 r) (by decide)
  have h1 := pos h (eq270 r) (by decide)
  exact h1 ⟨(fun x : q269 r => r.q.forward 1 7 8 h0 x.1 (swap r 7 8 x.2)),(fun x : q268 r => r.q.forward 1 7 6 h0 x.1 x.2),(fun x : q267 r => r.q.forward 1 7 5 h0 x.1 x.2),(fun x : q266 r => r.q.forward 1 7 4 h0 x.1 x.2),(fun x : q265 r => r.q.forward 1 7 3 h0 x.1 x.2)⟩

theorem seed311 (r : Model) : Yes (asgn r) (seeds 311) := by
  suffices h : Yes (asgn r) 0x200000000000000000000000000000100000000000000040000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 311 = 0x200000000000000000000000000000100000000000000040000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq271 r) (by decide)
  have h1 := neg h (eq166 r) (by decide)
  have h2 := neg h (eq198 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed312 (r : Model) : Yes (asgn r) (seeds 312) := by
  suffices h : Yes (asgn r) 0x100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 312 = 0x100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq194 r) (by decide)
  have h1 := neg h (eq271 r) (by decide)
  exact (fun x : q271 r => r.q.back 1 7 8 h0 x.1 ⟨(swap r 1 8 x.2.2),x.2.1⟩) h1

theorem seed313 (r : Model) : Yes (asgn r) (seeds 313) := by
  suffices h : Yes (asgn r) 0x40000000000000000000000000000000000000000000000000000000000000000000000000008000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 313 = 0x40000000000000000000000000000000000000000000000000000000000000000000000000008000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq197 r) (by decide)
  have h1 := pos h (eq21 r) (by decide)
  exact h1 ((r.q.sub 1 8 h0))

theorem seed314 (r : Model) : Yes (asgn r) (seeds 314) := by
  suffices h : Yes (asgn r) 0x400000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 314 = 0x400000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq197 r) (by decide)
  have h1 := neg h (eq272 r) (by decide)
  exact r.q.asymm 1 8 h0 h1

theorem seed315 (r : Model) : Yes (asgn r) (seeds 315) := by
  suffices h : Yes (asgn r) 0x2000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000100000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 315 = 0x2000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000100000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq273 r) (by decide)
  have h1 := neg h (eq24 r) (by decide)
  have h2 := neg h (eq93 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed316 (r : Model) : Yes (asgn r) (seeds 316) := by
  suffices h : Yes (asgn r) 0x8000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000010000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 316 = 0x8000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000010000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq274 r) (by decide)
  have h1 := neg h (eq29 r) (by decide)
  have h2 := neg h (eq115 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed317 (r : Model) : Yes (asgn r) (seeds 317) := by
  suffices h : Yes (asgn r) 0x20000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000004000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 317 = 0x20000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000004000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq275 r) (by decide)
  have h1 := neg h (eq34 r) (by decide)
  have h2 := neg h (eq134 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed318 (r : Model) : Yes (asgn r) (seeds 318) := by
  suffices h : Yes (asgn r) 0x80000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000001000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 318 = 0x80000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000001000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq276 r) (by decide)
  have h1 := neg h (eq39 r) (by decide)
  have h2 := neg h (eq150 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed319 (r : Model) : Yes (asgn r) (seeds 319) := by
  suffices h : Yes (asgn r) 0x200000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000400000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 319 = 0x200000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000400000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq277 r) (by decide)
  have h1 := neg h (eq44 r) (by decide)
  have h2 := neg h (eq163 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed320 (r : Model) : Yes (asgn r) (seeds 320) := by
  suffices h : Yes (asgn r) 0x500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 320 = 0x500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq278 r) (by decide)
  have h1 := neg h (eq277 r) (by decide)
  exact h0.1 h1

theorem seed321 (r : Model) : Yes (asgn r) (seeds 321) := by
  suffices h : Yes (asgn r) 0x440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 321 = 0x440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq278 r) (by decide)
  have h1 := neg h (eq276 r) (by decide)
  exact h0.2.1 h1

theorem seed322 (r : Model) : Yes (asgn r) (seeds 322) := by
  suffices h : Yes (asgn r) 0x410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 322 = 0x410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq278 r) (by decide)
  have h1 := neg h (eq275 r) (by decide)
  exact h0.2.2.1 h1

theorem seed323 (r : Model) : Yes (asgn r) (seeds 323) := by
  suffices h : Yes (asgn r) 0x404000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 323 = 0x404000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq278 r) (by decide)
  have h1 := neg h (eq274 r) (by decide)
  exact h0.2.2.2.1 h1

theorem seed324 (r : Model) : Yes (asgn r) (seeds 324) := by
  suffices h : Yes (asgn r) 0x401000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 324 = 0x401000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq278 r) (by decide)
  have h1 := neg h (eq273 r) (by decide)
  exact h0.2.2.2.2 h1

theorem seed325 (r : Model) : Yes (asgn r) (seeds 325) := by
  suffices h : Yes (asgn r) 0x800000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 325 = 0x800000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq197 r) (by decide)
  have h1 := pos h (eq278 r) (by decide)
  exact h1 ⟨(fun x : q277 r => r.q.forward 1 8 7 h0 x.1 x.2),(fun x : q276 r => r.q.forward 1 8 6 h0 x.1 x.2),(fun x : q275 r => r.q.forward 1 8 5 h0 x.1 x.2),(fun x : q274 r => r.q.forward 1 8 4 h0 x.1 x.2),(fun x : q273 r => r.q.forward 1 8 3 h0 x.1 x.2)⟩

theorem seed326 (r : Model) : Yes (asgn r) (seeds 326) := by
  suffices h : Yes (asgn r) 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000040000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 326 = 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000040000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq280 r) (by decide)
  have h1 := neg h (eq30 r) (by decide)
  have h2 := neg h (eq73 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed327 (r : Model) : Yes (asgn r) (seeds 327) := by
  suffices h : Yes (asgn r) 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000010000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 327 = 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000010000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq281 r) (by decide)
  have h1 := neg h (eq35 r) (by decide)
  have h2 := neg h (eq75 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed328 (r : Model) : Yes (asgn r) (seeds 328) := by
  suffices h : Yes (asgn r) 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 328 = 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq282 r) (by decide)
  have h1 := pos h (eq77 r) (by decide)
  exact h1 h0.2

theorem seed329 (r : Model) : Yes (asgn r) (seeds 329) := by
  suffices h : Yes (asgn r) 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000004000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 329 = 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000004000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq282 r) (by decide)
  have h1 := neg h (eq40 r) (by decide)
  have h2 := neg h (eq77 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed330 (r : Model) : Yes (asgn r) (seeds 330) := by
  suffices h : Yes (asgn r) 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 330 = 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq283 r) (by decide)
  have h1 := pos h (eq79 r) (by decide)
  exact h1 h0.2

theorem seed331 (r : Model) : Yes (asgn r) (seeds 331) := by
  suffices h : Yes (asgn r) 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000001000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 331 = 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000001000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq283 r) (by decide)
  have h1 := neg h (eq45 r) (by decide)
  have h2 := neg h (eq79 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed332 (r : Model) : Yes (asgn r) (seeds 332) := by
  suffices h : Yes (asgn r) 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000400000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 332 = 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000400000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq284 r) (by decide)
  have h1 := neg h (eq50 r) (by decide)
  have h2 := neg h (eq81 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed333 (r : Model) : Yes (asgn r) (seeds 333) := by
  suffices h : Yes (asgn r) 0x500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 333 = 0x500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq285 r) (by decide)
  have h1 := neg h (eq284 r) (by decide)
  exact h0.1 h1

theorem seed334 (r : Model) : Yes (asgn r) (seeds 334) := by
  suffices h : Yes (asgn r) 0x440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 334 = 0x440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq285 r) (by decide)
  have h1 := neg h (eq283 r) (by decide)
  exact h0.2.1 h1

theorem seed335 (r : Model) : Yes (asgn r) (seeds 335) := by
  suffices h : Yes (asgn r) 0x410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 335 = 0x410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq285 r) (by decide)
  have h1 := neg h (eq282 r) (by decide)
  exact h0.2.2.1 h1

theorem seed336 (r : Model) : Yes (asgn r) (seeds 336) := by
  suffices h : Yes (asgn r) 0x404000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 336 = 0x404000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq285 r) (by decide)
  have h1 := neg h (eq281 r) (by decide)
  exact h0.2.2.2.1 h1

theorem seed337 (r : Model) : Yes (asgn r) (seeds 337) := by
  suffices h : Yes (asgn r) 0x401000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 337 = 0x401000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq285 r) (by decide)
  have h1 := neg h (eq280 r) (by decide)
  exact h0.2.2.2.2.1 h1

theorem seed338 (r : Model) : Yes (asgn r) (seeds 338) := by
  suffices h : Yes (asgn r) 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 338 = 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq57 r) (by decide)
  have h1 := pos h (eq285 r) (by decide)
  exact h1 ⟨(fun x : q284 r => r.q.forward 2 0 8 h0 x.2 (swap r 0 8 x.1)),(fun x : q283 r => r.q.forward 2 0 7 h0 x.2 (swap r 0 7 x.1)),(fun x : q282 r => r.q.forward 2 0 6 h0 x.2 (swap r 0 6 x.1)),(fun x : q281 r => r.q.forward 2 0 5 h0 x.2 (swap r 0 5 x.1)),(fun x : q280 r => r.q.forward 2 0 4 h0 x.2 (swap r 0 4 x.1)),(fun x : q279 r => r.q.forward 2 0 3 h0 x.2 (swap r 0 3 x.1))⟩

theorem seed339 (r : Model) : Yes (asgn r) (seeds 339) := by
  suffices h : Yes (asgn r) 0x5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 339 = 0x5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq287 r) (by decide)
  have h1 := neg h (eq286 r) (by decide)
  exact h0.1 h1

theorem seed340 (r : Model) : Yes (asgn r) (seeds 340) := by
  suffices h : Yes (asgn r) 0xa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 340 = 0xa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq287 r) (by decide)
  have h1 := pos h (eq286 r) (by decide)
  have h2 := neg h (eq58 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed341 (r : Model) : Yes (asgn r) (seeds 341) := by
  suffices h : Yes (asgn r) 0x24000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 341 = 0x24000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq288 r) (by decide)
  have h1 := neg h (eq5 r) (by decide)
  have h2 := neg h (eq287 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed342 (r : Model) : Yes (asgn r) (seeds 342) := by
  suffices h : Yes (asgn r) 0x140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 342 = 0x140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq290 r) (by decide)
  have h1 := neg h (eq289 r) (by decide)
  exact h0.1 h1

theorem seed343 (r : Model) : Yes (asgn r) (seeds 343) := by
  suffices h : Yes (asgn r) 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 343 = 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq290 r) (by decide)
  have h1 := pos h (eq60 r) (by decide)
  exact h1 h0.2

theorem seed344 (r : Model) : Yes (asgn r) (seeds 344) := by
  suffices h : Yes (asgn r) 0x280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 344 = 0x280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq290 r) (by decide)
  have h1 := pos h (eq289 r) (by decide)
  have h2 := neg h (eq60 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed345 (r : Model) : Yes (asgn r) (seeds 345) := by
  suffices h : Yes (asgn r) 0x900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 345 = 0x900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq291 r) (by decide)
  have h1 := neg h (eq8 r) (by decide)
  have h2 := neg h (eq290 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed346 (r : Model) : Yes (asgn r) (seeds 346) := by
  suffices h : Yes (asgn r) 0x5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 346 = 0x5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq293 r) (by decide)
  have h1 := neg h (eq292 r) (by decide)
  exact h0.1 h1

theorem seed347 (r : Model) : Yes (asgn r) (seeds 347) := by
  suffices h : Yes (asgn r) 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 347 = 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq293 r) (by decide)
  have h1 := pos h (eq62 r) (by decide)
  exact h1 h0.2

theorem seed348 (r : Model) : Yes (asgn r) (seeds 348) := by
  suffices h : Yes (asgn r) 0xa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 348 = 0xa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq293 r) (by decide)
  have h1 := pos h (eq292 r) (by decide)
  have h2 := neg h (eq62 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed349 (r : Model) : Yes (asgn r) (seeds 349) := by
  suffices h : Yes (asgn r) 0x24000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 349 = 0x24000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq294 r) (by decide)
  have h1 := neg h (eq11 r) (by decide)
  have h2 := neg h (eq293 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed350 (r : Model) : Yes (asgn r) (seeds 350) := by
  suffices h : Yes (asgn r) 0x140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 350 = 0x140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq296 r) (by decide)
  have h1 := neg h (eq295 r) (by decide)
  exact h0.1 h1

theorem seed351 (r : Model) : Yes (asgn r) (seeds 351) := by
  suffices h : Yes (asgn r) 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 351 = 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq296 r) (by decide)
  have h1 := pos h (eq64 r) (by decide)
  exact h1 h0.2

theorem seed352 (r : Model) : Yes (asgn r) (seeds 352) := by
  suffices h : Yes (asgn r) 0x280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 352 = 0x280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq296 r) (by decide)
  have h1 := pos h (eq295 r) (by decide)
  have h2 := neg h (eq64 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed353 (r : Model) : Yes (asgn r) (seeds 353) := by
  suffices h : Yes (asgn r) 0x900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 353 = 0x900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq297 r) (by decide)
  have h1 := neg h (eq14 r) (by decide)
  have h2 := neg h (eq296 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed354 (r : Model) : Yes (asgn r) (seeds 354) := by
  suffices h : Yes (asgn r) 0x5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 354 = 0x5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq299 r) (by decide)
  have h1 := neg h (eq298 r) (by decide)
  exact h0.1 h1

theorem seed355 (r : Model) : Yes (asgn r) (seeds 355) := by
  suffices h : Yes (asgn r) 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 355 = 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq299 r) (by decide)
  have h1 := pos h (eq66 r) (by decide)
  exact h1 h0.2

theorem seed356 (r : Model) : Yes (asgn r) (seeds 356) := by
  suffices h : Yes (asgn r) 0xa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 356 = 0xa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq299 r) (by decide)
  have h1 := pos h (eq298 r) (by decide)
  have h2 := neg h (eq66 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed357 (r : Model) : Yes (asgn r) (seeds 357) := by
  suffices h : Yes (asgn r) 0x24000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 357 = 0x24000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := pos h (eq300 r) (by decide)
  have h1 := neg h (eq17 r) (by decide)
  have h2 := neg h (eq299 r) (by decide)
  exact h0 ⟨h1,h2⟩

theorem seed358 (r : Model) : Yes (asgn r) (seeds 358) := by
  suffices h : Yes (asgn r) 0x140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 358 = 0x140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq302 r) (by decide)
  have h1 := neg h (eq301 r) (by decide)
  exact h0.1 h1

theorem seed359 (r : Model) : Yes (asgn r) (seeds 359) := by
  suffices h : Yes (asgn r) 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 359 = 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq302 r) (by decide)
  have h1 := pos h (eq68 r) (by decide)
  exact h1 h0.2

end NineSAT
