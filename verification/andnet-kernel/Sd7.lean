import Table
namespace NineSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
theorem seed1260 (r : Model) : Yes (asgn r) (seeds 1260) := by
  suffices h : Yes (asgn r) 0x40000402000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1260 = 0x40000402000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq118 r) (by decide)
  have h1 := neg h (eq132 r) (by decide)
  have h2 := pos h (eq113 r) (by decide)
  exact h2 ((r.q.mono 5 4 7 h0 h1))

theorem seed1261 (r : Model) : Yes (asgn r) (seeds 1261) := by
  suffices h : Yes (asgn r) 0x100000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1261 = 0x100000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq118 r) (by decide)
  have h1 := neg h (eq560 r) (by decide)
  have h2 := neg h (eq538 r) (by decide)
  exact r.q.route 5 4 7 h0 h1 h2

theorem seed1262 (r : Model) : Yes (asgn r) (seeds 1262) := by
  suffices h : Yes (asgn r) 0x400000420000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1262 = 0x400000420000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq118 r) (by decide)
  have h1 := neg h (eq134 r) (by decide)
  have h2 := pos h (eq115 r) (by decide)
  exact h2 ((r.q.mono 5 4 8 h0 h1))

theorem seed1263 (r : Model) : Yes (asgn r) (seeds 1263) := by
  suffices h : Yes (asgn r) 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1263 = 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq560 r) (by decide)
  have h1 := neg h (eq264 r) (by decide)
  have h2 := neg h (eq188 r) (by decide)
  exact r.q.triangle 5 7 1 h0 h1 h2

theorem seed1264 (r : Model) : Yes (asgn r) (seeds 1264) := by
  suffices h : Yes (asgn r) 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000010 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1264 = 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000010 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq14 r) (by decide)
  have h1 := neg h (eq254 r) (by decide)
  have h2 := neg h (eq4 r) (by decide)
  exact r.q.route 6 0 1 h0 h1 h2

theorem seed1265 (r : Model) : Yes (asgn r) (seeds 1265) := by
  suffices h : Yes (asgn r) 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000001000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1265 = 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000001000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq14 r) (by decide)
  have h1 := neg h (eq355 r) (by decide)
  have h2 := neg h (eq57 r) (by decide)
  exact r.q.route 6 0 2 h0 h1 h2

theorem seed1266 (r : Model) : Yes (asgn r) (seeds 1266) := by
  suffices h : Yes (asgn r) 0x400000000000000000000000000000800001000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1266 = 0x400000000000000000000000000000800001000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq14 r) (by decide)
  have h1 := neg h (eq89 r) (by decide)
  have h2 := pos h (eq25 r) (by decide)
  exact h2 ((r.q.mono 6 0 3 h0 (swap r 3 6 h1)))

theorem seed1267 (r : Model) : Yes (asgn r) (seeds 1267) := by
  suffices h : Yes (asgn r) 0x100000000000000000000000000000000080000001000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1267 = 0x100000000000000000000000000000000080000001000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq14 r) (by decide)
  have h1 := neg h (eq111 r) (by decide)
  have h2 := pos h (eq30 r) (by decide)
  exact h2 ((r.q.mono 6 0 4 h0 (swap r 4 6 h1)))

theorem seed1268 (r : Model) : Yes (asgn r) (seeds 1268) := by
  suffices h : Yes (asgn r) 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000001000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1268 = 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000001000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq14 r) (by decide)
  have h1 := neg h (eq530 r) (by decide)
  have h2 := neg h (eq107 r) (by decide)
  exact r.q.route 6 0 4 h0 h1 h2

theorem seed1269 (r : Model) : Yes (asgn r) (seeds 1269) := by
  suffices h : Yes (asgn r) 0x10000000000000000000000000000000000000020000000001000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1269 = 0x10000000000000000000000000000000000000020000000001000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq14 r) (by decide)
  have h1 := neg h (eq130 r) (by decide)
  have h2 := pos h (eq35 r) (by decide)
  exact h2 ((r.q.mono 6 0 5 h0 (swap r 5 6 h1)))

theorem seed1270 (r : Model) : Yes (asgn r) (seeds 1270) := by
  suffices h : Yes (asgn r) 0x40000000000000000000000000000000000000002000000000000001000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1270 = 0x40000000000000000000000000000000000000002000000000000001000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq14 r) (by decide)
  have h1 := neg h (eq148 r) (by decide)
  have h2 := pos h (eq45 r) (by decide)
  exact h2 ((r.q.mono 6 0 7 h0 h1))

theorem seed1271 (r : Model) : Yes (asgn r) (seeds 1271) := by
  suffices h : Yes (asgn r) 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000001000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1271 = 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000001000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq14 r) (by decide)
  have h1 := neg h (eq629 r) (by decide)
  have h2 := neg h (eq158 r) (by decide)
  exact r.q.route 6 0 7 h0 h1 h2

theorem seed1273 (r : Model) : Yes (asgn r) (seeds 1273) := by
  suffices h : Yes (asgn r) 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1273 = 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq1768 r) (by decide)
  have h1 := neg h (eq50 r) (by decide)
  exact h0.1 h1

theorem seed1275 (r : Model) : Yes (asgn r) (seeds 1275) := by
  suffices h : Yes (asgn r) 0x400000000000000000000000000000000000000800000000000000001000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1275 = 0x400000000000000000000000000000000000000800000000000000001000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq14 r) (by decide)
  have h1 := neg h (eq150 r) (by decide)
  have h2 := pos h (eq50 r) (by decide)
  exact h2 ((r.q.mono 6 0 8 h0 h1))

theorem seed1276 (r : Model) : Yes (asgn r) (seeds 1276) := by
  suffices h : Yes (asgn r) 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000001000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1276 = 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000001000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq14 r) (by decide)
  have h1 := neg h (eq632 r) (by decide)
  have h2 := neg h (eq168 r) (by decide)
  exact r.q.route 6 0 8 h0 h1 h2

theorem seed1278 (r : Model) : Yes (asgn r) (seeds 1278) := by
  suffices h : Yes (asgn r) 0x400000000000000000000000000000000000000001000000000000000001 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1278 = 0x400000000000000000000000000000000000000001000000000000000001 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq39 r) (by decide)
  have h1 := neg h (eq144 r) (by decide)
  have h2 := neg h (eq2 r) (by decide)
  exact r.q.route 6 1 0 h0 h1 h2

theorem seed1279 (r : Model) : Yes (asgn r) (seeds 1279) := by
  suffices h : Yes (asgn r) 0x400000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000001000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1279 = 0x400000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000001000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq39 r) (by decide)
  have h1 := neg h (eq355 r) (by decide)
  have h2 := neg h (eq203 r) (by decide)
  exact r.q.route 6 1 2 h0 h1 h2

theorem seed1280 (r : Model) : Yes (asgn r) (seeds 1280) := by
  suffices h : Yes (asgn r) 0x400000000000000000000001000000000000000200 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1280 = 0x400000000000000000000001000000000000000200 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq39 r) (by decide)
  have h1 := neg h (eq89 r) (by decide)
  have h2 := pos h (eq6 r) (by decide)
  exact h2 ((r.q.mono 6 1 3 h0 (swap r 3 6 h1)))

theorem seed1281 (r : Model) : Yes (asgn r) (seeds 1281) := by
  suffices h : Yes (asgn r) 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1281 = 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq39 r) (by decide)
  have h1 := neg h (eq447 r) (by decide)
  have h2 := neg h (eq218 r) (by decide)
  exact r.q.route 6 1 3 h0 h1 h2

theorem seed1282 (r : Model) : Yes (asgn r) (seeds 1282) := by
  suffices h : Yes (asgn r) 0x100000000000000000000000000001000000000000008000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1282 = 0x100000000000000000000000000001000000000000008000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq39 r) (by decide)
  have h1 := neg h (eq111 r) (by decide)
  have h2 := pos h (eq9 r) (by decide)
  exact h2 ((r.q.mono 6 1 4 h0 (swap r 4 6 h1)))

theorem seed1283 (r : Model) : Yes (asgn r) (seeds 1283) := by
  suffices h : Yes (asgn r) 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1283 = 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq39 r) (by decide)
  have h1 := neg h (eq530 r) (by decide)
  have h2 := neg h (eq231 r) (by decide)
  exact r.q.route 6 1 4 h0 h1 h2

theorem seed1284 (r : Model) : Yes (asgn r) (seeds 1284) := by
  suffices h : Yes (asgn r) 0x10000000000000000000000000000000000001000000000000200000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1284 = 0x10000000000000000000000000000000000001000000000000200000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq39 r) (by decide)
  have h1 := neg h (eq130 r) (by decide)
  have h2 := pos h (eq12 r) (by decide)
  exact h2 ((r.q.mono 6 1 5 h0 (swap r 5 6 h1)))

theorem seed1285 (r : Model) : Yes (asgn r) (seeds 1285) := by
  suffices h : Yes (asgn r) 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1285 = 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq39 r) (by decide)
  have h1 := neg h (eq604 r) (by decide)
  have h2 := neg h (eq243 r) (by decide)
  exact r.q.route 6 1 5 h0 h1 h2

theorem seed1286 (r : Model) : Yes (asgn r) (seeds 1286) := by
  suffices h : Yes (asgn r) 0x40000000000000000000000000000000000000000001000000000200000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1286 = 0x40000000000000000000000000000000000000000001000000000200000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq39 r) (by decide)
  have h1 := neg h (eq148 r) (by decide)
  have h2 := pos h (eq18 r) (by decide)
  exact h2 ((r.q.mono 6 1 7 h0 h1))

theorem seed1287 (r : Model) : Yes (asgn r) (seeds 1287) := by
  suffices h : Yes (asgn r) 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1287 = 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq39 r) (by decide)
  have h1 := neg h (eq629 r) (by decide)
  have h2 := neg h (eq264 r) (by decide)
  exact r.q.route 6 1 7 h0 h1 h2

theorem seed1288 (r : Model) : Yes (asgn r) (seeds 1288) := by
  suffices h : Yes (asgn r) 0x400000000000000000000000000000000000000000001000000008000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1288 = 0x400000000000000000000000000000000000000000001000000008000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq39 r) (by decide)
  have h1 := neg h (eq150 r) (by decide)
  have h2 := pos h (eq21 r) (by decide)
  exact h2 ((r.q.mono 6 1 8 h0 h1))

theorem seed1289 (r : Model) : Yes (asgn r) (seeds 1289) := by
  suffices h : Yes (asgn r) 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1289 = 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq39 r) (by decide)
  have h1 := neg h (eq632 r) (by decide)
  have h2 := neg h (eq272 r) (by decide)
  exact r.q.route 6 1 8 h0 h1 h2

theorem seed1290 (r : Model) : Yes (asgn r) (seeds 1290) := by
  suffices h : Yes (asgn r) 0x400000000000000000000004000000000100000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1290 = 0x400000000000000000000004000000000100000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq77 r) (by decide)
  have h1 := neg h (eq144 r) (by decide)
  have h2 := neg h (eq55 r) (by decide)
  exact r.q.route 6 2 0 h0 h1 h2

theorem seed1291 (r : Model) : Yes (asgn r) (seeds 1291) := by
  suffices h : Yes (asgn r) 0x1000000000000000000004000000000000000000000000000000000000000000000000004000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1291 = 0x1000000000000000000004000000000000000000000000000000000000000000000000004000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq77 r) (by decide)
  have h1 := neg h (eq254 r) (by decide)
  have h2 := neg h (eq201 r) (by decide)
  exact r.q.route 6 2 1 h0 h1 h2

theorem seed1292 (r : Model) : Yes (asgn r) (seeds 1292) := by
  suffices h : Yes (asgn r) 0x400004000000008000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1292 = 0x400004000000008000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq77 r) (by decide)
  have h1 := neg h (eq89 r) (by decide)
  have h2 := pos h (eq58 r) (by decide)
  exact h2 ((r.q.mono 6 2 3 h0 (swap r 3 6 h1)))

theorem seed1293 (r : Model) : Yes (asgn r) (seeds 1293) := by
  suffices h : Yes (asgn r) 0x40000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1293 = 0x40000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq77 r) (by decide)
  have h1 := neg h (eq447 r) (by decide)
  have h2 := neg h (eq319 r) (by decide)
  exact r.q.route 6 2 3 h0 h1 h2

theorem seed1295 (r : Model) : Yes (asgn r) (seeds 1295) := by
  suffices h : Yes (asgn r) 0x100000000004000000080000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1295 = 0x100000000004000000080000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq77 r) (by decide)
  have h1 := neg h (eq111 r) (by decide)
  have h2 := pos h (eq60 r) (by decide)
  exact h2 ((r.q.mono 6 2 4 h0 (swap r 4 6 h1)))

theorem seed1296 (r : Model) : Yes (asgn r) (seeds 1296) := by
  suffices h : Yes (asgn r) 0x100000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1296 = 0x100000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq77 r) (by decide)
  have h1 := neg h (eq530 r) (by decide)
  have h2 := neg h (eq332 r) (by decide)
  exact r.q.route 6 2 4 h0 h1 h2

theorem seed1298 (r : Model) : Yes (asgn r) (seeds 1298) := by
  suffices h : Yes (asgn r) 0x10000000000000000004000000800000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1298 = 0x10000000000000000004000000800000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq77 r) (by decide)
  have h1 := neg h (eq130 r) (by decide)
  have h2 := pos h (eq62 r) (by decide)
  exact h2 ((r.q.mono 6 2 5 h0 (swap r 5 6 h1)))

theorem seed1299 (r : Model) : Yes (asgn r) (seeds 1299) := by
  suffices h : Yes (asgn r) 0x400000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1299 = 0x400000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq77 r) (by decide)
  have h1 := neg h (eq604 r) (by decide)
  have h2 := neg h (eq344 r) (by decide)
  exact r.q.route 6 2 5 h0 h1 h2

theorem seed1301 (r : Model) : Yes (asgn r) (seeds 1301) := by
  suffices h : Yes (asgn r) 0x40000000000000000000000004000080000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1301 = 0x40000000000000000000000004000080000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq77 r) (by decide)
  have h1 := neg h (eq148 r) (by decide)
  have h2 := pos h (eq66 r) (by decide)
  exact h2 ((r.q.mono 6 2 7 h0 h1))

theorem seed1302 (r : Model) : Yes (asgn r) (seeds 1302) := by
  suffices h : Yes (asgn r) 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1302 = 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq77 r) (by decide)
  have h1 := neg h (eq629 r) (by decide)
  have h2 := neg h (eq365 r) (by decide)
  exact r.q.route 6 2 7 h0 h1 h2

theorem seed1303 (r : Model) : Yes (asgn r) (seeds 1303) := by
  suffices h : Yes (asgn r) 0x400000000000000000000000004000800000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1303 = 0x400000000000000000000000004000800000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq77 r) (by decide)
  have h1 := neg h (eq150 r) (by decide)
  have h2 := pos h (eq68 r) (by decide)
  exact h2 ((r.q.mono 6 2 8 h0 h1))

theorem seed1304 (r : Model) : Yes (asgn r) (seeds 1304) := by
  suffices h : Yes (asgn r) 0x100000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1304 = 0x100000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq77 r) (by decide)
  have h1 := neg h (eq632 r) (by decide)
  have h2 := neg h (eq373 r) (by decide)
  exact r.q.route 6 2 8 h0 h1 h2

theorem seed1305 (r : Model) : Yes (asgn r) (seeds 1305) := by
  suffices h : Yes (asgn r) 0x100000000000000000000000004000000800000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1305 = 0x100000000000000000000000004000000800000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq100 r) (by decide)
  have h1 := neg h (eq40 r) (by decide)
  have h2 := pos h (eq25 r) (by decide)
  exact h2 (swap r 3 0 (r.q.mono 6 3 0 h0 (swap r 0 6 h1)))

theorem seed1306 (r : Model) : Yes (asgn r) (seeds 1306) := by
  suffices h : Yes (asgn r) 0x4000000000000000000000000000000004000080000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1306 = 0x4000000000000000000000000000000004000080000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq120 r) (by decide)
  have h1 := neg h (eq40 r) (by decide)
  have h2 := pos h (eq30 r) (by decide)
  exact h2 (swap r 4 0 (r.q.mono 6 4 0 h0 (swap r 0 6 h1)))

theorem seed1307 (r : Model) : Yes (asgn r) (seeds 1307) := by
  suffices h : Yes (asgn r) 0x4000000000000000000000000000000000000000000004008000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1307 = 0x4000000000000000000000000000000000000000000004008000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq120 r) (by decide)
  have h1 := neg h (eq15 r) (by decide)
  have h2 := pos h (eq9 r) (by decide)
  exact h2 (swap r 4 1 (r.q.mono 6 4 1 h0 (swap r 1 6 h1)))

theorem seed1308 (r : Model) : Yes (asgn r) (seeds 1308) := by
  suffices h : Yes (asgn r) 0x4000000000000008040000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1308 = 0x4000000000000008040000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq120 r) (by decide)
  have h1 := neg h (eq73 r) (by decide)
  have h2 := pos h (eq77 r) (by decide)
  exact h2 (r.q.trans 6 4 2 h0 h1)

theorem seed1309 (r : Model) : Yes (asgn r) (seeds 1309) := by
  suffices h : Yes (asgn r) 0x10000000000000000000000000000000000000000000000000002040000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1309 = 0x10000000000000000000000000000000000000000000000000002040000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq137 r) (by decide)
  have h1 := neg h (eq11 r) (by decide)
  have h2 := pos h (eq14 r) (by decide)
  exact h2 (r.q.trans 6 5 0 h0 h1)

theorem seed1310 (r : Model) : Yes (asgn r) (seeds 1310) := by
  suffices h : Yes (asgn r) 0x10000000000000000000000000000000000000004020000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1310 = 0x10000000000000000000000000000000000000004020000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq137 r) (by decide)
  have h1 := neg h (eq40 r) (by decide)
  have h2 := pos h (eq35 r) (by decide)
  exact h2 (swap r 5 0 (r.q.mono 6 5 0 h0 (swap r 0 6 h1)))

theorem seed1311 (r : Model) : Yes (asgn r) (seeds 1311) := by
  suffices h : Yes (asgn r) 0x10000000000000000000000000000000000000002004000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1311 = 0x10000000000000000000000000000000000000002004000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq137 r) (by decide)
  have h1 := neg h (eq34 r) (by decide)
  have h2 := pos h (eq39 r) (by decide)
  exact h2 (r.q.trans 6 5 1 h0 h1)

theorem seed1312 (r : Model) : Yes (asgn r) (seeds 1312) := by
  suffices h : Yes (asgn r) 0x10000000000000000000000000000000000000000000000000004200000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1312 = 0x10000000000000000000000000000000000000000000000000004200000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq137 r) (by decide)
  have h1 := neg h (eq15 r) (by decide)
  have h2 := pos h (eq12 r) (by decide)
  exact h2 (swap r 5 1 (r.q.mono 6 5 1 h0 (swap r 1 6 h1)))

theorem seed1313 (r : Model) : Yes (asgn r) (seeds 1313) := by
  suffices h : Yes (asgn r) 0x1000000000000000000000000001000000000000000000000010000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1313 = 0x1000000000000000000000000001000000000000000000000010000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq137 r) (by decide)
  have h1 := neg h (eq254 r) (by decide)
  have h2 := neg h (eq188 r) (by decide)
  exact r.q.route 6 5 1 h0 h1 h2

theorem seed1314 (r : Model) : Yes (asgn r) (seeds 1314) := by
  suffices h : Yes (asgn r) 0x10000000000000000000008400000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1314 = 0x10000000000000000000008400000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq137 r) (by decide)
  have h1 := neg h (eq75 r) (by decide)
  have h2 := pos h (eq77 r) (by decide)
  exact h2 (r.q.trans 6 5 2 h0 h1)

theorem seed1315 (r : Model) : Yes (asgn r) (seeds 1315) := by
  suffices h : Yes (asgn r) 0x10000000000000000000000000004800000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1315 = 0x10000000000000000000000000004800000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq137 r) (by decide)
  have h1 := neg h (eq64 r) (by decide)
  have h2 := pos h (eq62 r) (by decide)
  exact h2 (swap r 5 2 (r.q.mono 6 5 2 h0 (swap r 2 6 h1)))

theorem seed1316 (r : Model) : Yes (asgn r) (seeds 1316) := by
  suffices h : Yes (asgn r) 0x10000000000000000600000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1316 = 0x10000000000000000600000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq137 r) (by decide)
  have h1 := neg h (eq89 r) (by decide)
  have h2 := pos h (eq87 r) (by decide)
  exact h2 (swap r 5 3 (r.q.mono 6 5 3 h0 (swap r 3 6 h1)))

theorem seed1317 (r : Model) : Yes (asgn r) (seeds 1317) := by
  suffices h : Yes (asgn r) 0x10000000000180000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1317 = 0x10000000000180000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq137 r) (by decide)
  have h1 := neg h (eq111 r) (by decide)
  have h2 := pos h (eq109 r) (by decide)
  exact h2 (swap r 5 4 (r.q.mono 6 5 4 h0 (swap r 4 6 h1)))

theorem seed1318 (r : Model) : Yes (asgn r) (seeds 1318) := by
  suffices h : Yes (asgn r) 0x40010080000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1318 = 0x40010080000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq137 r) (by decide)
  have h1 := neg h (eq148 r) (by decide)
  have h2 := pos h (eq132 r) (by decide)
  exact h2 ((r.q.mono 6 5 7 h0 h1))

theorem seed1319 (r : Model) : Yes (asgn r) (seeds 1319) := by
  suffices h : Yes (asgn r) 0x400010800000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1319 = 0x400010800000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq137 r) (by decide)
  have h1 := neg h (eq150 r) (by decide)
  have h2 := pos h (eq134 r) (by decide)
  exact h2 ((r.q.mono 6 5 8 h0 h1))

theorem seed1320 (r : Model) : Yes (asgn r) (seeds 1320) := by
  suffices h : Yes (asgn r) 0x100000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1320 = 0x100000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq137 r) (by decide)
  have h1 := neg h (eq632 r) (by decide)
  have h2 := neg h (eq616 r) (by decide)
  exact r.q.route 6 5 8 h0 h1 h2

theorem seed1321 (r : Model) : Yes (asgn r) (seeds 1321) := by
  suffices h : Yes (asgn r) 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000010000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1321 = 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000010000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq632 r) (by decide)
  have h1 := neg h (eq168 r) (by decide)
  have h2 := neg h (eq41 r) (by decide)
  exact r.q.triangle 6 8 0 h0 h1 h2

theorem seed1322 (r : Model) : Yes (asgn r) (seeds 1322) := by
  suffices h : Yes (asgn r) 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000010 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1322 = 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000010 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq17 r) (by decide)
  have h1 := neg h (eq264 r) (by decide)
  have h2 := neg h (eq4 r) (by decide)
  exact r.q.route 7 0 1 h0 h1 h2

theorem seed1323 (r : Model) : Yes (asgn r) (seeds 1323) := by
  suffices h : Yes (asgn r) 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000040000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1323 = 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000040000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq17 r) (by decide)
  have h1 := neg h (eq365 r) (by decide)
  have h2 := neg h (eq57 r) (by decide)
  exact r.q.route 7 0 2 h0 h1 h2

theorem seed1324 (r : Model) : Yes (asgn r) (seeds 1324) := by
  suffices h : Yes (asgn r) 0x1000000000000000000000000000000800040000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1324 = 0x1000000000000000000000000000000800040000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq17 r) (by decide)
  have h1 := neg h (eq91 r) (by decide)
  have h2 := pos h (eq25 r) (by decide)
  exact h2 ((r.q.mono 7 0 3 h0 (swap r 3 7 h1)))

theorem seed1325 (r : Model) : Yes (asgn r) (seeds 1325) := by
  suffices h : Yes (asgn r) 0x1000000000000000000000000000000000080000040000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1325 = 0x1000000000000000000000000000000000080000040000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq17 r) (by decide)
  have h1 := neg h (eq113 r) (by decide)
  have h2 := pos h (eq30 r) (by decide)
  exact h2 ((r.q.mono 7 0 4 h0 (swap r 4 7 h1)))

theorem seed1326 (r : Model) : Yes (asgn r) (seeds 1326) := by
  suffices h : Yes (asgn r) 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000040000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1326 = 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000040000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq17 r) (by decide)
  have h1 := neg h (eq538 r) (by decide)
  have h2 := neg h (eq107 r) (by decide)
  exact r.q.route 7 0 4 h0 h1 h2

theorem seed1327 (r : Model) : Yes (asgn r) (seeds 1327) := by
  suffices h : Yes (asgn r) 0x40000000000000000000000000000000000000020000000040000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1327 = 0x40000000000000000000000000000000000000020000000040000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq17 r) (by decide)
  have h1 := neg h (eq132 r) (by decide)
  have h2 := pos h (eq35 r) (by decide)
  exact h2 ((r.q.mono 7 0 5 h0 (swap r 5 7 h1)))

theorem seed1328 (r : Model) : Yes (asgn r) (seeds 1328) := by
  suffices h : Yes (asgn r) 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000040000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1328 = 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000040000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq17 r) (by decide)
  have h1 := neg h (eq611 r) (by decide)
  have h2 := neg h (eq127 r) (by decide)
  exact r.q.route 7 0 5 h0 h1 h2

theorem seed1329 (r : Model) : Yes (asgn r) (seeds 1329) := by
  suffices h : Yes (asgn r) 0x40000000000000000000000000000000000000000008000000000040000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1329 = 0x40000000000000000000000000000000000000000008000000000040000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq17 r) (by decide)
  have h1 := neg h (eq148 r) (by decide)
  have h2 := pos h (eq40 r) (by decide)
  exact h2 ((r.q.mono 7 0 6 h0 (swap r 6 7 h1)))

theorem seed1331 (r : Model) : Yes (asgn r) (seeds 1331) := by
  suffices h : Yes (asgn r) 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1331 = 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq1918 r) (by decide)
  have h1 := pos h (eq163 r) (by decide)
  exact h1 h0.2.2

theorem seed1333 (r : Model) : Yes (asgn r) (seeds 1333) := by
  suffices h : Yes (asgn r) 0x1000000000000000000000000000000000000000000000800000000000000040000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1333 = 0x1000000000000000000000000000000000000000000000800000000000000040000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq17 r) (by decide)
  have h1 := neg h (eq163 r) (by decide)
  have h2 := pos h (eq50 r) (by decide)
  exact h2 ((r.q.mono 7 0 8 h0 h1))

theorem seed1334 (r : Model) : Yes (asgn r) (seeds 1334) := by
  suffices h : Yes (asgn r) 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000040000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1334 = 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000040000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq17 r) (by decide)
  have h1 := neg h (eq689 r) (by decide)
  have h2 := neg h (eq168 r) (by decide)
  exact r.q.route 7 0 8 h0 h1 h2

theorem seed1335 (r : Model) : Yes (asgn r) (seeds 1335) := by
  suffices h : Yes (asgn r) 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000001000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1335 = 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000001000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq158 r) (by decide)
  have h1 := neg h (eq51 r) (by decide)
  have h2 := neg h (eq724 r) (by decide)
  exact r.q.triangle 7 0 8 h0 h1 h2

theorem seed1337 (r : Model) : Yes (asgn r) (seeds 1337) := by
  suffices h : Yes (asgn r) 0x4000000000000000000000000000000000000000000000400000000000000000001 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1337 = 0x4000000000000000000000000000000000000000000000400000000000000000001 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq44 r) (by decide)
  have h1 := neg h (eq158 r) (by decide)
  have h2 := neg h (eq2 r) (by decide)
  exact r.q.route 7 1 0 h0 h1 h2

theorem seed1338 (r : Model) : Yes (asgn r) (seeds 1338) := by
  suffices h : Yes (asgn r) 0x100000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000400000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1338 = 0x100000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000400000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq44 r) (by decide)
  have h1 := neg h (eq365 r) (by decide)
  have h2 := neg h (eq203 r) (by decide)
  exact r.q.route 7 1 2 h0 h1 h2

theorem seed1339 (r : Model) : Yes (asgn r) (seeds 1339) := by
  suffices h : Yes (asgn r) 0x1000000000000000000000400000000000000000200 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1339 = 0x1000000000000000000000400000000000000000200 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq44 r) (by decide)
  have h1 := neg h (eq91 r) (by decide)
  have h2 := pos h (eq6 r) (by decide)
  exact h2 ((r.q.mono 7 1 3 h0 (swap r 3 7 h1)))

theorem seed1340 (r : Model) : Yes (asgn r) (seeds 1340) := by
  suffices h : Yes (asgn r) 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1340 = 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq44 r) (by decide)
  have h1 := neg h (eq456 r) (by decide)
  have h2 := neg h (eq218 r) (by decide)
  exact r.q.route 7 1 3 h0 h1 h2

theorem seed1341 (r : Model) : Yes (asgn r) (seeds 1341) := by
  suffices h : Yes (asgn r) 0x1000000000000000000000000000400000000000000008000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1341 = 0x1000000000000000000000000000400000000000000008000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq44 r) (by decide)
  have h1 := neg h (eq113 r) (by decide)
  have h2 := pos h (eq9 r) (by decide)
  exact h2 ((r.q.mono 7 1 4 h0 (swap r 4 7 h1)))

theorem seed1342 (r : Model) : Yes (asgn r) (seeds 1342) := by
  suffices h : Yes (asgn r) 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1342 = 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq44 r) (by decide)
  have h1 := neg h (eq538 r) (by decide)
  have h2 := neg h (eq231 r) (by decide)
  exact r.q.route 7 1 4 h0 h1 h2

theorem seed1343 (r : Model) : Yes (asgn r) (seeds 1343) := by
  suffices h : Yes (asgn r) 0x40000000000000000000000000000000000400000000000000200000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1343 = 0x40000000000000000000000000000000000400000000000000200000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq44 r) (by decide)
  have h1 := neg h (eq132 r) (by decide)
  have h2 := pos h (eq12 r) (by decide)
  exact h2 ((r.q.mono 7 1 5 h0 (swap r 5 7 h1)))

theorem seed1344 (r : Model) : Yes (asgn r) (seeds 1344) := by
  suffices h : Yes (asgn r) 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1344 = 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq44 r) (by decide)
  have h1 := neg h (eq611 r) (by decide)
  have h2 := neg h (eq243 r) (by decide)
  exact r.q.route 7 1 5 h0 h1 h2

theorem seed1345 (r : Model) : Yes (asgn r) (seeds 1345) := by
  suffices h : Yes (asgn r) 0x40000000000000000000000000000000000000000400000000000008000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1345 = 0x40000000000000000000000000000000000000000400000000000008000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq44 r) (by decide)
  have h1 := neg h (eq148 r) (by decide)
  have h2 := pos h (eq15 r) (by decide)
  exact h2 ((r.q.mono 7 1 6 h0 (swap r 6 7 h1)))

theorem seed1346 (r : Model) : Yes (asgn r) (seeds 1346) := by
  suffices h : Yes (asgn r) 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1346 = 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq44 r) (by decide)
  have h1 := neg h (eq675 r) (by decide)
  have h2 := neg h (eq254 r) (by decide)
  exact r.q.route 7 1 6 h0 h1 h2

theorem seed1347 (r : Model) : Yes (asgn r) (seeds 1347) := by
  suffices h : Yes (asgn r) 0x1000000000000000000000000000000000000000000000000400000000008000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1347 = 0x1000000000000000000000000000000000000000000000000400000000008000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq44 r) (by decide)
  have h1 := neg h (eq163 r) (by decide)
  have h2 := pos h (eq21 r) (by decide)
  exact h2 ((r.q.mono 7 1 8 h0 h1))

theorem seed1348 (r : Model) : Yes (asgn r) (seeds 1348) := by
  suffices h : Yes (asgn r) 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1348 = 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq44 r) (by decide)
  have h1 := neg h (eq689 r) (by decide)
  have h2 := neg h (eq272 r) (by decide)
  exact r.q.route 7 1 8 h0 h1 h2

theorem seed1349 (r : Model) : Yes (asgn r) (seeds 1349) := by
  suffices h : Yes (asgn r) 0x4000000000000000000000000000040000000000100000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1349 = 0x4000000000000000000000000000040000000000100000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq79 r) (by decide)
  have h1 := neg h (eq158 r) (by decide)
  have h2 := neg h (eq55 r) (by decide)
  exact r.q.route 7 2 0 h0 h1 h2

theorem seed1350 (r : Model) : Yes (asgn r) (seeds 1350) := by
  suffices h : Yes (asgn r) 0x40000000000000000000000004000000000000000000000000000000000000000000000000040000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1350 = 0x40000000000000000000000004000000000000000000000000000000000000000000000000040000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq79 r) (by decide)
  have h1 := neg h (eq264 r) (by decide)
  have h2 := neg h (eq201 r) (by decide)
  exact r.q.route 7 2 1 h0 h1 h2

theorem seed1351 (r : Model) : Yes (asgn r) (seeds 1351) := by
  suffices h : Yes (asgn r) 0x1000040000000008000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1351 = 0x1000040000000008000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq79 r) (by decide)
  have h1 := neg h (eq91 r) (by decide)
  have h2 := pos h (eq58 r) (by decide)
  exact h2 ((r.q.mono 7 2 3 h0 (swap r 3 7 h1)))

theorem seed1352 (r : Model) : Yes (asgn r) (seeds 1352) := by
  suffices h : Yes (asgn r) 0x1000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1352 = 0x1000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq79 r) (by decide)
  have h1 := neg h (eq456 r) (by decide)
  have h2 := neg h (eq319 r) (by decide)
  exact r.q.route 7 2 3 h0 h1 h2

theorem seed1353 (r : Model) : Yes (asgn r) (seeds 1353) := by
  suffices h : Yes (asgn r) 0x1000000000040000000080000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1353 = 0x1000000000040000000080000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq79 r) (by decide)
  have h1 := neg h (eq113 r) (by decide)
  have h2 := pos h (eq60 r) (by decide)
  exact h2 ((r.q.mono 7 2 4 h0 (swap r 4 7 h1)))

theorem seed1354 (r : Model) : Yes (asgn r) (seeds 1354) := by
  suffices h : Yes (asgn r) 0x100000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1354 = 0x100000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq79 r) (by decide)
  have h1 := neg h (eq538 r) (by decide)
  have h2 := neg h (eq332 r) (by decide)
  exact r.q.route 7 2 4 h0 h1 h2

theorem seed1355 (r : Model) : Yes (asgn r) (seeds 1355) := by
  suffices h : Yes (asgn r) 0x40000000000000000040000000800000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1355 = 0x40000000000000000040000000800000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq79 r) (by decide)
  have h1 := neg h (eq132 r) (by decide)
  have h2 := pos h (eq62 r) (by decide)
  exact h2 ((r.q.mono 7 2 5 h0 (swap r 5 7 h1)))

theorem seed1356 (r : Model) : Yes (asgn r) (seeds 1356) := by
  suffices h : Yes (asgn r) 0x40000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1356 = 0x40000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq79 r) (by decide)
  have h1 := neg h (eq611 r) (by decide)
  have h2 := neg h (eq344 r) (by decide)
  exact r.q.route 7 2 5 h0 h1 h2

theorem seed1357 (r : Model) : Yes (asgn r) (seeds 1357) := by
  suffices h : Yes (asgn r) 0x40000000000000000000000040000008000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1357 = 0x40000000000000000000000040000008000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq79 r) (by decide)
  have h1 := neg h (eq148 r) (by decide)
  have h2 := pos h (eq64 r) (by decide)
  exact h2 ((r.q.mono 7 2 6 h0 (swap r 6 7 h1)))

theorem seed1358 (r : Model) : Yes (asgn r) (seeds 1358) := by
  suffices h : Yes (asgn r) 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1358 = 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq79 r) (by decide)
  have h1 := neg h (eq675 r) (by decide)
  have h2 := neg h (eq355 r) (by decide)
  exact r.q.route 7 2 6 h0 h1 h2

theorem seed1359 (r : Model) : Yes (asgn r) (seeds 1359) := by
  suffices h : Yes (asgn r) 0x1000000000000000000000000000000040000800000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1359 = 0x1000000000000000000000000000000040000800000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq79 r) (by decide)
  have h1 := neg h (eq163 r) (by decide)
  have h2 := pos h (eq68 r) (by decide)
  exact h2 ((r.q.mono 7 2 8 h0 h1))

theorem seed1360 (r : Model) : Yes (asgn r) (seeds 1360) := by
  suffices h : Yes (asgn r) 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1360 = 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq79 r) (by decide)
  have h1 := neg h (eq689 r) (by decide)
  have h2 := neg h (eq373 r) (by decide)
  exact r.q.route 7 2 8 h0 h1 h2

theorem seed1361 (r : Model) : Yes (asgn r) (seeds 1361) := by
  suffices h : Yes (asgn r) 0x400000000000000000000001000000000800000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1361 = 0x400000000000000000000001000000000800000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq102 r) (by decide)
  have h1 := neg h (eq45 r) (by decide)
  have h2 := pos h (eq25 r) (by decide)
  exact h2 (swap r 3 0 (r.q.mono 7 3 0 h0 (swap r 0 7 h1)))

theorem seed1362 (r : Model) : Yes (asgn r) (seeds 1362) := by
  suffices h : Yes (asgn r) 0x10000000000000000000000000000000000000000000080001000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1362 = 0x10000000000000000000000000000000000000000000080001000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq122 r) (by decide)
  have h1 := neg h (eq8 r) (by decide)
  have h2 := pos h (eq17 r) (by decide)
  exact h2 (r.q.trans 7 4 0 h0 h1)

theorem seed1363 (r : Model) : Yes (asgn r) (seeds 1363) := by
  suffices h : Yes (asgn r) 0x10000000000000000000000000000001000000080000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1363 = 0x10000000000000000000000000000001000000080000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq122 r) (by decide)
  have h1 := neg h (eq45 r) (by decide)
  have h2 := pos h (eq30 r) (by decide)
  exact h2 (swap r 4 0 (r.q.mono 7 4 0 h0 (swap r 0 7 h1)))

theorem seed1364 (r : Model) : Yes (asgn r) (seeds 1364) := by
  suffices h : Yes (asgn r) 0x10000000000000000000000000000000000000000000100008000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1364 = 0x10000000000000000000000000000000000000000000100008000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq122 r) (by decide)
  have h1 := neg h (eq18 r) (by decide)
  have h2 := pos h (eq9 r) (by decide)
  exact h2 (swap r 4 1 (r.q.mono 7 4 1 h0 (swap r 1 7 h1)))

theorem seed1365 (r : Model) : Yes (asgn r) (seeds 1365) := by
  suffices h : Yes (asgn r) 0x10000000000000080040000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1365 = 0x10000000000000080040000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq122 r) (by decide)
  have h1 := neg h (eq73 r) (by decide)
  have h2 := pos h (eq79 r) (by decide)
  exact h2 (r.q.trans 7 4 2 h0 h1)

theorem seed1366 (r : Model) : Yes (asgn r) (seeds 1366) := by
  suffices h : Yes (asgn r) 0x40000000000000000000000000000000000001000020000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1366 = 0x40000000000000000000000000000000000001000020000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq139 r) (by decide)
  have h1 := neg h (eq45 r) (by decide)
  have h2 := pos h (eq35 r) (by decide)
  exact h2 (swap r 5 0 (r.q.mono 7 5 0 h0 (swap r 0 7 h1)))

theorem seed1367 (r : Model) : Yes (asgn r) (seeds 1367) := by
  suffices h : Yes (asgn r) 0x40000000000000000000000000000000000000800004000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1367 = 0x40000000000000000000000000000000000000800004000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq139 r) (by decide)
  have h1 := neg h (eq34 r) (by decide)
  have h2 := pos h (eq44 r) (by decide)
  exact h2 (r.q.trans 7 5 1 h0 h1)

theorem seed1368 (r : Model) : Yes (asgn r) (seeds 1368) := by
  suffices h : Yes (asgn r) 0x40000000000000000000000000000000000000000000000000100200000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1368 = 0x40000000000000000000000000000000000000000000000000100200000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq139 r) (by decide)
  have h1 := neg h (eq18 r) (by decide)
  have h2 := pos h (eq12 r) (by decide)
  exact h2 (swap r 5 1 (r.q.mono 7 5 1 h0 (swap r 1 7 h1)))

theorem seed1369 (r : Model) : Yes (asgn r) (seeds 1369) := by
  suffices h : Yes (asgn r) 0x40000000000000000000080400000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1369 = 0x40000000000000000000080400000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq139 r) (by decide)
  have h1 := neg h (eq75 r) (by decide)
  have h2 := pos h (eq79 r) (by decide)
  exact h2 (r.q.trans 7 5 2 h0 h1)

theorem seed1370 (r : Model) : Yes (asgn r) (seeds 1370) := by
  suffices h : Yes (asgn r) 0x10000000000000000000000000000000000000000000000000000000081000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1370 = 0x10000000000000000000000000000000000000000000000000000000081000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq153 r) (by decide)
  have h1 := neg h (eq14 r) (by decide)
  have h2 := pos h (eq17 r) (by decide)
  exact h2 (r.q.trans 7 6 0 h0 h1)

theorem seed1371 (r : Model) : Yes (asgn r) (seeds 1371) := by
  suffices h : Yes (asgn r) 0x10000000000000000000000000000000000000000001008000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1371 = 0x10000000000000000000000000000000000000000001008000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq153 r) (by decide)
  have h1 := neg h (eq45 r) (by decide)
  have h2 := pos h (eq40 r) (by decide)
  exact h2 (swap r 6 0 (r.q.mono 7 6 0 h0 (swap r 0 7 h1)))

theorem seed1372 (r : Model) : Yes (asgn r) (seeds 1372) := by
  suffices h : Yes (asgn r) 0x4010000000000000000000000000000000000000000000010000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1372 = 0x4010000000000000000000000000000000000000000000010000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq153 r) (by decide)
  have h1 := neg h (eq158 r) (by decide)
  have h2 := neg h (eq41 r) (by decide)
  exact r.q.route 7 6 0 h0 h1 h2

theorem seed1373 (r : Model) : Yes (asgn r) (seeds 1373) := by
  suffices h : Yes (asgn r) 0x10000000000000000000000000000000000000000000801000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1373 = 0x10000000000000000000000000000000000000000000801000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq153 r) (by decide)
  have h1 := neg h (eq39 r) (by decide)
  have h2 := pos h (eq44 r) (by decide)
  exact h2 (r.q.trans 7 6 1 h0 h1)

theorem seed1374 (r : Model) : Yes (asgn r) (seeds 1374) := by
  suffices h : Yes (asgn r) 0x10000000000000000000000000000000000000000000000000000000108000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1374 = 0x10000000000000000000000000000000000000000000000000000000108000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq153 r) (by decide)
  have h1 := neg h (eq18 r) (by decide)
  have h2 := pos h (eq15 r) (by decide)
  exact h2 (swap r 6 1 (r.q.mono 7 6 1 h0 (swap r 1 7 h1)))

theorem seed1375 (r : Model) : Yes (asgn r) (seeds 1375) := by
  suffices h : Yes (asgn r) 0x10000000000000000000000000084000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1375 = 0x10000000000000000000000000084000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq153 r) (by decide)
  have h1 := neg h (eq77 r) (by decide)
  have h2 := pos h (eq79 r) (by decide)
  exact h2 (r.q.trans 7 6 2 h0 h1)

theorem seed1376 (r : Model) : Yes (asgn r) (seeds 1376) := by
  suffices h : Yes (asgn r) 0x10000000000000000000000000000000048000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1376 = 0x10000000000000000000000000000000048000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq153 r) (by decide)
  have h1 := neg h (eq66 r) (by decide)
  have h2 := pos h (eq64 r) (by decide)
  exact h2 (swap r 6 2 (r.q.mono 7 6 2 h0 (swap r 2 7 h1)))

theorem seed1377 (r : Model) : Yes (asgn r) (seeds 1377) := by
  suffices h : Yes (asgn r) 0x10000000000000000000001800000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1377 = 0x10000000000000000000001800000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq153 r) (by decide)
  have h1 := neg h (eq91 r) (by decide)
  have h2 := pos h (eq89 r) (by decide)
  exact h2 (swap r 6 3 (r.q.mono 7 6 3 h0 (swap r 3 7 h1)))

theorem seed1378 (r : Model) : Yes (asgn r) (seeds 1378) := by
  suffices h : Yes (asgn r) 0x10000000000000001200000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1378 = 0x10000000000000001200000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq153 r) (by decide)
  have h1 := neg h (eq113 r) (by decide)
  have h2 := pos h (eq111 r) (by decide)
  exact h2 (swap r 6 4 (r.q.mono 7 6 4 h0 (swap r 4 7 h1)))

theorem seed1379 (r : Model) : Yes (asgn r) (seeds 1379) := by
  suffices h : Yes (asgn r) 0x10000000060000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1379 = 0x10000000060000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq153 r) (by decide)
  have h1 := neg h (eq132 r) (by decide)
  have h2 := pos h (eq130 r) (by decide)
  exact h2 (swap r 6 5 (r.q.mono 7 6 5 h0 (swap r 5 7 h1)))

theorem seed1380 (r : Model) : Yes (asgn r) (seeds 1380) := by
  suffices h : Yes (asgn r) 0x1000010800000000000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1380 = 0x1000010800000000000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq153 r) (by decide)
  have h1 := neg h (eq163 r) (by decide)
  have h2 := pos h (eq150 r) (by decide)
  exact h2 ((r.q.mono 7 6 8 h0 h1))

theorem seed1381 (r : Model) : Yes (asgn r) (seeds 1381) := by
  suffices h : Yes (asgn r) 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000004000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1381 = 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000004000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq689 r) (by decide)
  have h1 := neg h (eq168 r) (by decide)
  have h2 := neg h (eq46 r) (by decide)
  exact r.q.triangle 7 8 0 h0 h1 h2

theorem seed1382 (r : Model) : Yes (asgn r) (seeds 1382) := by
  suffices h : Yes (asgn r) 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000010 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1382 = 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000010 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq20 r) (by decide)
  have h1 := neg h (eq272 r) (by decide)
  have h2 := neg h (eq4 r) (by decide)
  exact r.q.route 8 0 1 h0 h1 h2

theorem seed1384 (r : Model) : Yes (asgn r) (seeds 1384) := by
  suffices h : Yes (asgn r) 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000001000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1384 = 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000001000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq20 r) (by decide)
  have h1 := neg h (eq373 r) (by decide)
  have h2 := neg h (eq57 r) (by decide)
  exact r.q.route 8 0 2 h0 h1 h2

theorem seed1386 (r : Model) : Yes (asgn r) (seeds 1386) := by
  suffices h : Yes (asgn r) 0x4000000000000000000000000000000801000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1386 = 0x4000000000000000000000000000000801000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq20 r) (by decide)
  have h1 := neg h (eq93 r) (by decide)
  have h2 := pos h (eq25 r) (by decide)
  exact h2 ((r.q.mono 8 0 3 h0 (swap r 3 8 h1)))

theorem seed1387 (r : Model) : Yes (asgn r) (seeds 1387) := by
  suffices h : Yes (asgn r) 0x10000000000000000000000000000000000080001000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1387 = 0x10000000000000000000000000000000000080001000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq20 r) (by decide)
  have h1 := neg h (eq115 r) (by decide)
  have h2 := pos h (eq30 r) (by decide)
  exact h2 ((r.q.mono 8 0 4 h0 (swap r 4 8 h1)))

theorem seed1389 (r : Model) : Yes (asgn r) (seeds 1389) := by
  suffices h : Yes (asgn r) 0x400000000000000000000000000000000000000020000001000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1389 = 0x400000000000000000000000000000000000000020000001000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq20 r) (by decide)
  have h1 := neg h (eq134 r) (by decide)
  have h2 := pos h (eq35 r) (by decide)
  exact h2 ((r.q.mono 8 0 5 h0 (swap r 5 8 h1)))

theorem seed1390 (r : Model) : Yes (asgn r) (seeds 1390) := by
  suffices h : Yes (asgn r) 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000001000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1390 = 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000001000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq20 r) (by decide)
  have h1 := neg h (eq616 r) (by decide)
  have h2 := neg h (eq127 r) (by decide)
  exact r.q.route 8 0 5 h0 h1 h2

theorem seed1392 (r : Model) : Yes (asgn r) (seeds 1392) := by
  suffices h : Yes (asgn r) 0x400000000000000000000000000000000000000000008000000001000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1392 = 0x400000000000000000000000000000000000000000008000000001000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq20 r) (by decide)
  have h1 := neg h (eq150 r) (by decide)
  have h2 := pos h (eq40 r) (by decide)
  exact h2 ((r.q.mono 8 0 6 h0 (swap r 6 8 h1)))

theorem seed1393 (r : Model) : Yes (asgn r) (seeds 1393) := by
  suffices h : Yes (asgn r) 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000001000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1393 = 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000001000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq20 r) (by decide)
  have h1 := neg h (eq678 r) (by decide)
  have h2 := neg h (eq144 r) (by decide)
  exact r.q.route 8 0 6 h0 h1 h2

theorem seed1395 (r : Model) : Yes (asgn r) (seeds 1395) := by
  suffices h : Yes (asgn r) 0x1000000000000000000000000000000000000000000000002000000000001000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1395 = 0x1000000000000000000000000000000000000000000000002000000000001000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq20 r) (by decide)
  have h1 := neg h (eq163 r) (by decide)
  have h2 := pos h (eq45 r) (by decide)
  exact h2 ((r.q.mono 8 0 7 h0 (swap r 7 8 h1)))

theorem seed1397 (r : Model) : Yes (asgn r) (seeds 1397) := by
  suffices h : Yes (asgn r) 0x400000000000000000000000000000000000000000000000100000000000000000000001 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1397 = 0x400000000000000000000000000000000000000000000000100000000000000000000001 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq49 r) (by decide)
  have h1 := neg h (eq168 r) (by decide)
  have h2 := neg h (eq2 r) (by decide)
  exact r.q.route 8 1 0 h0 h1 h2

theorem seed1398 (r : Model) : Yes (asgn r) (seeds 1398) := by
  suffices h : Yes (asgn r) 0x40000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000100000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1398 = 0x40000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000100000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq49 r) (by decide)
  have h1 := neg h (eq373 r) (by decide)
  have h2 := neg h (eq203 r) (by decide)
  exact r.q.route 8 1 2 h0 h1 h2

theorem seed1399 (r : Model) : Yes (asgn r) (seeds 1399) := by
  suffices h : Yes (asgn r) 0x4000000000000000000100000000000000000000200 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1399 = 0x4000000000000000000100000000000000000000200 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq49 r) (by decide)
  have h1 := neg h (eq93 r) (by decide)
  have h2 := pos h (eq6 r) (by decide)
  exact h2 ((r.q.mono 8 1 3 h0 (swap r 3 8 h1)))

theorem seed1400 (r : Model) : Yes (asgn r) (seeds 1400) := by
  suffices h : Yes (asgn r) 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1400 = 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq49 r) (by decide)
  have h1 := neg h (eq463 r) (by decide)
  have h2 := neg h (eq218 r) (by decide)
  exact r.q.route 8 1 3 h0 h1 h2

theorem seed1402 (r : Model) : Yes (asgn r) (seeds 1402) := by
  suffices h : Yes (asgn r) 0x10000000000000000000000000100000000000000000008000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1402 = 0x10000000000000000000000000100000000000000000008000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq49 r) (by decide)
  have h1 := neg h (eq115 r) (by decide)
  have h2 := pos h (eq9 r) (by decide)
  exact h2 ((r.q.mono 8 1 4 h0 (swap r 4 8 h1)))

theorem seed1403 (r : Model) : Yes (asgn r) (seeds 1403) := by
  suffices h : Yes (asgn r) 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1403 = 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq49 r) (by decide)
  have h1 := neg h (eq544 r) (by decide)
  have h2 := neg h (eq231 r) (by decide)
  exact r.q.route 8 1 4 h0 h1 h2

theorem seed1405 (r : Model) : Yes (asgn r) (seeds 1405) := by
  suffices h : Yes (asgn r) 0x400000000000000000000000000000000100000000000000000200000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1405 = 0x400000000000000000000000000000000100000000000000000200000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq49 r) (by decide)
  have h1 := neg h (eq134 r) (by decide)
  have h2 := pos h (eq12 r) (by decide)
  exact h2 ((r.q.mono 8 1 5 h0 (swap r 5 8 h1)))

theorem seed1406 (r : Model) : Yes (asgn r) (seeds 1406) := by
  suffices h : Yes (asgn r) 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1406 = 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq49 r) (by decide)
  have h1 := neg h (eq616 r) (by decide)
  have h2 := neg h (eq243 r) (by decide)
  exact r.q.route 8 1 5 h0 h1 h2

theorem seed1408 (r : Model) : Yes (asgn r) (seeds 1408) := by
  suffices h : Yes (asgn r) 0x400000000000000000000000000000000000000100000000000000008000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1408 = 0x400000000000000000000000000000000000000100000000000000008000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq49 r) (by decide)
  have h1 := neg h (eq150 r) (by decide)
  have h2 := pos h (eq15 r) (by decide)
  exact h2 ((r.q.mono 8 1 6 h0 (swap r 6 8 h1)))

theorem seed1409 (r : Model) : Yes (asgn r) (seeds 1409) := by
  suffices h : Yes (asgn r) 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1409 = 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq49 r) (by decide)
  have h1 := neg h (eq678 r) (by decide)
  have h2 := neg h (eq254 r) (by decide)
  exact r.q.route 8 1 6 h0 h1 h2

theorem seed1411 (r : Model) : Yes (asgn r) (seeds 1411) := by
  suffices h : Yes (asgn r) 0x1000000000000000000000000000000000000000000000100000000000000200000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1411 = 0x1000000000000000000000000000000000000000000000100000000000000200000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq49 r) (by decide)
  have h1 := neg h (eq163 r) (by decide)
  have h2 := pos h (eq18 r) (by decide)
  exact h2 ((r.q.mono 8 1 7 h0 (swap r 7 8 h1)))

theorem seed1412 (r : Model) : Yes (asgn r) (seeds 1412) := by
  suffices h : Yes (asgn r) 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1412 = 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq49 r) (by decide)
  have h1 := neg h (eq724 r) (by decide)
  have h2 := neg h (eq264 r) (by decide)
  exact r.q.route 8 1 7 h0 h1 h2

theorem seed1413 (r : Model) : Yes (asgn r) (seeds 1413) := by
  suffices h : Yes (asgn r) 0x400000000000000000000000000000000400000000000100000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1413 = 0x400000000000000000000000000000000400000000000100000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq81 r) (by decide)
  have h1 := neg h (eq168 r) (by decide)
  have h2 := neg h (eq55 r) (by decide)
  exact r.q.route 8 2 0 h0 h1 h2

theorem seed1414 (r : Model) : Yes (asgn r) (seeds 1414) := by
  suffices h : Yes (asgn r) 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001001000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1414 = 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001001000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq373 r) (by decide)
  have h1 := neg h (eq57 r) (by decide)
  have h2 := neg h (eq51 r) (by decide)
  exact r.q.triangle 8 2 0 h0 h1 h2

theorem seed1415 (r : Model) : Yes (asgn r) (seeds 1415) := by
  suffices h : Yes (asgn r) 0x400000000000000000000000000004000000000000000000000000000000000000000000000000400000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1415 = 0x400000000000000000000000000004000000000000000000000000000000000000000000000000400000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq81 r) (by decide)
  have h1 := neg h (eq272 r) (by decide)
  have h2 := neg h (eq201 r) (by decide)
  exact r.q.route 8 2 1 h0 h1 h2

theorem seed1416 (r : Model) : Yes (asgn r) (seeds 1416) := by
  suffices h : Yes (asgn r) 0x4000400000000008000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1416 = 0x4000400000000008000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq81 r) (by decide)
  have h1 := neg h (eq93 r) (by decide)
  have h2 := pos h (eq58 r) (by decide)
  exact h2 ((r.q.mono 8 2 3 h0 (swap r 3 8 h1)))

theorem seed1417 (r : Model) : Yes (asgn r) (seeds 1417) := by
  suffices h : Yes (asgn r) 0x10000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1417 = 0x10000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq81 r) (by decide)
  have h1 := neg h (eq463 r) (by decide)
  have h2 := neg h (eq319 r) (by decide)
  exact r.q.route 8 2 3 h0 h1 h2

theorem seed1419 (r : Model) : Yes (asgn r) (seeds 1419) := by
  suffices h : Yes (asgn r) 0x10000000000400000000080000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1419 = 0x10000000000400000000080000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq81 r) (by decide)
  have h1 := neg h (eq115 r) (by decide)
  have h2 := pos h (eq60 r) (by decide)
  exact h2 ((r.q.mono 8 2 4 h0 (swap r 4 8 h1)))

theorem seed1420 (r : Model) : Yes (asgn r) (seeds 1420) := by
  suffices h : Yes (asgn r) 0x4000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1420 = 0x4000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq81 r) (by decide)
  have h1 := neg h (eq544 r) (by decide)
  have h2 := neg h (eq332 r) (by decide)
  exact r.q.route 8 2 4 h0 h1 h2

theorem seed1422 (r : Model) : Yes (asgn r) (seeds 1422) := by
  suffices h : Yes (asgn r) 0x400000000000000000400000000800000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1422 = 0x400000000000000000400000000800000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq81 r) (by decide)
  have h1 := neg h (eq134 r) (by decide)
  have h2 := pos h (eq62 r) (by decide)
  exact h2 ((r.q.mono 8 2 5 h0 (swap r 5 8 h1)))

theorem seed1423 (r : Model) : Yes (asgn r) (seeds 1423) := by
  suffices h : Yes (asgn r) 0x100000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1423 = 0x100000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq81 r) (by decide)
  have h1 := neg h (eq616 r) (by decide)
  have h2 := neg h (eq344 r) (by decide)
  exact r.q.route 8 2 5 h0 h1 h2

theorem seed1425 (r : Model) : Yes (asgn r) (seeds 1425) := by
  suffices h : Yes (asgn r) 0x400000000000000000000000400000008000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1425 = 0x400000000000000000000000400000008000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq81 r) (by decide)
  have h1 := neg h (eq150 r) (by decide)
  have h2 := pos h (eq64 r) (by decide)
  exact h2 ((r.q.mono 8 2 6 h0 (swap r 6 8 h1)))

theorem seed1426 (r : Model) : Yes (asgn r) (seeds 1426) := by
  suffices h : Yes (asgn r) 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1426 = 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq81 r) (by decide)
  have h1 := neg h (eq678 r) (by decide)
  have h2 := neg h (eq355 r) (by decide)
  exact r.q.route 8 2 6 h0 h1 h2

theorem seed1427 (r : Model) : Yes (asgn r) (seeds 1427) := by
  suffices h : Yes (asgn r) 0x1000000000000000000000000000000400000080000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1427 = 0x1000000000000000000000000000000400000080000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq81 r) (by decide)
  have h1 := neg h (eq163 r) (by decide)
  have h2 := pos h (eq66 r) (by decide)
  exact h2 ((r.q.mono 8 2 7 h0 (swap r 7 8 h1)))

theorem seed1428 (r : Model) : Yes (asgn r) (seeds 1428) := by
  suffices h : Yes (asgn r) 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1428 = 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq81 r) (by decide)
  have h1 := neg h (eq724 r) (by decide)
  have h2 := neg h (eq365 r) (by decide)
  exact r.q.route 8 2 7 h0 h1 h2

theorem seed1429 (r : Model) : Yes (asgn r) (seeds 1429) := by
  suffices h : Yes (asgn r) 0x1000000000000000000000400000000000800000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1429 = 0x1000000000000000000000400000000000800000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq104 r) (by decide)
  have h1 := neg h (eq50 r) (by decide)
  have h2 := pos h (eq25 r) (by decide)
  exact h2 (swap r 3 0 (r.q.mono 8 3 0 h0 (swap r 0 8 h1)))

theorem seed1431 (r : Model) : Yes (asgn r) (seeds 1431) := by
  suffices h : Yes (asgn r) 0x100000000000000000000000000000000000400000020000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1431 = 0x100000000000000000000000000000000000400000020000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq141 r) (by decide)
  have h1 := neg h (eq50 r) (by decide)
  have h2 := pos h (eq35 r) (by decide)
  exact h2 (swap r 5 0 (r.q.mono 8 5 0 h0 (swap r 0 8 h1)))

theorem seed1432 (r : Model) : Yes (asgn r) (seeds 1432) := by
  suffices h : Yes (asgn r) 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000001000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1432 = 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000001000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq616 r) (by decide)
  have h1 := neg h (eq127 r) (by decide)
  have h2 := neg h (eq51 r) (by decide)
  exact r.q.triangle 8 5 0 h0 h1 h2

theorem seed1433 (r : Model) : Yes (asgn r) (seeds 1433) := by
  suffices h : Yes (asgn r) 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1433 = 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq2163 r) (by decide)
  have h1 := pos h (eq5 r) (by decide)
  exact h1 h0.2.1

theorem seed1434 (r : Model) : Yes (asgn r) (seeds 1434) := by
  suffices h : Yes (asgn r) 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1434 = 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq2164 r) (by decide)
  have h1 := pos h (eq8 r) (by decide)
  exact h1 h0.2.1

theorem seed1435 (r : Model) : Yes (asgn r) (seeds 1435) := by
  suffices h : Yes (asgn r) 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1435 = 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq2165 r) (by decide)
  have h1 := pos h (eq134 r) (by decide)
  exact h1 h0.2.2

theorem seed1436 (r : Model) : Yes (asgn r) (seeds 1436) := by
  suffices h : Yes (asgn r) 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1436 = 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq2166 r) (by decide)
  have h1 := pos h (eq17 r) (by decide)
  exact h1 h0.2.1

theorem seed1438 (r : Model) : Yes (asgn r) (seeds 1438) := by
  suffices h : Yes (asgn r) 0x100000000000000000000000000000000000000000000000000000004008000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1438 = 0x100000000000000000000000000000000000000000000000000000004008000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq155 r) (by decide)
  have h1 := neg h (eq21 r) (by decide)
  have h2 := pos h (eq15 r) (by decide)
  exact h2 (swap r 6 1 (r.q.mono 8 6 1 h0 (swap r 1 8 h1)))

theorem seed1439 (r : Model) : Yes (asgn r) (seeds 1439) := by
  suffices h : Yes (asgn r) 0x100000000000000000000004800000000000000000000000000000000000000000 from Eq.mpr (congrArg (Yes (asgn r)) (show seeds 1439 = 0x100000000000000000000004800000000000000000000000000000000000000000 by decide +kernel)) h
  apply Classical.byContradiction
  intro h
  have h0 := neg h (eq155 r) (by decide)
  have h1 := neg h (eq93 r) (by decide)
  have h2 := pos h (eq89 r) (by decide)
  exact h2 (swap r 6 3 (r.q.mono 8 6 3 h0 (swap r 3 8 h1)))

end NineSAT
