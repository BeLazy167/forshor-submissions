import ForShor.ShorVerification.Framework.FullRunDesign
import ForShor.ShorVerification.Framework.ToomCookTable
import ForShor.ShorVerification.Framework.Policy
import ForShor.ShorVerification.Submission.Decide


namespace PolicySubmission

open Shor Operations

/-! ===== table 0 (k = 6) ===== -/

abbrev t0K : ℕ := 6

def t0Pts : List Point :=
  [Point.int 0, Point.frac 0, Point.int 1, Point.int (-1), Point.int 2, Point.int (-2), Point.frac 2, Point.frac (-2), Point.int (-4), Point.frac 4, Point.frac (-4)]

def t0Ops : Prog t0K :=
  [ valid_ops.phaseProduct 0
  , valid_ops.phaseProduct 5
  , valid_ops.addScaled 2 4 false 0
  , valid_ops.addScaled 3 5 false 0
  , valid_ops.addScaled 2 0 false 0
  , valid_ops.addScaled 3 1 false 0
  , valid_ops.addScaled 2 3 false 0
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 3 true 1
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 3 false 0
  , valid_ops.addScaled 2 4 false 1
  , valid_ops.addScaled 3 5 false 1
  , valid_ops.addScaled 4 0 true 0
  , valid_ops.addScaled 5 1 true 0
  , valid_ops.addScaled 0 4 false 2
  , valid_ops.addScaled 1 5 false 2
  , valid_ops.shiftL 2 2
  , valid_ops.addScaled 2 0 false 0
  , valid_ops.shiftL 3 2
  , valid_ops.addScaled 3 1 false 0
  , valid_ops.addScaled 2 3 false 1
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 3 true 2
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 3 false 1
  , valid_ops.addScaled 2 4 true 4
  , valid_ops.addScaled 3 5 true 4
  , valid_ops.addScaled 2 4 false 0
  , valid_ops.addScaled 3 5 false 0
  , valid_ops.addScaled 3 2 false 1
  , valid_ops.phaseProduct 3
  , valid_ops.addScaled 3 2 true 2
  , valid_ops.phaseProduct 3
  , valid_ops.addScaled 3 2 false 1
  , valid_ops.shiftL 2 2
  , valid_ops.addScaled 2 0 true 0
  , valid_ops.shiftL 3 2
  , valid_ops.addScaled 3 1 true 0
  , valid_ops.addScaled 2 0 false 6
  , valid_ops.addScaled 3 1 false 6
  , valid_ops.addScaled 0 4 true 2
  , valid_ops.addScaled 1 5 true 2
  , valid_ops.addScaled 2 0 true 1
  , valid_ops.addScaled 3 1 true 1
  , valid_ops.addScaled 2 0 false 7
  , valid_ops.addScaled 3 1 false 7
  , valid_ops.addScaled 2 3 true 2
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 3 false 2
  , valid_ops.addScaled 2 4 true 8
  , valid_ops.addScaled 3 5 true 8
  , valid_ops.addScaled 2 4 false 0
  , valid_ops.addScaled 3 5 false 0
  , valid_ops.addScaled 3 2 false 2
  , valid_ops.phaseProduct 3
  , valid_ops.addScaled 3 2 true 3
  , valid_ops.phaseProduct 3
  , valid_ops.addScaled 3 2 false 2
  , valid_ops.addScaled 2 0 true 8
  , valid_ops.addScaled 3 1 true 8
  , valid_ops.addScaled 4 0 false 0
  , valid_ops.addScaled 5 1 false 0
  , valid_ops.addScaled 2 4 true 0
  , valid_ops.addScaled 3 5 true 0
  , valid_ops.shiftR 2 4
  , valid_ops.shiftR 3 4
  ]

theorem t0Hpts : t0Pts.length = q t0K := rfl

def t0 : ShorLoweringSetup where
  k := t0K
  hk := by decide
  pts := t0Pts
  hpts := t0Hpts
  good := goodToomCookPoints_of_distinct t0Hpts (by decide +kernel)
  ops := t0Ops
  consumes := by decide +kernel
  returns := by decide +kernel

/-! ===== table 1 (k = 8) ===== -/

abbrev t1K : ℕ := 8

def t1Pts : List Point :=
  [Point.int 0, Point.frac 0, Point.int (-1), Point.int 1, Point.int (-2), Point.int 2, Point.frac (-2), Point.frac 2, Point.int (-4), Point.int 4, Point.frac (-4), Point.frac 4, Point.int 8, Point.int (-8), Point.frac 8]

def t1Ops : Prog t1K :=
  [ valid_ops.phaseProduct 0
  , valid_ops.phaseProduct 7
  , valid_ops.addScaled 4 0 false 0
  , valid_ops.addScaled 5 1 false 0
  , valid_ops.addScaled 2 4 false 0
  , valid_ops.addScaled 3 5 false 0
  , valid_ops.addScaled 2 6 false 0
  , valid_ops.addScaled 3 7 false 0
  , valid_ops.addScaled 2 3 true 0
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 3 false 1
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 3 true 0
  , valid_ops.addScaled 2 6 true 0
  , valid_ops.addScaled 3 7 true 0
  , valid_ops.addScaled 2 4 false 0
  , valid_ops.addScaled 3 5 false 0
  , valid_ops.addScaled 4 0 true 1
  , valid_ops.addScaled 5 1 true 1
  , valid_ops.addScaled 2 4 false 1
  , valid_ops.addScaled 3 5 false 1
  , valid_ops.shiftL 2 2
  , valid_ops.addScaled 2 0 false 0
  , valid_ops.shiftL 3 2
  , valid_ops.addScaled 3 1 false 0
  , valid_ops.addScaled 2 6 false 6
  , valid_ops.addScaled 3 7 false 6
  , valid_ops.addScaled 2 3 true 1
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 3 false 2
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 3 true 1
  , valid_ops.addScaled 2 6 true 6
  , valid_ops.addScaled 3 7 true 6
  , valid_ops.addScaled 2 4 false 0
  , valid_ops.addScaled 3 5 false 0
  , valid_ops.addScaled 2 4 true 4
  , valid_ops.addScaled 3 5 true 4
  , valid_ops.shiftL 2 2
  , valid_ops.addScaled 2 6 false 0
  , valid_ops.shiftL 3 2
  , valid_ops.addScaled 3 7 false 0
  , valid_ops.addScaled 3 2 true 1
  , valid_ops.phaseProduct 3
  , valid_ops.addScaled 3 2 false 2
  , valid_ops.phaseProduct 3
  , valid_ops.addScaled 3 2 true 1
  , valid_ops.addScaled 2 6 true 0
  , valid_ops.addScaled 3 7 true 0
  , valid_ops.addScaled 2 0 true 6
  , valid_ops.addScaled 3 1 true 6
  , valid_ops.addScaled 2 0 false 0
  , valid_ops.addScaled 3 1 false 0
  , valid_ops.addScaled 0 4 false 0
  , valid_ops.addScaled 1 5 false 0
  , valid_ops.addScaled 2 0 true 2
  , valid_ops.addScaled 3 1 true 2
  , valid_ops.addScaled 2 0 false 8
  , valid_ops.addScaled 3 1 false 8
  , valid_ops.addScaled 2 6 false 12
  , valid_ops.addScaled 3 7 false 12
  , valid_ops.addScaled 2 3 true 2
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 3 false 3
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 3 true 2
  , valid_ops.addScaled 2 6 true 12
  , valid_ops.addScaled 3 7 true 12
  , valid_ops.addScaled 2 4 true 8
  , valid_ops.addScaled 3 5 true 8
  , valid_ops.addScaled 2 4 false 0
  , valid_ops.addScaled 3 5 false 0
  , valid_ops.shiftL 2 6
  , valid_ops.addScaled 2 6 false 2
  , valid_ops.shiftL 3 4
  , valid_ops.addScaled 3 7 false 0
  , valid_ops.addScaled 3 2 true 0
  , valid_ops.phaseProduct 3
  , valid_ops.addScaled 3 2 false 1
  , valid_ops.phaseProduct 3
  , valid_ops.addScaled 3 2 true 0
  , valid_ops.addScaled 2 6 true 2
  , valid_ops.addScaled 3 7 true 0
  , valid_ops.addScaled 2 0 true 6
  , valid_ops.addScaled 3 1 true 4
  , valid_ops.addScaled 2 0 false 16
  , valid_ops.addScaled 3 1 false 14
  , valid_ops.addScaled 0 4 true 0
  , valid_ops.addScaled 1 5 true 0
  , valid_ops.addScaled 2 0 true 14
  , valid_ops.addScaled 3 1 true 12
  , valid_ops.addScaled 2 0 false 4
  , valid_ops.addScaled 3 1 false 2
  , valid_ops.addScaled 2 6 false 22
  , valid_ops.addScaled 3 7 false 20
  , valid_ops.shiftR 2 4
  , valid_ops.addScaled 2 3 false 1
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 3 true 2
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 3 false 1
  , valid_ops.addScaled 2 6 true 18
  , valid_ops.addScaled 3 7 true 20
  , valid_ops.addScaled 2 4 false 0
  , valid_ops.addScaled 3 5 false 2
  , valid_ops.addScaled 2 4 true 12
  , valid_ops.addScaled 3 5 true 14
  , valid_ops.addScaled 7 3 false 4
  , valid_ops.addScaled 7 6 false 3
  , valid_ops.addScaled 7 2 false 9
  , valid_ops.phaseProduct 7
  , valid_ops.addScaled 7 2 true 9
  , valid_ops.addScaled 7 6 true 3
  , valid_ops.addScaled 7 3 true 4
  , valid_ops.addScaled 2 0 true 12
  , valid_ops.addScaled 3 1 true 14
  , valid_ops.addScaled 4 0 false 0
  , valid_ops.addScaled 5 1 false 0
  , valid_ops.addScaled 2 4 true 0
  , valid_ops.addScaled 3 5 true 2
  , valid_ops.shiftR 2 6
  , valid_ops.shiftR 3 8
  ]

theorem t1Hpts : t1Pts.length = q t1K := rfl

def t1 : ShorLoweringSetup where
  k := t1K
  hk := by decide
  pts := t1Pts
  hpts := t1Hpts
  good := goodToomCookPoints_of_distinct t1Hpts (by decide +kernel)
  ops := t1Ops
  consumes := by decide +kernel
  returns := by decide +kernel

/-! ===== table 2 (k = 5, 47-op Dual-Space cold-synthesized) ===== -/

abbrev t2K : ℕ := 5

def t2Pts : List Point :=
  [Point.int 0, Point.frac 0, Point.frac (-4), Point.frac 4, Point.frac (-2), Point.frac 2, Point.int (-1), Point.int 1, Point.int 2]

def t2Ops : Prog t2K :=
  [ valid_ops.phaseProduct 0
  , valid_ops.phaseProduct 4
  , valid_ops.addScaled 4 3 true 2
  , valid_ops.shiftL 2 4
  , valid_ops.addScaled 2 4 false 0
  , valid_ops.addScaled 2 0 false 8
  , valid_ops.addScaled 2 1 true 6
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 1 false 7
  , valid_ops.addScaled 2 3 false 3
  , valid_ops.phaseProduct 2
  , valid_ops.shiftL 0 1
  , valid_ops.addScaled 0 1 false 0
  , valid_ops.addScaled 4 0 true 5
  , valid_ops.addScaled 2 4 true 0
  , valid_ops.shiftR 2 2
  , valid_ops.addScaled 2 4 false 0
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 4 0 false 5
  , valid_ops.addScaled 2 1 false 4
  , valid_ops.addScaled 2 3 false 2
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 0 true 3
  , valid_ops.addScaled 4 3 false 1
  , valid_ops.addScaled 2 0 false 1
  , valid_ops.addScaled 4 1 true 1
  , valid_ops.addScaled 2 4 true 0
  , valid_ops.shiftR 2 2
  , valid_ops.addScaled 4 2 false 0
  , valid_ops.phaseProduct 4
  , valid_ops.addScaled 4 3 false 1
  , valid_ops.addScaled 4 1 false 1
  , valid_ops.phaseProduct 4
  , valid_ops.addScaled 4 2 true 0
  , valid_ops.shiftL 2 1
  , valid_ops.addScaled 2 0 true 0
  , valid_ops.addScaled 2 4 false 3
  , valid_ops.addScaled 2 3 false 1
  , valid_ops.addScaled 0 1 true 0
  , valid_ops.shiftR 0 1
  , valid_ops.addScaled 0 2 false 1
  , valid_ops.phaseProduct 0
  , valid_ops.addScaled 0 2 true 1
  , valid_ops.addScaled 2 3 true 2
  , valid_ops.addScaled 2 4 true 3
  , valid_ops.addScaled 2 1 true 0
  , valid_ops.shiftR 2 1
  ]

theorem t2Hpts : t2Pts.length = q t2K := rfl

def t2 : ShorLoweringSetup where
  k := t2K
  hk := by decide
  pts := t2Pts
  hpts := t2Hpts
  good := goodToomCookPoints_of_distinct t2Hpts (by decide +kernel)
  ops := t2Ops
  consumes := by decide +kernel
  returns := by decide +kernel

/-! ===== table 3 (k = 4) ===== -/

abbrev t3K : ℕ := 4

def t3Pts : List Point :=
  [Point.int 0, Point.frac 0, Point.int (-2), Point.int 2, Point.int 1, Point.frac 2, Point.frac (-2)]

def t3Ops : Prog t3K :=
  [ valid_ops.phaseProduct 0
  , valid_ops.phaseProduct 3
  , valid_ops.addScaled 1 3 false 2
  , valid_ops.addScaled 0 1 true 1
  , valid_ops.addScaled 0 2 false 2
  , valid_ops.phaseProduct 0
  , valid_ops.addScaled 0 1 false 2
  , valid_ops.phaseProduct 0
  , valid_ops.addScaled 0 1 true 0
  , valid_ops.addScaled 1 3 true 2
  , valid_ops.addScaled 3 2 false 0
  , valid_ops.addScaled 0 3 true 0
  , valid_ops.addScaled 0 3 true 1
  , valid_ops.phaseProduct 0
  , valid_ops.addScaled 0 3 true 0
  , valid_ops.addScaled 3 0 false 2
  , valid_ops.addScaled 0 1 true 0
  , valid_ops.addScaled 2 0 false 2
  , valid_ops.addScaled 3 2 false 0
  , valid_ops.phaseProduct 3
  , valid_ops.addScaled 3 2 true 2
  , valid_ops.phaseProduct 3
  , valid_ops.addScaled 3 1 true 2
  , valid_ops.addScaled 3 2 false 1
  , valid_ops.addScaled 2 0 true 2
  ]

theorem t3Hpts : t3Pts.length = q t3K := rfl

def t3 : ShorLoweringSetup where
  k := t3K
  hk := by decide
  pts := t3Pts
  hpts := t3Hpts
  good := goodToomCookPoints_of_distinct t3Hpts (by decide +kernel)
  ops := t3Ops
  consumes := by decide +kernel
  returns := by decide +kernel

/-! ===== table 4 (k = 3) ===== -/

abbrev t4K : ℕ := 3

def t4Pts : List Point :=
  [Point.int 0, Point.int (-2), Point.int (-1), Point.int 1, Point.frac 0]

def t4Ops : Prog t4K :=
  [ valid_ops.phaseProduct 0
  , valid_ops.addScaled 0 1 true 1
  , valid_ops.addScaled 0 2 false 2
  , valid_ops.phaseProduct 0
  , valid_ops.addScaled 0 1 false 0
  , valid_ops.addScaled 0 2 true 2
  , valid_ops.addScaled 0 2 false 0
  , valid_ops.phaseProduct 0
  , valid_ops.addScaled 0 1 false 1
  , valid_ops.phaseProduct 0
  , valid_ops.addScaled 0 1 true 0
  , valid_ops.addScaled 0 2 true 0
  , valid_ops.phaseProduct 2
  ]

theorem t4Hpts : t4Pts.length = q t4K := rfl

def t4 : ShorLoweringSetup where
  k := t4K
  hk := by decide
  pts := t4Pts
  hpts := t4Hpts
  good := goodToomCookPoints_of_distinct t4Hpts (by decide +kernel)
  ops := t4Ops
  consumes := by decide +kernel
  returns := by decide +kernel

/-! ===== the policy ===== -/

def policy : ShorPolicySubmission where
  bands := [(2348, t0), (2048, t1), (404, t2), (280, t3), (75, t4)]
  sorted := by decide

def submittedDesign : Shor.SubmissionDesign := { readout := .semiclassical }

def submittedFullRunDesign : Shor.FullRunDesign :=
  { data := some ⟨.catalytic, .approximate ⟨188050233047022327466493808, 30, by decide, by decide, by decide⟩⟩,
    work := some ⟨.catalytic, .approximate ⟨215944194942499009191240027, 30, by decide, by decide, by decide⟩⟩,
    scratch := some ⟨.catalytic, .approximate ⟨815851583493203885613718281, 30, by decide, by decide, by decide⟩⟩ }

end PolicySubmission
