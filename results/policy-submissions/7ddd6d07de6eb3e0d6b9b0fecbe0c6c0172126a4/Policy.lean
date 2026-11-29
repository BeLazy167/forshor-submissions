import ForShor.ShorVerification.Framework.ToomCookTable
import ForShor.ShorVerification.Framework.Policy
import ForShor.ShorVerification.Submission.Decide

namespace PolicySubmission

open Shor Operations

abbrev t_k5_d4K : ℕ := 5
def t_k5_d4Pts : List Point := [Point.frac 0, Point.int 0, Point.frac (-4), Point.frac 4, Point.frac 2, Point.frac (-2), Point.int 1, Point.int (-1), Point.int (-2)]
def t_k5_d4Ops : Prog t_k5_d4K :=
  [ valid_ops.phaseProduct 4,
    valid_ops.phaseProduct 0,
    valid_ops.addScaled 3 1 false 4,
    valid_ops.shiftL 2 4,
    valid_ops.addScaled 2 0 false 8,
    valid_ops.addScaled 2 3 true 2,
    valid_ops.addScaled 2 4 false 0,
    valid_ops.phaseProduct 2,
    valid_ops.addScaled 2 3 false 3,
    valid_ops.phaseProduct 2,
    valid_ops.addScaled 3 1 true 4,
    valid_ops.addScaled 2 4 true 0,
    valid_ops.addScaled 4 3 false 0,
    valid_ops.shiftR 2 2,
    valid_ops.addScaled 2 0 true 6,
    valid_ops.addScaled 2 4 false 0,
    valid_ops.addScaled 2 1 true 3,
    valid_ops.shiftL 0 4,
    valid_ops.addScaled 0 2 false 0,
    valid_ops.phaseProduct 0,
    valid_ops.addScaled 0 1 true 4,
    valid_ops.addScaled 0 3 true 2,
    valid_ops.phaseProduct 0,
    valid_ops.addScaled 0 2 true 0,
    valid_ops.addScaled 0 4 false 4,
    valid_ops.shiftL 2 4,
    valid_ops.addScaled 2 0 false 2,
    valid_ops.addScaled 2 4 true 4,
    valid_ops.shiftR 2 6,
    valid_ops.phaseProduct 2,
    valid_ops.addScaled 2 3 true 1,
    valid_ops.addScaled 2 1 true 1,
    valid_ops.phaseProduct 2,
    valid_ops.addScaled 0 3 false 2,
    valid_ops.shiftR 0 4,
    valid_ops.addScaled 2 0 true 0,
    valid_ops.addScaled 0 2 false 2,
    valid_ops.addScaled 0 4 true 0,
    valid_ops.addScaled 4 3 true 0,
    valid_ops.addScaled 0 4 false 4,
    valid_ops.addScaled 0 1 true 0,
    valid_ops.phaseProduct 0,
    valid_ops.addScaled 0 4 true 4,
    valid_ops.addScaled 0 2 true 2,
    valid_ops.addScaled 2 3 false 1,
    valid_ops.addScaled 0 1 false 1
  ]
theorem t_k5_d4Hpts : t_k5_d4Pts.length = q t_k5_d4K := rfl
def t_k5_d4 : ShorLoweringSetup where
  k := t_k5_d4K
  hk := by decide
  pts := t_k5_d4Pts
  hpts := t_k5_d4Hpts
  good := goodToomCookPoints_of_distinct t_k5_d4Hpts (by decide +kernel)
  ops := t_k5_d4Ops
  consumes := by decide +kernel
  returns := by decide +kernel

abbrev t_k8_stdK : ℕ := 8
def t_k8_stdPts : List Point := [Point.int 0, Point.frac 0, Point.int (-1), Point.int 1, Point.frac (-2), Point.frac 2, Point.int (-2), Point.int 2, Point.int (-4), Point.int 4, Point.frac (-4), Point.frac 4, Point.frac (-8), Point.frac 8, Point.int 8]
def t_k8_stdOps : Prog t_k8_stdK :=
  [ valid_ops.phaseProduct 0,
    valid_ops.phaseProduct 7,
    valid_ops.addScaled 3 1 false 0,
    valid_ops.addScaled 3 5 false 0,
    valid_ops.addScaled 2 0 false 0,
    valid_ops.addScaled 2 4 false 0,
    valid_ops.addScaled 2 6 false 0,
    valid_ops.addScaled 3 7 false 0,
    valid_ops.addScaled 2 3 true 0,
    valid_ops.phaseProduct 2,
    valid_ops.addScaled 2 3 false 1,
    valid_ops.phaseProduct 2,
    valid_ops.addScaled 2 3 true 0,
    valid_ops.addScaled 2 6 true 0,
    valid_ops.addScaled 3 7 true 0,
    valid_ops.shiftL 2 4,
    valid_ops.addScaled 2 4 false 2,
    valid_ops.shiftL 3 4,
    valid_ops.addScaled 3 5 false 2,
    valid_ops.addScaled 4 0 true 0,
    valid_ops.addScaled 5 1 true 0,
    valid_ops.addScaled 2 0 false 5,
    valid_ops.addScaled 2 4 true 4,
    valid_ops.addScaled 3 1 false 5,
    valid_ops.addScaled 3 5 true 4,
    valid_ops.addScaled 2 6 false 0,
    valid_ops.addScaled 3 7 false 0,
    valid_ops.addScaled 3 2 true 1,
    valid_ops.phaseProduct 3,
    valid_ops.addScaled 3 2 false 2,
    valid_ops.phaseProduct 3,
    valid_ops.addScaled 3 2 true 1,
    valid_ops.addScaled 3 7 true 0,
    valid_ops.addScaled 2 6 true 0,
    valid_ops.addScaled 2 4 true 2,
    valid_ops.addScaled 3 5 true 2,
    valid_ops.addScaled 3 5 false 6,
    valid_ops.addScaled 2 4 false 6,
    valid_ops.addScaled 2 6 false 8,
    valid_ops.addScaled 3 7 false 8,
    valid_ops.addScaled 2 3 true 1,
    valid_ops.shiftR 2 2,
    valid_ops.phaseProduct 2,
    valid_ops.addScaled 2 3 false 0,
    valid_ops.phaseProduct 2,
    valid_ops.shiftL 2 2,
    valid_ops.addScaled 2 3 true 1,
    valid_ops.addScaled 2 6 true 8,
    valid_ops.addScaled 3 7 true 8,
    valid_ops.addScaled 2 0 true 0,
    valid_ops.addScaled 3 1 true 0,
    valid_ops.addScaled 2 0 true 1,
    valid_ops.addScaled 0 4 false 0,
    valid_ops.addScaled 3 1 true 1,
    valid_ops.addScaled 1 5 false 0,
    valid_ops.addScaled 2 0 true 6,
    valid_ops.addScaled 3 1 true 6,
    valid_ops.addScaled 2 0 false 8,
    valid_ops.addScaled 2 6 false 12,
    valid_ops.addScaled 3 1 false 8,
    valid_ops.addScaled 3 7 false 12,
    valid_ops.addScaled 2 3 true 2,
    valid_ops.phaseProduct 2,
    valid_ops.addScaled 2 3 false 3,
    valid_ops.phaseProduct 2,
    valid_ops.addScaled 2 3 true 2,
    valid_ops.addScaled 2 6 true 12,
    valid_ops.addScaled 2 4 true 8,
    valid_ops.shiftL 3 4,
    valid_ops.addScaled 3 7 true 16,
    valid_ops.addScaled 3 5 true 12,
    valid_ops.addScaled 2 4 false 0,
    valid_ops.shiftL 2 6,
    valid_ops.addScaled 2 6 false 2,
    valid_ops.addScaled 3 5 false 4,
    valid_ops.addScaled 3 7 false 0,
    valid_ops.addScaled 3 2 true 0,
    valid_ops.phaseProduct 3,
    valid_ops.addScaled 3 2 false 1,
    valid_ops.phaseProduct 3,
    valid_ops.addScaled 3 2 true 0,
    valid_ops.addScaled 3 7 true 0,
    valid_ops.addScaled 2 6 true 2,
    valid_ops.addScaled 3 1 true 4,
    valid_ops.addScaled 2 0 true 6,
    valid_ops.addScaled 2 0 false 4,
    valid_ops.addScaled 0 4 true 0,
    valid_ops.addScaled 3 1 false 2,
    valid_ops.addScaled 1 5 true 0,
    valid_ops.addScaled 2 0 false 16,
    valid_ops.addScaled 3 1 false 14,
    valid_ops.addScaled 2 0 true 14,
    valid_ops.addScaled 3 1 true 12,
    valid_ops.shiftL 2 3,
    valid_ops.addScaled 2 6 false 1,
    valid_ops.shiftL 3 4,
    valid_ops.addScaled 3 7 false 0,
    valid_ops.addScaled 3 2 true 2,
    valid_ops.phaseProduct 3,
    valid_ops.addScaled 3 2 false 3,
    valid_ops.phaseProduct 3,
    valid_ops.addScaled 3 2 true 2,
    valid_ops.addScaled 2 6 true 1,
    valid_ops.addScaled 3 7 true 0,
    valid_ops.addScaled 2 4 false 19,
    valid_ops.shiftR 3 3,
    valid_ops.addScaled 3 5 false 15,
    valid_ops.addScaled 3 5 true 3,
    valid_ops.addScaled 2 4 true 7,
    valid_ops.shiftR 2 7,
    valid_ops.addScaled 2 6 false 18,
    valid_ops.addScaled 3 7 false 21,
    valid_ops.addScaled 2 3 false 0,
    valid_ops.phaseProduct 2,
    valid_ops.addScaled 2 3 true 0,
    valid_ops.addScaled 2 6 true 18,
    valid_ops.addScaled 3 7 true 21,
    valid_ops.addScaled 2 0 true 0,
    valid_ops.addScaled 5 1 false 0,
    valid_ops.addScaled 3 1 true 3,
    valid_ops.addScaled 4 0 false 0,
    valid_ops.addScaled 2 4 true 12,
    valid_ops.shiftR 3 9,
    valid_ops.addScaled 3 5 true 6,
    valid_ops.shiftR 2 6
  ]
theorem t_k8_stdHpts : t_k8_stdPts.length = q t_k8_stdK := rfl
def t_k8_std : ShorLoweringSetup where
  k := t_k8_stdK
  hk := by decide
  pts := t_k8_stdPts
  hpts := t_k8_stdHpts
  good := goodToomCookPoints_of_distinct t_k8_stdHpts (by decide +kernel)
  ops := t_k8_stdOps
  consumes := by decide +kernel
  returns := by decide +kernel

abbrev t_k7_vfK : ℕ := 7
def t_k7_vfPts : List Point := [Point.frac 0, Point.int 0, Point.int 4, Point.int 2, Point.int (-2), Point.int 1, Point.int (-1), Point.frac 2, Point.frac (-2), Point.frac 4, Point.frac (-4), Point.frac (-8), Point.frac 8]
def t_k7_vfOps : Prog t_k7_vfK :=
  [ valid_ops.phaseProduct 6,
    valid_ops.phaseProduct 0,
    valid_ops.addScaled 4 5 false 2,
    valid_ops.shiftL 2 4,
    valid_ops.addScaled 2 3 false 6,
    valid_ops.addScaled 4 6 false 4,
    valid_ops.addScaled 2 1 false 2,
    valid_ops.addScaled 2 0 false 0,
    valid_ops.addScaled 2 4 false 8,
    valid_ops.shiftL 4 7,
    valid_ops.addScaled 4 0 true 1,
    valid_ops.phaseProduct 2,
    valid_ops.addScaled 4 6 false 9,
    valid_ops.addScaled 2 3 true 5,
    valid_ops.addScaled 2 1 false 2,
    valid_ops.addScaled 2 4 true 1,
    valid_ops.addScaled 4 5 true 8,
    valid_ops.addScaled 4 2 false 1,
    valid_ops.addScaled 2 0 true 0,
    valid_ops.shiftR 4 3,
    valid_ops.phaseProduct 4,
    valid_ops.addScaled 4 3 true 4,
    valid_ops.addScaled 2 1 false 4,
    valid_ops.addScaled 2 6 false 10,
    valid_ops.addScaled 6 5 true 0,
    valid_ops.addScaled 4 5 true 6,
    valid_ops.addScaled 4 1 true 2,
    valid_ops.phaseProduct 4,
    valid_ops.addScaled 4 0 false 4,
    valid_ops.addScaled 2 6 true 6,
    valid_ops.shiftR 2 2,
    valid_ops.addScaled 4 2 true 0,
    valid_ops.addScaled 2 0 true 0,
    valid_ops.addScaled 4 2 false 2,
    valid_ops.shiftR 4 4,
    valid_ops.phaseProduct 4,
    valid_ops.addScaled 2 3 true 2,
    valid_ops.addScaled 4 3 true 1,
    valid_ops.addScaled 4 1 true 1,
    valid_ops.addScaled 2 6 false 4,
    valid_ops.addScaled 6 5 true 0,
    valid_ops.addScaled 4 5 true 1,
    valid_ops.phaseProduct 4,
    valid_ops.addScaled 4 0 true 0,
    valid_ops.addScaled 2 6 true 0,
    valid_ops.shiftL 4 2,
    valid_ops.addScaled 4 2 false 1,
    valid_ops.addScaled 2 1 false 1,
    valid_ops.addScaled 2 1 false 4,
    valid_ops.addScaled 2 0 false 6,
    valid_ops.addScaled 4 2 false 0,
    valid_ops.phaseProduct 4,
    valid_ops.addScaled 2 3 true 1,
    valid_ops.addScaled 4 3 true 4,
    valid_ops.addScaled 4 1 true 6,
    valid_ops.addScaled 2 0 false 4,
    valid_ops.addScaled 2 6 false 0,
    valid_ops.shiftL 2 4,
    valid_ops.addScaled 2 5 false 1,
    valid_ops.addScaled 2 6 true 0,
    valid_ops.addScaled 4 5 true 2,
    valid_ops.phaseProduct 4,
    valid_ops.shiftL 4 2,
    valid_ops.addScaled 4 2 true 0,
    valid_ops.shiftL 2 2,
    valid_ops.addScaled 2 4 false 0,
    valid_ops.addScaled 4 1 false 9,
    valid_ops.phaseProduct 2,
    valid_ops.addScaled 4 0 true 14,
    valid_ops.addScaled 2 5 true 3,
    valid_ops.addScaled 2 3 true 7,
    valid_ops.addScaled 2 1 true 11,
    valid_ops.phaseProduct 2,
    valid_ops.addScaled 4 6 true 2,
    valid_ops.addScaled 3 1 false 6,
    valid_ops.addScaled 4 0 false 10,
    valid_ops.addScaled 2 4 true 0,
    valid_ops.addScaled 4 3 true 6,
    valid_ops.shiftL 4 2,
    valid_ops.addScaled 4 2 false 4,
    valid_ops.addScaled 4 6 true 2,
    valid_ops.addScaled 6 5 false 1,
    valid_ops.addScaled 4 6 false 0,
    valid_ops.phaseProduct 4,
    valid_ops.addScaled 4 5 false 4,
    valid_ops.addScaled 4 3 false 10,
    valid_ops.phaseProduct 4,
    valid_ops.addScaled 4 5 true 3,
    valid_ops.addScaled 4 3 true 9,
    valid_ops.addScaled 2 1 false 10,
    valid_ops.addScaled 2 0 true 12,
    valid_ops.addScaled 4 2 true 4,
    valid_ops.addScaled 2 0 true 14,
    valid_ops.addScaled 4 6 true 0,
    valid_ops.addScaled 3 1 true 6,
    valid_ops.shiftR 2 8,
    valid_ops.shiftR 4 6
  ]
theorem t_k7_vfHpts : t_k7_vfPts.length = q t_k7_vfK := rfl
def t_k7_vf : ShorLoweringSetup where
  k := t_k7_vfK
  hk := by decide
  pts := t_k7_vfPts
  hpts := t_k7_vfHpts
  good := goodToomCookPoints_of_distinct t_k7_vfHpts (by decide +kernel)
  ops := t_k7_vfOps
  consumes := by decide +kernel
  returns := by decide +kernel

abbrev t_k7_vf_r0s20K : ℕ := 7
def t_k7_vf_r0s20Pts : List Point := [Point.frac 0, Point.int 0, Point.int 4, Point.int 2, Point.int (-2), Point.int 1, Point.int (-1), Point.frac 2, Point.frac (-2), Point.frac 4, Point.frac (-4), Point.frac (-8), Point.frac 8]
def t_k7_vf_r0s20Ops : Prog t_k7_vf_r0s20K :=
  [ valid_ops.shiftL 0 20,
    valid_ops.shiftR 0 20,
    valid_ops.phaseProduct 6,
    valid_ops.phaseProduct 0,
    valid_ops.addScaled 4 5 false 2,
    valid_ops.shiftL 2 4,
    valid_ops.addScaled 2 3 false 6,
    valid_ops.addScaled 4 6 false 4,
    valid_ops.addScaled 2 1 false 2,
    valid_ops.addScaled 2 0 false 0,
    valid_ops.addScaled 2 4 false 8,
    valid_ops.shiftL 4 7,
    valid_ops.addScaled 4 0 true 1,
    valid_ops.phaseProduct 2,
    valid_ops.addScaled 4 6 false 9,
    valid_ops.addScaled 2 3 true 5,
    valid_ops.addScaled 2 1 false 2,
    valid_ops.addScaled 2 4 true 1,
    valid_ops.addScaled 4 5 true 8,
    valid_ops.addScaled 4 2 false 1,
    valid_ops.addScaled 2 0 true 0,
    valid_ops.shiftR 4 3,
    valid_ops.phaseProduct 4,
    valid_ops.addScaled 4 3 true 4,
    valid_ops.addScaled 2 1 false 4,
    valid_ops.addScaled 2 6 false 10,
    valid_ops.addScaled 6 5 true 0,
    valid_ops.addScaled 4 5 true 6,
    valid_ops.addScaled 4 1 true 2,
    valid_ops.phaseProduct 4,
    valid_ops.addScaled 4 0 false 4,
    valid_ops.addScaled 2 6 true 6,
    valid_ops.shiftR 2 2,
    valid_ops.addScaled 4 2 true 0,
    valid_ops.addScaled 2 0 true 0,
    valid_ops.addScaled 4 2 false 2,
    valid_ops.shiftR 4 4,
    valid_ops.phaseProduct 4,
    valid_ops.addScaled 2 3 true 2,
    valid_ops.addScaled 4 3 true 1,
    valid_ops.addScaled 4 1 true 1,
    valid_ops.addScaled 2 6 false 4,
    valid_ops.addScaled 6 5 true 0,
    valid_ops.addScaled 4 5 true 1,
    valid_ops.phaseProduct 4,
    valid_ops.addScaled 4 0 true 0,
    valid_ops.addScaled 2 6 true 0,
    valid_ops.shiftL 4 2,
    valid_ops.addScaled 4 2 false 1,
    valid_ops.addScaled 2 1 false 1,
    valid_ops.addScaled 2 1 false 4,
    valid_ops.addScaled 2 0 false 6,
    valid_ops.addScaled 4 2 false 0,
    valid_ops.phaseProduct 4,
    valid_ops.addScaled 2 3 true 1,
    valid_ops.addScaled 4 3 true 4,
    valid_ops.addScaled 4 1 true 6,
    valid_ops.addScaled 2 0 false 4,
    valid_ops.addScaled 2 6 false 0,
    valid_ops.shiftL 2 4,
    valid_ops.addScaled 2 5 false 1,
    valid_ops.addScaled 2 6 true 0,
    valid_ops.addScaled 4 5 true 2,
    valid_ops.phaseProduct 4,
    valid_ops.shiftL 4 2,
    valid_ops.addScaled 4 2 true 0,
    valid_ops.shiftL 2 2,
    valid_ops.addScaled 2 4 false 0,
    valid_ops.addScaled 4 1 false 9,
    valid_ops.phaseProduct 2,
    valid_ops.addScaled 4 0 true 14,
    valid_ops.addScaled 2 5 true 3,
    valid_ops.addScaled 2 3 true 7,
    valid_ops.addScaled 2 1 true 11,
    valid_ops.phaseProduct 2,
    valid_ops.addScaled 4 6 true 2,
    valid_ops.addScaled 3 1 false 6,
    valid_ops.addScaled 4 0 false 10,
    valid_ops.addScaled 2 4 true 0,
    valid_ops.addScaled 4 3 true 6,
    valid_ops.shiftL 4 2,
    valid_ops.addScaled 4 2 false 4,
    valid_ops.addScaled 4 6 true 2,
    valid_ops.addScaled 6 5 false 1,
    valid_ops.addScaled 4 6 false 0,
    valid_ops.phaseProduct 4,
    valid_ops.addScaled 4 5 false 4,
    valid_ops.addScaled 4 3 false 10,
    valid_ops.phaseProduct 4,
    valid_ops.addScaled 4 5 true 3,
    valid_ops.addScaled 4 3 true 9,
    valid_ops.addScaled 2 1 false 10,
    valid_ops.addScaled 2 0 true 12,
    valid_ops.addScaled 4 2 true 4,
    valid_ops.addScaled 2 0 true 14,
    valid_ops.addScaled 4 6 true 0,
    valid_ops.addScaled 3 1 true 6,
    valid_ops.shiftR 2 8,
    valid_ops.shiftR 4 6
  ]
theorem t_k7_vf_r0s20Hpts : t_k7_vf_r0s20Pts.length = q t_k7_vf_r0s20K := rfl
def t_k7_vf_r0s20 : ShorLoweringSetup where
  k := t_k7_vf_r0s20K
  hk := by decide
  pts := t_k7_vf_r0s20Pts
  hpts := t_k7_vf_r0s20Hpts
  good := goodToomCookPoints_of_distinct t_k7_vf_r0s20Hpts (by decide +kernel)
  ops := t_k7_vf_r0s20Ops
  consumes := by decide +kernel
  returns := by decide +kernel

abbrev t_k6_67K : ℕ := 6
def t_k6_67Pts : List Point := [Point.int 0, Point.frac 0, Point.int 1, Point.int (-1), Point.int 2, Point.int (-2), Point.frac 2, Point.frac (-2), Point.int (-4), Point.frac 4, Point.frac (-4)]
def t_k6_67Ops : Prog t_k6_67K :=
  [ valid_ops.phaseProduct 0,
    valid_ops.phaseProduct 5,
    valid_ops.addScaled 2 4 false 0,
    valid_ops.addScaled 3 5 false 0,
    valid_ops.addScaled 2 0 false 0,
    valid_ops.addScaled 3 1 false 0,
    valid_ops.addScaled 2 3 false 0,
    valid_ops.phaseProduct 2,
    valid_ops.addScaled 2 3 true 1,
    valid_ops.phaseProduct 2,
    valid_ops.addScaled 2 3 false 0,
    valid_ops.addScaled 2 4 false 1,
    valid_ops.addScaled 3 5 false 1,
    valid_ops.addScaled 4 0 true 0,
    valid_ops.addScaled 5 1 true 0,
    valid_ops.addScaled 0 4 false 2,
    valid_ops.addScaled 1 5 false 2,
    valid_ops.shiftL 2 2,
    valid_ops.addScaled 2 0 false 0,
    valid_ops.shiftL 3 2,
    valid_ops.addScaled 3 1 false 0,
    valid_ops.addScaled 2 3 false 1,
    valid_ops.phaseProduct 2,
    valid_ops.addScaled 2 3 true 2,
    valid_ops.phaseProduct 2,
    valid_ops.addScaled 2 3 false 1,
    valid_ops.addScaled 2 4 true 4,
    valid_ops.addScaled 3 5 true 4,
    valid_ops.addScaled 2 4 false 0,
    valid_ops.addScaled 3 5 false 0,
    valid_ops.addScaled 3 2 false 1,
    valid_ops.phaseProduct 3,
    valid_ops.addScaled 3 2 true 2,
    valid_ops.phaseProduct 3,
    valid_ops.addScaled 3 2 false 1,
    valid_ops.shiftL 2 2,
    valid_ops.addScaled 2 0 true 0,
    valid_ops.shiftL 3 2,
    valid_ops.addScaled 3 1 true 0,
    valid_ops.addScaled 2 0 false 6,
    valid_ops.addScaled 3 1 false 6,
    valid_ops.addScaled 0 4 true 2,
    valid_ops.addScaled 1 5 true 2,
    valid_ops.addScaled 2 0 true 1,
    valid_ops.addScaled 3 1 true 1,
    valid_ops.addScaled 2 0 false 7,
    valid_ops.addScaled 3 1 false 7,
    valid_ops.addScaled 2 3 true 2,
    valid_ops.phaseProduct 2,
    valid_ops.addScaled 2 3 false 2,
    valid_ops.addScaled 2 4 true 8,
    valid_ops.addScaled 3 5 true 8,
    valid_ops.addScaled 2 4 false 0,
    valid_ops.addScaled 3 5 false 0,
    valid_ops.addScaled 3 2 false 2,
    valid_ops.phaseProduct 3,
    valid_ops.addScaled 3 2 true 3,
    valid_ops.phaseProduct 3,
    valid_ops.addScaled 3 2 false 2,
    valid_ops.addScaled 2 0 true 8,
    valid_ops.addScaled 3 1 true 8,
    valid_ops.addScaled 4 0 false 0,
    valid_ops.addScaled 5 1 false 0,
    valid_ops.addScaled 2 4 true 0,
    valid_ops.addScaled 3 5 true 0,
    valid_ops.shiftR 2 4,
    valid_ops.shiftR 3 4
  ]
theorem t_k6_67Hpts : t_k6_67Pts.length = q t_k6_67K := rfl
def t_k6_67 : ShorLoweringSetup where
  k := t_k6_67K
  hk := by decide
  pts := t_k6_67Pts
  hpts := t_k6_67Hpts
  good := goodToomCookPoints_of_distinct t_k6_67Hpts (by decide +kernel)
  ops := t_k6_67Ops
  consumes := by decide +kernel
  returns := by decide +kernel

abbrev t_k8_pos1K : ℕ := 8
def t_k8_pos1Pts : List Point := [Point.int 4, Point.int (-4), Point.frac 4, Point.frac (-4), Point.int 8, Point.int (-8), Point.frac 8, Point.frac (-8), Point.int 2, Point.int (-2), Point.frac 2, Point.frac (-2), Point.int (-1), Point.frac 0, Point.int 0]
def t_k8_pos1Ops : Prog t_k8_pos1K :=
  [ valid_ops.addScaled 3 5 false 4,
    valid_ops.addScaled 5 1 true 0,
    valid_ops.shiftL 3 4,
    valid_ops.addScaled 3 1 false 0,
    valid_ops.addScaled 3 7 false 12,
    valid_ops.shiftL 2 4,
    valid_ops.addScaled 2 4 false 8,
    valid_ops.addScaled 4 0 true 0,
    valid_ops.addScaled 2 0 false 0,
    valid_ops.addScaled 2 6 false 12,
    valid_ops.addScaled 2 3 false 2,
    valid_ops.phaseProduct 2,
    valid_ops.addScaled 2 3 true 3,
    valid_ops.phaseProduct 2,
    valid_ops.addScaled 2 3 false 2,
    valid_ops.addScaled 3 7 true 12,
    valid_ops.addScaled 3 5 true 8,
    valid_ops.addScaled 3 5 false 0,
    valid_ops.shiftL 3 4,
    valid_ops.addScaled 3 7 false 0,
    valid_ops.addScaled 2 6 true 12,
    valid_ops.addScaled 2 4 true 8,
    valid_ops.addScaled 2 4 false 0,
    valid_ops.shiftL 2 6,
    valid_ops.addScaled 2 6 false 2,
    valid_ops.addScaled 3 2 false 0,
    valid_ops.phaseProduct 3,
    valid_ops.addScaled 3 2 true 1,
    valid_ops.phaseProduct 3,
    valid_ops.addScaled 3 2 false 0,
    valid_ops.addScaled 3 7 true 0,
    valid_ops.addScaled 3 1 true 12,
    valid_ops.addScaled 3 1 false 2,
    valid_ops.addScaled 1 5 false 0,
    valid_ops.addScaled 3 1 false 14,
    valid_ops.addScaled 3 1 true 4,
    valid_ops.addScaled 3 7 false 20,
    valid_ops.addScaled 2 6 true 2,
    valid_ops.addScaled 2 0 true 14,
    valid_ops.addScaled 2 0 false 4,
    valid_ops.addScaled 0 4 false 0,
    valid_ops.addScaled 2 0 false 16,
    valid_ops.addScaled 2 0 true 6,
    valid_ops.addScaled 2 6 false 22,
    valid_ops.shiftR 2 4,
    valid_ops.addScaled 2 3 false 1,
    valid_ops.phaseProduct 2,
    valid_ops.addScaled 2 3 true 2,
    valid_ops.phaseProduct 2,
    valid_ops.addScaled 2 3 false 1,
    valid_ops.addScaled 3 7 true 20,
    valid_ops.addScaled 3 5 true 14,
    valid_ops.addScaled 3 5 false 2,
    valid_ops.shiftL 3 4,
    valid_ops.addScaled 3 7 false 0,
    valid_ops.addScaled 2 6 true 18,
    valid_ops.addScaled 2 4 true 12,
    valid_ops.addScaled 2 4 false 0,
    valid_ops.shiftL 2 6,
    valid_ops.addScaled 2 6 false 0,
    valid_ops.addScaled 3 2 false 3,
    valid_ops.phaseProduct 3,
    valid_ops.addScaled 3 2 true 4,
    valid_ops.phaseProduct 3,
    valid_ops.addScaled 3 2 false 3,
    valid_ops.addScaled 3 7 true 0,
    valid_ops.addScaled 3 1 false 14,
    valid_ops.addScaled 3 1 true 6,
    valid_ops.addScaled 1 5 true 0,
    valid_ops.addScaled 3 1 true 18,
    valid_ops.addScaled 3 1 false 10,
    valid_ops.addScaled 3 7 false 16,
    valid_ops.addScaled 2 6 true 0,
    valid_ops.addScaled 2 0 false 14,
    valid_ops.addScaled 2 0 true 6,
    valid_ops.addScaled 0 4 true 0,
    valid_ops.addScaled 2 0 true 18,
    valid_ops.addScaled 2 0 false 10,
    valid_ops.addScaled 2 6 false 16,
    valid_ops.addScaled 2 3 false 1,
    valid_ops.shiftR 2 10,
    valid_ops.phaseProduct 2,
    valid_ops.shiftR 3 8,
    valid_ops.addScaled 2 3 true 0,
    valid_ops.phaseProduct 2,
    valid_ops.shiftL 2 3,
    valid_ops.addScaled 2 3 false 2,
    valid_ops.addScaled 3 7 true 8,
    valid_ops.addScaled 3 5 true 6,
    valid_ops.addScaled 3 5 false 2,
    valid_ops.addScaled 3 7 false 0,
    valid_ops.addScaled 2 6 true 9,
    valid_ops.addScaled 2 4 true 7,
    valid_ops.addScaled 2 4 false 3,
    valid_ops.addScaled 2 6 false 1,
    valid_ops.addScaled 3 2 false 0,
    valid_ops.phaseProduct 3,
    valid_ops.addScaled 3 2 true 1,
    valid_ops.phaseProduct 3,
    valid_ops.addScaled 3 2 false 0,
    valid_ops.addScaled 3 7 true 0,
    valid_ops.addScaled 3 5 false 4,
    valid_ops.addScaled 3 1 true 5,
    valid_ops.addScaled 5 1 false 0,
    valid_ops.addScaled 3 5 true 2,
    valid_ops.addScaled 3 7 false 4,
    valid_ops.addScaled 2 6 true 1,
    valid_ops.addScaled 2 4 false 5,
    valid_ops.addScaled 2 0 true 6,
    valid_ops.addScaled 4 0 false 0,
    valid_ops.addScaled 2 4 true 3,
    valid_ops.addScaled 2 6 false 5,
    valid_ops.addScaled 2 3 true 1,
    valid_ops.shiftR 2 5,
    valid_ops.phaseProduct 2,
    valid_ops.shiftR 3 4,
    valid_ops.addScaled 2 3 false 0,
    valid_ops.addScaled 3 7 true 0,
    valid_ops.addScaled 3 5 true 0,
    valid_ops.addScaled 3 1 true 0,
    valid_ops.addScaled 2 6 true 0,
    valid_ops.addScaled 2 4 true 0,
    valid_ops.addScaled 2 0 true 0,
    valid_ops.phaseProduct 7,
    valid_ops.phaseProduct 0
  ]
theorem t_k8_pos1Hpts : t_k8_pos1Pts.length = q t_k8_pos1K := rfl
def t_k8_pos1 : ShorLoweringSetup where
  k := t_k8_pos1K
  hk := by decide
  pts := t_k8_pos1Pts
  hpts := t_k8_pos1Hpts
  good := goodToomCookPoints_of_distinct t_k8_pos1Hpts (by decide +kernel)
  ops := t_k8_pos1Ops
  consumes := by decide +kernel
  returns := by decide +kernel

abbrev t_k5_cw90K : ℕ := 5
def t_k5_cw90Pts : List Point := [Point.int 0, Point.frac 0, Point.frac (-4), Point.frac 4, Point.frac 2, Point.frac (-2), Point.int 1, Point.int (-1), Point.int (-2)]
def t_k5_cw90Ops : Prog t_k5_cw90K :=
  [ valid_ops.phaseProduct 0,
    valid_ops.phaseProduct 4,
    valid_ops.addScaled 3 1 false 4,
    valid_ops.addScaled 2 0 false 4,
    valid_ops.shiftL 2 2,
    valid_ops.addScaled 2 3 true 0,
    valid_ops.shiftL 2 2,
    valid_ops.addScaled 2 4 false 0,
    valid_ops.phaseProduct 2,
    valid_ops.addScaled 2 3 false 3,
    valid_ops.phaseProduct 2,
    valid_ops.addScaled 3 1 true 4,
    valid_ops.addScaled 2 4 true 0,
    valid_ops.shiftR 2 2,
    valid_ops.addScaled 4 3 false 0,
    valid_ops.addScaled 2 0 true 6,
    valid_ops.addScaled 2 4 false 0,
    valid_ops.addScaled 2 1 true 3,
    valid_ops.shiftL 0 4,
    valid_ops.addScaled 0 2 false 0,
    valid_ops.phaseProduct 0,
    valid_ops.addScaled 0 1 true 4,
    valid_ops.addScaled 0 3 true 2,
    valid_ops.phaseProduct 0,
    valid_ops.addScaled 0 2 true 0,
    valid_ops.shiftR 0 2,
    valid_ops.addScaled 0 4 false 2,
    valid_ops.addScaled 2 0 false 0,
    valid_ops.addScaled 2 4 true 0,
    valid_ops.shiftR 2 2,
    valid_ops.phaseProduct 2,
    valid_ops.addScaled 2 3 true 1,
    valid_ops.addScaled 2 1 true 1,
    valid_ops.phaseProduct 2,
    valid_ops.addScaled 0 3 false 0,
    valid_ops.shiftR 0 2,
    valid_ops.addScaled 2 0 true 0,
    valid_ops.addScaled 0 2 false 2,
    valid_ops.addScaled 0 4 true 0,
    valid_ops.addScaled 4 3 true 0,
    valid_ops.addScaled 0 4 false 4,
    valid_ops.addScaled 0 1 true 0,
    valid_ops.phaseProduct 0,
    valid_ops.addScaled 0 4 true 4,
    valid_ops.addScaled 0 2 true 2,
    valid_ops.addScaled 2 3 false 1,
    valid_ops.addScaled 0 1 false 1
  ]
theorem t_k5_cw90Hpts : t_k5_cw90Pts.length = q t_k5_cw90K := rfl
def t_k5_cw90 : ShorLoweringSetup where
  k := t_k5_cw90K
  hk := by decide
  pts := t_k5_cw90Pts
  hpts := t_k5_cw90Hpts
  good := goodToomCookPoints_of_distinct t_k5_cw90Hpts (by decide +kernel)
  ops := t_k5_cw90Ops
  consumes := by decide +kernel
  returns := by decide +kernel

abbrev t_k4_p09K : ℕ := 4
def t_k4_p09Pts : List Point := [Point.int 0, Point.frac 0, Point.int 2, Point.int (-2), Point.int (-1), Point.frac (-2), Point.frac 2]
def t_k4_p09Ops : Prog t_k4_p09K :=
  [ valid_ops.phaseProduct 0,
    valid_ops.phaseProduct 3,
    valid_ops.addScaled 0 2 false 2,
    valid_ops.addScaled 1 3 false 2,
    valid_ops.addScaled 0 1 false 1,
    valid_ops.phaseProduct 0,
    valid_ops.addScaled 0 1 true 2,
    valid_ops.phaseProduct 0,
    valid_ops.addScaled 0 1 false 0,
    valid_ops.addScaled 1 3 true 2,
    valid_ops.addScaled 3 2 true 0,
    valid_ops.addScaled 0 3 false 2,
    valid_ops.addScaled 0 3 true 0,
    valid_ops.phaseProduct 0,
    valid_ops.addScaled 0 3 false 0,
    valid_ops.addScaled 3 0 true 2,
    valid_ops.addScaled 0 1 false 0,
    valid_ops.addScaled 2 0 false 2,
    valid_ops.addScaled 3 2 true 0,
    valid_ops.phaseProduct 3,
    valid_ops.addScaled 3 2 false 2,
    valid_ops.phaseProduct 3,
    valid_ops.addScaled 3 1 true 2,
    valid_ops.addScaled 3 2 true 1,
    valid_ops.addScaled 2 0 true 2
  ]
theorem t_k4_p09Hpts : t_k4_p09Pts.length = q t_k4_p09K := rfl
def t_k4_p09 : ShorLoweringSetup where
  k := t_k4_p09K
  hk := by decide
  pts := t_k4_p09Pts
  hpts := t_k4_p09Hpts
  good := goodToomCookPoints_of_distinct t_k4_p09Hpts (by decide +kernel)
  ops := t_k4_p09Ops
  consumes := by decide +kernel
  returns := by decide +kernel

abbrev t_k3_intK : ℕ := 3
def t_k3_intPts : List Point := [Point.int 0, Point.int (-2), Point.int (-1), Point.int 1, Point.frac 0]
def t_k3_intOps : Prog t_k3_intK :=
  [ valid_ops.phaseProduct 0,
    valid_ops.addScaled 0 1 true 1,
    valid_ops.addScaled 0 2 false 2,
    valid_ops.phaseProduct 0,
    valid_ops.addScaled 0 1 false 0,
    valid_ops.addScaled 0 2 true 2,
    valid_ops.addScaled 0 2 false 0,
    valid_ops.phaseProduct 0,
    valid_ops.addScaled 0 1 false 1,
    valid_ops.phaseProduct 0,
    valid_ops.addScaled 0 1 true 0,
    valid_ops.addScaled 0 2 true 0,
    valid_ops.phaseProduct 2
  ]
theorem t_k3_intHpts : t_k3_intPts.length = q t_k3_intK := rfl
def t_k3_int : ShorLoweringSetup where
  k := t_k3_intK
  hk := by decide
  pts := t_k3_intPts
  hpts := t_k3_intHpts
  good := goodToomCookPoints_of_distinct t_k3_intHpts (by decide +kernel)
  ops := t_k3_intOps
  consumes := by decide +kernel
  returns := by decide +kernel

abbrev t_k3_fracK : ℕ := 3
def t_k3_fracPts : List Point := [Point.frac 0, Point.frac (-2), Point.int (-1), Point.int 1, Point.int 0]
def t_k3_fracOps : Prog t_k3_fracK :=
  [ valid_ops.phaseProduct 2,
    valid_ops.addScaled 2 1 true 1,
    valid_ops.addScaled 2 0 false 2,
    valid_ops.phaseProduct 2,
    valid_ops.addScaled 2 1 false 0,
    valid_ops.addScaled 2 0 true 2,
    valid_ops.addScaled 2 0 false 0,
    valid_ops.phaseProduct 2,
    valid_ops.addScaled 2 1 false 1,
    valid_ops.phaseProduct 2,
    valid_ops.addScaled 2 1 true 0,
    valid_ops.addScaled 2 0 true 0,
    valid_ops.phaseProduct 0
  ]
theorem t_k3_fracHpts : t_k3_fracPts.length = q t_k3_fracK := rfl
def t_k3_frac : ShorLoweringSetup where
  k := t_k3_fracK
  hk := by decide
  pts := t_k3_fracPts
  hpts := t_k3_fracHpts
  good := goodToomCookPoints_of_distinct t_k3_fracHpts (by decide +kernel)
  ops := t_k3_fracOps
  consumes := by decide +kernel
  returns := by decide +kernel

abbrev t_k2_posK : ℕ := 2
def t_k2_posPts : List Point := [Point.int 0, Point.frac 0, Point.int 1]
def t_k2_posOps : Prog t_k2_posK :=
  [ valid_ops.phaseProduct 0,
    valid_ops.phaseProduct 1,
    valid_ops.addScaled 0 1 false 0,
    valid_ops.phaseProduct 0,
    valid_ops.addScaled 0 1 true 0
  ]
theorem t_k2_posHpts : t_k2_posPts.length = q t_k2_posK := rfl
def t_k2_pos : ShorLoweringSetup where
  k := t_k2_posK
  hk := by decide
  pts := t_k2_posPts
  hpts := t_k2_posHpts
  good := goodToomCookPoints_of_distinct t_k2_posHpts (by decide +kernel)
  ops := t_k2_posOps
  consumes := by decide +kernel
  returns := by decide +kernel

abbrev t_k2_stop40K : ℕ := 2
def t_k2_stop40Pts : List Point := [Point.int 0, Point.frac 0, Point.int 1]
def t_k2_stop40Ops : Prog t_k2_stop40K :=
  [ valid_ops.shiftL 0 40,
    valid_ops.shiftR 0 40,
    valid_ops.phaseProduct 0,
    valid_ops.phaseProduct 1,
    valid_ops.addScaled 0 1 false 0,
    valid_ops.phaseProduct 0,
    valid_ops.addScaled 0 1 true 0
  ]
theorem t_k2_stop40Hpts : t_k2_stop40Pts.length = q t_k2_stop40K := rfl
def t_k2_stop40 : ShorLoweringSetup where
  k := t_k2_stop40K
  hk := by decide
  pts := t_k2_stop40Pts
  hpts := t_k2_stop40Hpts
  good := goodToomCookPoints_of_distinct t_k2_stop40Hpts (by decide +kernel)
  ops := t_k2_stop40Ops
  consumes := by decide +kernel
  returns := by decide +kernel

def policy : ShorPolicySubmission where
  bands := [(2348, t_k5_d4), (2200, t_k8_std), (2048, t_k7_vf), (1175, t_k7_vf_r0s20), (1101, t_k6_67), (1026, t_k8_std), (1025, t_k8_pos1), (551, t_k5_d4), (514, t_k5_cw90), (298, t_k4_p09), (295, t_k3_int), (276, t_k4_p09), (258, t_k3_frac), (148, t_k4_p09), (138, t_k3_int), (125, t_k4_p09), (120, t_k3_int), (112, t_k4_p09), (102, t_k3_int), (80, t_k3_frac), (79, t_k2_pos), (76, t_k3_int), (74, t_k3_frac), (70, t_k2_stop40), (69, t_k3_int), (66, t_k2_stop40), (65, t_k2_pos)]
  sorted := by decide
  negation := .oneQubit

def submittedDesign : Shor.SubmissionDesign := { readout := .semiclassical }

end PolicySubmission
