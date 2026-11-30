import ForShor.ShorVerification.Framework.ToomCookTable
import ForShor.ShorVerification.Framework.Policy
import ForShor.ShorVerification.Submission.Decide

namespace PolicySubmission

open Shor Operations

abbrev tab0_k5K : ℕ := 5
def tab0_k5Pts : List Point := [Point.frac 0, Point.int 0, Point.frac (-4), Point.frac 4, Point.frac 2, Point.frac (-2), Point.int 1, Point.int (-1), Point.int (-2)]
def tab0_k5Ops : Prog tab0_k5K :=
  [ valid_ops.phaseProduct 4
  , valid_ops.phaseProduct 0
  , valid_ops.addScaled 3 1 false 4
  , valid_ops.shiftL 2 4
  , valid_ops.addScaled 2 0 false 8
  , valid_ops.addScaled 2 3 true 2
  , valid_ops.addScaled 2 4 false 0
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 3 false 3
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 3 1 true 4
  , valid_ops.addScaled 2 4 true 0
  , valid_ops.addScaled 4 3 false 0
  , valid_ops.shiftR 2 2
  , valid_ops.addScaled 2 0 true 6
  , valid_ops.addScaled 2 4 false 0
  , valid_ops.addScaled 2 1 true 3
  , valid_ops.shiftL 0 4
  , valid_ops.addScaled 0 2 false 0
  , valid_ops.phaseProduct 0
  , valid_ops.addScaled 0 1 true 4
  , valid_ops.addScaled 0 3 true 2
  , valid_ops.phaseProduct 0
  , valid_ops.addScaled 0 2 true 0
  , valid_ops.addScaled 0 4 false 4
  , valid_ops.shiftL 2 4
  , valid_ops.addScaled 2 0 false 2
  , valid_ops.addScaled 2 4 true 4
  , valid_ops.shiftR 2 6
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 3 true 1
  , valid_ops.addScaled 2 1 true 1
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 0 3 false 2
  , valid_ops.shiftR 0 4
  , valid_ops.addScaled 2 0 true 0
  , valid_ops.addScaled 0 2 false 2
  , valid_ops.addScaled 0 4 true 0
  , valid_ops.addScaled 4 3 true 0
  , valid_ops.addScaled 0 4 false 4
  , valid_ops.addScaled 0 1 true 0
  , valid_ops.phaseProduct 0
  , valid_ops.addScaled 0 4 true 4
  , valid_ops.addScaled 0 2 true 2
  , valid_ops.addScaled 2 3 false 1
  , valid_ops.addScaled 0 1 false 1
  ]
theorem tab0_k5Hpts : tab0_k5Pts.length = q tab0_k5K := rfl
def tab0_k5 : ShorLoweringSetup where
  k := tab0_k5K
  hk := by decide
  pts := tab0_k5Pts
  hpts := tab0_k5Hpts
  good := goodToomCookPoints_of_distinct tab0_k5Hpts (by decide +kernel)
  ops := tab0_k5Ops
  consumes := by decide +kernel
  returns := by decide +kernel

abbrev tab1_k8K : ℕ := 8
def tab1_k8Pts : List Point := [Point.int 0, Point.frac 0, Point.int (-1), Point.int 1, Point.frac (-2), Point.frac 2, Point.int (-2), Point.int 2, Point.int (-4), Point.int 4, Point.frac (-4), Point.frac 4, Point.frac (-8), Point.frac 8, Point.int 8]
def tab1_k8Ops : Prog tab1_k8K :=
  [ valid_ops.phaseProduct 0
  , valid_ops.phaseProduct 7
  , valid_ops.addScaled 3 1 false 0
  , valid_ops.addScaled 3 5 false 0
  , valid_ops.addScaled 2 0 false 0
  , valid_ops.addScaled 2 4 false 0
  , valid_ops.addScaled 2 6 false 0
  , valid_ops.addScaled 3 7 false 0
  , valid_ops.addScaled 2 3 true 0
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 3 false 1
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 3 true 0
  , valid_ops.addScaled 2 6 true 0
  , valid_ops.addScaled 3 7 true 0
  , valid_ops.shiftL 2 4
  , valid_ops.addScaled 2 4 false 2
  , valid_ops.shiftL 3 4
  , valid_ops.addScaled 3 5 false 2
  , valid_ops.addScaled 4 0 true 0
  , valid_ops.addScaled 5 1 true 0
  , valid_ops.addScaled 2 0 false 5
  , valid_ops.addScaled 2 4 true 4
  , valid_ops.addScaled 3 1 false 5
  , valid_ops.addScaled 3 5 true 4
  , valid_ops.addScaled 2 6 false 0
  , valid_ops.addScaled 3 7 false 0
  , valid_ops.addScaled 3 2 true 1
  , valid_ops.phaseProduct 3
  , valid_ops.addScaled 3 2 false 2
  , valid_ops.phaseProduct 3
  , valid_ops.addScaled 3 2 true 1
  , valid_ops.addScaled 3 7 true 0
  , valid_ops.addScaled 2 6 true 0
  , valid_ops.addScaled 2 4 true 2
  , valid_ops.addScaled 3 5 true 2
  , valid_ops.addScaled 3 5 false 6
  , valid_ops.addScaled 2 4 false 6
  , valid_ops.addScaled 2 6 false 8
  , valid_ops.addScaled 3 7 false 8
  , valid_ops.addScaled 2 3 true 1
  , valid_ops.shiftR 2 2
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 3 false 0
  , valid_ops.phaseProduct 2
  , valid_ops.shiftL 2 2
  , valid_ops.addScaled 2 3 true 1
  , valid_ops.addScaled 2 6 true 8
  , valid_ops.addScaled 3 7 true 8
  , valid_ops.addScaled 2 0 true 0
  , valid_ops.addScaled 3 1 true 0
  , valid_ops.addScaled 2 0 true 1
  , valid_ops.addScaled 0 4 false 0
  , valid_ops.addScaled 3 1 true 1
  , valid_ops.addScaled 1 5 false 0
  , valid_ops.addScaled 2 0 true 6
  , valid_ops.addScaled 3 1 true 6
  , valid_ops.addScaled 2 0 false 8
  , valid_ops.addScaled 2 6 false 12
  , valid_ops.addScaled 3 1 false 8
  , valid_ops.addScaled 3 7 false 12
  , valid_ops.addScaled 2 3 true 2
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 3 false 3
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 3 true 2
  , valid_ops.addScaled 2 6 true 12
  , valid_ops.addScaled 2 4 true 8
  , valid_ops.shiftL 3 4
  , valid_ops.addScaled 3 7 true 16
  , valid_ops.addScaled 3 5 true 12
  , valid_ops.addScaled 2 4 false 0
  , valid_ops.shiftL 2 6
  , valid_ops.addScaled 2 6 false 2
  , valid_ops.addScaled 3 5 false 4
  , valid_ops.addScaled 3 7 false 0
  , valid_ops.addScaled 3 2 true 0
  , valid_ops.phaseProduct 3
  , valid_ops.addScaled 3 2 false 1
  , valid_ops.phaseProduct 3
  , valid_ops.addScaled 3 2 true 0
  , valid_ops.addScaled 3 7 true 0
  , valid_ops.addScaled 2 6 true 2
  , valid_ops.addScaled 3 1 true 4
  , valid_ops.addScaled 2 0 true 6
  , valid_ops.addScaled 2 0 false 4
  , valid_ops.addScaled 0 4 true 0
  , valid_ops.addScaled 3 1 false 2
  , valid_ops.addScaled 1 5 true 0
  , valid_ops.addScaled 2 0 false 16
  , valid_ops.addScaled 3 1 false 14
  , valid_ops.addScaled 2 0 true 14
  , valid_ops.addScaled 3 1 true 12
  , valid_ops.shiftL 2 3
  , valid_ops.addScaled 2 6 false 1
  , valid_ops.shiftL 3 4
  , valid_ops.addScaled 3 7 false 0
  , valid_ops.addScaled 3 2 true 2
  , valid_ops.phaseProduct 3
  , valid_ops.addScaled 3 2 false 3
  , valid_ops.phaseProduct 3
  , valid_ops.addScaled 3 2 true 2
  , valid_ops.addScaled 2 6 true 1
  , valid_ops.addScaled 3 7 true 0
  , valid_ops.addScaled 2 4 false 19
  , valid_ops.shiftR 3 3
  , valid_ops.addScaled 3 5 false 15
  , valid_ops.addScaled 3 5 true 3
  , valid_ops.addScaled 2 4 true 7
  , valid_ops.shiftR 2 7
  , valid_ops.addScaled 2 6 false 18
  , valid_ops.addScaled 3 7 false 21
  , valid_ops.addScaled 2 3 false 0
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 3 true 0
  , valid_ops.addScaled 2 6 true 18
  , valid_ops.addScaled 3 7 true 21
  , valid_ops.addScaled 2 0 true 0
  , valid_ops.addScaled 5 1 false 0
  , valid_ops.addScaled 3 1 true 3
  , valid_ops.addScaled 4 0 false 0
  , valid_ops.addScaled 2 4 true 12
  , valid_ops.shiftR 3 9
  , valid_ops.addScaled 3 5 true 6
  , valid_ops.shiftR 2 6
  ]
theorem tab1_k8Hpts : tab1_k8Pts.length = q tab1_k8K := rfl
def tab1_k8 : ShorLoweringSetup where
  k := tab1_k8K
  hk := by decide
  pts := tab1_k8Pts
  hpts := tab1_k8Hpts
  good := goodToomCookPoints_of_distinct tab1_k8Hpts (by decide +kernel)
  ops := tab1_k8Ops
  consumes := by decide +kernel
  returns := by decide +kernel

abbrev tab2_k7K : ℕ := 7
def tab2_k7Pts : List Point := [Point.int 0, Point.frac 0, Point.frac 8, Point.frac 4, Point.frac (-4), Point.frac 2, Point.frac (-2), Point.int 1, Point.int (-1), Point.int (-2), Point.int 2, Point.int (-4), Point.int 4]
def tab2_k7Ops : Prog tab2_k7K :=
  [ valid_ops.phaseProduct 0
  , valid_ops.phaseProduct 6
  , valid_ops.shiftL 4 3
  , valid_ops.addScaled 4 5 false 0
  , valid_ops.addScaled 4 3 false 6
  , valid_ops.shiftL 2 9
  , valid_ops.addScaled 2 4 false 0
  , valid_ops.addScaled 2 0 false 15
  , valid_ops.addScaled 2 1 false 12
  , valid_ops.addScaled 6 2 false 3
  , valid_ops.phaseProduct 6
  , valid_ops.addScaled 6 2 true 3
  , valid_ops.addScaled 2 0 true 15
  , valid_ops.addScaled 2 4 true 0
  , valid_ops.shiftR 2 9
  , valid_ops.shiftL 0 2
  , valid_ops.addScaled 0 1 true 0
  , valid_ops.addScaled 6 5 false 1
  , valid_ops.shiftL 4 1
  , valid_ops.addScaled 4 6 false 0
  , valid_ops.addScaled 4 3 true 6
  , valid_ops.addScaled 4 0 false 10
  , valid_ops.shiftL 2 8
  , valid_ops.addScaled 2 4 false 0
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 1 true 11
  , valid_ops.addScaled 2 3 true 7
  , valid_ops.addScaled 4 1 false 8
  , valid_ops.addScaled 2 5 true 3
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 4 true 0
  , valid_ops.shiftR 2 3
  , valid_ops.addScaled 2 6 false 1
  , valid_ops.addScaled 4 6 true 0
  , valid_ops.shiftR 4 1
  , valid_ops.addScaled 4 0 true 9
  , valid_ops.addScaled 2 0 false 5
  , valid_ops.addScaled 4 2 false 0
  , valid_ops.shiftR 4 1
  , valid_ops.phaseProduct 4
  , valid_ops.addScaled 2 5 false 0
  , valid_ops.shiftR 2 1
  , valid_ops.addScaled 4 3 true 4
  , valid_ops.addScaled 4 5 true 2
  , valid_ops.addScaled 4 1 true 6
  , valid_ops.phaseProduct 4
  , valid_ops.addScaled 4 2 true 0
  , valid_ops.shiftR 4 2
  , valid_ops.addScaled 2 0 true 4
  , valid_ops.addScaled 0 1 false 0
  , valid_ops.shiftR 0 2
  , valid_ops.addScaled 2 6 true 0
  , valid_ops.shiftR 2 3
  , valid_ops.shiftL 4 1
  , valid_ops.addScaled 4 3 true 0
  , valid_ops.shiftL 6 1
  , valid_ops.addScaled 6 4 false 0
  , valid_ops.addScaled 2 0 false 1
  , valid_ops.addScaled 6 2 false 0
  , valid_ops.shiftR 6 1
  , valid_ops.addScaled 1 3 false 0
  , valid_ops.shiftL 1 1
  , valid_ops.addScaled 1 6 false 0
  , valid_ops.phaseProduct 1
  , valid_ops.addScaled 1 6 true 0
  , valid_ops.shiftR 1 1
  , valid_ops.addScaled 6 5 true 1
  , valid_ops.phaseProduct 6
  , valid_ops.shiftL 6 1
  , valid_ops.addScaled 6 2 true 0
  , valid_ops.addScaled 2 6 false 4
  , valid_ops.addScaled 6 4 true 0
  , valid_ops.shiftR 6 1
  , valid_ops.shiftL 4 3
  , valid_ops.addScaled 4 0 false 0
  , valid_ops.addScaled 2 1 false 0
  , valid_ops.addScaled 1 3 true 0
  , valid_ops.addScaled 2 4 true 0
  , valid_ops.addScaled 4 5 false 4
  , valid_ops.shiftL 2 1
  , valid_ops.addScaled 2 4 true 0
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 1 5 false 4
  , valid_ops.addScaled 2 1 false 2
  , valid_ops.addScaled 2 3 false 4
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 1 true 1
  , valid_ops.addScaled 2 4 true 0
  , valid_ops.shiftR 2 2
  , valid_ops.addScaled 4 6 false 8
  , valid_ops.addScaled 1 5 true 4
  , valid_ops.addScaled 4 0 true 0
  , valid_ops.shiftR 4 3
  , valid_ops.addScaled 2 6 true 4
  , valid_ops.shiftL 5 8
  , valid_ops.addScaled 5 1 false 0
  , valid_ops.shiftL 4 7
  , valid_ops.addScaled 4 0 false 0
  , valid_ops.addScaled 4 5 true 2
  , valid_ops.addScaled 4 2 false 4
  , valid_ops.phaseProduct 4
  , valid_ops.addScaled 4 5 false 3
  , valid_ops.addScaled 4 3 false 7
  , valid_ops.phaseProduct 4
  , valid_ops.addScaled 4 2 true 4
  , valid_ops.addScaled 2 3 true 2
  , valid_ops.addScaled 4 5 true 2
  , valid_ops.addScaled 4 6 true 12
  , valid_ops.addScaled 4 0 true 0
  , valid_ops.shiftR 4 8
  , valid_ops.addScaled 5 1 true 0
  , valid_ops.shiftR 5 8
  ]
theorem tab2_k7Hpts : tab2_k7Pts.length = q tab2_k7K := rfl
def tab2_k7 : ShorLoweringSetup where
  k := tab2_k7K
  hk := by decide
  pts := tab2_k7Pts
  hpts := tab2_k7Hpts
  good := goodToomCookPoints_of_distinct tab2_k7Hpts (by decide +kernel)
  ops := tab2_k7Ops
  consumes := by decide +kernel
  returns := by decide +kernel

abbrev tab3_k7K : ℕ := 7
def tab3_k7Pts : List Point := [Point.int 0, Point.frac 0, Point.frac 8, Point.frac 4, Point.frac (-4), Point.frac 2, Point.frac (-2), Point.int 1, Point.int (-1), Point.int (-2), Point.int 2, Point.int (-4), Point.int 4]
def tab3_k7Ops : Prog tab3_k7K :=
  [ valid_ops.shiftL 6 15
  , valid_ops.shiftR 6 15
  , valid_ops.phaseProduct 0
  , valid_ops.phaseProduct 6
  , valid_ops.shiftL 4 3
  , valid_ops.addScaled 4 5 false 0
  , valid_ops.addScaled 4 3 false 6
  , valid_ops.shiftL 2 9
  , valid_ops.addScaled 2 4 false 0
  , valid_ops.addScaled 2 0 false 15
  , valid_ops.addScaled 2 1 false 12
  , valid_ops.addScaled 6 2 false 3
  , valid_ops.phaseProduct 6
  , valid_ops.addScaled 6 2 true 3
  , valid_ops.addScaled 2 0 true 15
  , valid_ops.addScaled 2 4 true 0
  , valid_ops.shiftR 2 9
  , valid_ops.shiftL 0 2
  , valid_ops.addScaled 0 1 true 0
  , valid_ops.addScaled 6 5 false 1
  , valid_ops.shiftL 4 1
  , valid_ops.addScaled 4 6 false 0
  , valid_ops.addScaled 4 3 true 6
  , valid_ops.addScaled 4 0 false 10
  , valid_ops.shiftL 2 8
  , valid_ops.addScaled 2 4 false 0
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 1 true 11
  , valid_ops.addScaled 2 3 true 7
  , valid_ops.addScaled 4 1 false 8
  , valid_ops.addScaled 2 5 true 3
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 4 true 0
  , valid_ops.shiftR 2 3
  , valid_ops.addScaled 2 6 false 1
  , valid_ops.addScaled 4 6 true 0
  , valid_ops.shiftR 4 1
  , valid_ops.addScaled 4 0 true 9
  , valid_ops.addScaled 2 0 false 5
  , valid_ops.addScaled 4 2 false 0
  , valid_ops.shiftR 4 1
  , valid_ops.phaseProduct 4
  , valid_ops.addScaled 2 5 false 0
  , valid_ops.shiftR 2 1
  , valid_ops.addScaled 4 3 true 4
  , valid_ops.addScaled 4 5 true 2
  , valid_ops.addScaled 4 1 true 6
  , valid_ops.phaseProduct 4
  , valid_ops.addScaled 4 2 true 0
  , valid_ops.shiftR 4 2
  , valid_ops.addScaled 2 0 true 4
  , valid_ops.addScaled 0 1 false 0
  , valid_ops.shiftR 0 2
  , valid_ops.addScaled 2 6 true 0
  , valid_ops.shiftR 2 3
  , valid_ops.shiftL 4 1
  , valid_ops.addScaled 4 3 true 0
  , valid_ops.shiftL 6 1
  , valid_ops.addScaled 6 4 false 0
  , valid_ops.addScaled 2 0 false 1
  , valid_ops.addScaled 6 2 false 0
  , valid_ops.shiftR 6 1
  , valid_ops.addScaled 1 3 false 0
  , valid_ops.shiftL 1 1
  , valid_ops.addScaled 1 6 false 0
  , valid_ops.phaseProduct 1
  , valid_ops.addScaled 1 6 true 0
  , valid_ops.shiftR 1 1
  , valid_ops.addScaled 6 5 true 1
  , valid_ops.phaseProduct 6
  , valid_ops.shiftL 6 1
  , valid_ops.addScaled 6 2 true 0
  , valid_ops.addScaled 2 6 false 4
  , valid_ops.addScaled 6 4 true 0
  , valid_ops.shiftR 6 1
  , valid_ops.shiftL 4 3
  , valid_ops.addScaled 4 0 false 0
  , valid_ops.addScaled 2 1 false 0
  , valid_ops.addScaled 1 3 true 0
  , valid_ops.addScaled 2 4 true 0
  , valid_ops.addScaled 4 5 false 4
  , valid_ops.shiftL 2 1
  , valid_ops.addScaled 2 4 true 0
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 1 5 false 4
  , valid_ops.addScaled 2 1 false 2
  , valid_ops.addScaled 2 3 false 4
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 1 true 1
  , valid_ops.addScaled 2 4 true 0
  , valid_ops.shiftR 2 2
  , valid_ops.addScaled 4 6 false 8
  , valid_ops.addScaled 1 5 true 4
  , valid_ops.addScaled 4 0 true 0
  , valid_ops.shiftR 4 3
  , valid_ops.addScaled 2 6 true 4
  , valid_ops.shiftL 5 8
  , valid_ops.addScaled 5 1 false 0
  , valid_ops.shiftL 4 7
  , valid_ops.addScaled 4 0 false 0
  , valid_ops.addScaled 4 5 true 2
  , valid_ops.addScaled 4 2 false 4
  , valid_ops.phaseProduct 4
  , valid_ops.addScaled 4 5 false 3
  , valid_ops.addScaled 4 3 false 7
  , valid_ops.phaseProduct 4
  , valid_ops.addScaled 4 2 true 4
  , valid_ops.addScaled 2 3 true 2
  , valid_ops.addScaled 4 5 true 2
  , valid_ops.addScaled 4 6 true 12
  , valid_ops.addScaled 4 0 true 0
  , valid_ops.shiftR 4 8
  , valid_ops.addScaled 5 1 true 0
  , valid_ops.shiftR 5 8
  ]
theorem tab3_k7Hpts : tab3_k7Pts.length = q tab3_k7K := rfl
def tab3_k7 : ShorLoweringSetup where
  k := tab3_k7K
  hk := by decide
  pts := tab3_k7Pts
  hpts := tab3_k7Hpts
  good := goodToomCookPoints_of_distinct tab3_k7Hpts (by decide +kernel)
  ops := tab3_k7Ops
  consumes := by decide +kernel
  returns := by decide +kernel

abbrev tab4_k6K : ℕ := 6
def tab4_k6Pts : List Point := [Point.int 0, Point.frac 0, Point.int 1, Point.int (-1), Point.int 2, Point.int (-2), Point.frac 2, Point.frac (-2), Point.int (-4), Point.frac 4, Point.frac (-4)]
def tab4_k6Ops : Prog tab4_k6K :=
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
theorem tab4_k6Hpts : tab4_k6Pts.length = q tab4_k6K := rfl
def tab4_k6 : ShorLoweringSetup where
  k := tab4_k6K
  hk := by decide
  pts := tab4_k6Pts
  hpts := tab4_k6Hpts
  good := goodToomCookPoints_of_distinct tab4_k6Hpts (by decide +kernel)
  ops := tab4_k6Ops
  consumes := by decide +kernel
  returns := by decide +kernel

abbrev tab5_k8K : ℕ := 8
def tab5_k8Pts : List Point := [Point.int 4, Point.int (-4), Point.frac 4, Point.frac (-4), Point.int 8, Point.int (-8), Point.frac 8, Point.frac (-8), Point.int 2, Point.int (-2), Point.frac 2, Point.frac (-2), Point.int (-1), Point.frac 0, Point.int 0]
def tab5_k8Ops : Prog tab5_k8K :=
  [ valid_ops.addScaled 3 5 false 4
  , valid_ops.addScaled 5 1 true 0
  , valid_ops.shiftL 3 4
  , valid_ops.addScaled 3 1 false 0
  , valid_ops.addScaled 3 7 false 12
  , valid_ops.shiftL 2 4
  , valid_ops.addScaled 2 4 false 8
  , valid_ops.addScaled 4 0 true 0
  , valid_ops.addScaled 2 0 false 0
  , valid_ops.addScaled 2 6 false 12
  , valid_ops.addScaled 2 3 false 2
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 3 true 3
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 3 false 2
  , valid_ops.addScaled 3 7 true 12
  , valid_ops.addScaled 3 5 true 8
  , valid_ops.addScaled 3 5 false 0
  , valid_ops.shiftL 3 4
  , valid_ops.addScaled 3 7 false 0
  , valid_ops.addScaled 2 6 true 12
  , valid_ops.addScaled 2 4 true 8
  , valid_ops.addScaled 2 4 false 0
  , valid_ops.shiftL 2 6
  , valid_ops.addScaled 2 6 false 2
  , valid_ops.addScaled 3 2 false 0
  , valid_ops.phaseProduct 3
  , valid_ops.addScaled 3 2 true 1
  , valid_ops.phaseProduct 3
  , valid_ops.addScaled 3 2 false 0
  , valid_ops.addScaled 3 7 true 0
  , valid_ops.addScaled 3 1 true 12
  , valid_ops.addScaled 3 1 false 2
  , valid_ops.addScaled 1 5 false 0
  , valid_ops.addScaled 3 1 false 14
  , valid_ops.addScaled 3 1 true 4
  , valid_ops.addScaled 3 7 false 20
  , valid_ops.addScaled 2 6 true 2
  , valid_ops.addScaled 2 0 true 14
  , valid_ops.addScaled 2 0 false 4
  , valid_ops.addScaled 0 4 false 0
  , valid_ops.addScaled 2 0 false 16
  , valid_ops.addScaled 2 0 true 6
  , valid_ops.addScaled 2 6 false 22
  , valid_ops.shiftR 2 4
  , valid_ops.addScaled 2 3 false 1
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 3 true 2
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 3 false 1
  , valid_ops.addScaled 3 7 true 20
  , valid_ops.addScaled 3 5 true 14
  , valid_ops.addScaled 3 5 false 2
  , valid_ops.shiftL 3 4
  , valid_ops.addScaled 3 7 false 0
  , valid_ops.addScaled 2 6 true 18
  , valid_ops.addScaled 2 4 true 12
  , valid_ops.addScaled 2 4 false 0
  , valid_ops.shiftL 2 6
  , valid_ops.addScaled 2 6 false 0
  , valid_ops.addScaled 3 2 false 3
  , valid_ops.phaseProduct 3
  , valid_ops.addScaled 3 2 true 4
  , valid_ops.phaseProduct 3
  , valid_ops.addScaled 3 2 false 3
  , valid_ops.addScaled 3 7 true 0
  , valid_ops.addScaled 3 1 false 14
  , valid_ops.addScaled 3 1 true 6
  , valid_ops.addScaled 1 5 true 0
  , valid_ops.addScaled 3 1 true 18
  , valid_ops.addScaled 3 1 false 10
  , valid_ops.addScaled 3 7 false 16
  , valid_ops.addScaled 2 6 true 0
  , valid_ops.addScaled 2 0 false 14
  , valid_ops.addScaled 2 0 true 6
  , valid_ops.addScaled 0 4 true 0
  , valid_ops.addScaled 2 0 true 18
  , valid_ops.addScaled 2 0 false 10
  , valid_ops.addScaled 2 6 false 16
  , valid_ops.addScaled 2 3 false 1
  , valid_ops.shiftR 2 10
  , valid_ops.phaseProduct 2
  , valid_ops.shiftR 3 8
  , valid_ops.addScaled 2 3 true 0
  , valid_ops.phaseProduct 2
  , valid_ops.shiftL 2 3
  , valid_ops.addScaled 2 3 false 2
  , valid_ops.addScaled 3 7 true 8
  , valid_ops.addScaled 3 5 true 6
  , valid_ops.addScaled 3 5 false 2
  , valid_ops.addScaled 3 7 false 0
  , valid_ops.addScaled 2 6 true 9
  , valid_ops.addScaled 2 4 true 7
  , valid_ops.addScaled 2 4 false 3
  , valid_ops.addScaled 2 6 false 1
  , valid_ops.addScaled 3 2 false 0
  , valid_ops.phaseProduct 3
  , valid_ops.addScaled 3 2 true 1
  , valid_ops.phaseProduct 3
  , valid_ops.addScaled 3 2 false 0
  , valid_ops.addScaled 3 7 true 0
  , valid_ops.addScaled 3 5 false 4
  , valid_ops.addScaled 3 1 true 5
  , valid_ops.addScaled 5 1 false 0
  , valid_ops.addScaled 3 5 true 2
  , valid_ops.addScaled 3 7 false 4
  , valid_ops.addScaled 2 6 true 1
  , valid_ops.addScaled 2 4 false 5
  , valid_ops.addScaled 2 0 true 6
  , valid_ops.addScaled 4 0 false 0
  , valid_ops.addScaled 2 4 true 3
  , valid_ops.addScaled 2 6 false 5
  , valid_ops.addScaled 2 3 true 1
  , valid_ops.shiftR 2 5
  , valid_ops.phaseProduct 2
  , valid_ops.shiftR 3 4
  , valid_ops.addScaled 2 3 false 0
  , valid_ops.addScaled 3 7 true 0
  , valid_ops.addScaled 3 5 true 0
  , valid_ops.addScaled 3 1 true 0
  , valid_ops.addScaled 2 6 true 0
  , valid_ops.addScaled 2 4 true 0
  , valid_ops.addScaled 2 0 true 0
  , valid_ops.phaseProduct 7
  , valid_ops.phaseProduct 0
  ]
theorem tab5_k8Hpts : tab5_k8Pts.length = q tab5_k8K := rfl
def tab5_k8 : ShorLoweringSetup where
  k := tab5_k8K
  hk := by decide
  pts := tab5_k8Pts
  hpts := tab5_k8Hpts
  good := goodToomCookPoints_of_distinct tab5_k8Hpts (by decide +kernel)
  ops := tab5_k8Ops
  consumes := by decide +kernel
  returns := by decide +kernel

abbrev tab6_k5K : ℕ := 5
def tab6_k5Pts : List Point := [Point.int 0, Point.frac 0, Point.frac (-4), Point.frac 4, Point.frac 2, Point.frac (-2), Point.int 1, Point.int (-1), Point.int (-2)]
def tab6_k5Ops : Prog tab6_k5K :=
  [ valid_ops.phaseProduct 0
  , valid_ops.phaseProduct 4
  , valid_ops.addScaled 3 1 false 4
  , valid_ops.addScaled 2 0 false 4
  , valid_ops.shiftL 2 2
  , valid_ops.addScaled 2 3 true 0
  , valid_ops.shiftL 2 2
  , valid_ops.addScaled 2 4 false 0
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 3 false 3
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 3 1 true 4
  , valid_ops.addScaled 2 4 true 0
  , valid_ops.shiftR 2 2
  , valid_ops.addScaled 4 3 false 0
  , valid_ops.addScaled 2 0 true 6
  , valid_ops.addScaled 2 4 false 0
  , valid_ops.addScaled 2 1 true 3
  , valid_ops.shiftL 0 4
  , valid_ops.addScaled 0 2 false 0
  , valid_ops.phaseProduct 0
  , valid_ops.addScaled 0 1 true 4
  , valid_ops.addScaled 0 3 true 2
  , valid_ops.phaseProduct 0
  , valid_ops.addScaled 0 2 true 0
  , valid_ops.shiftR 0 2
  , valid_ops.addScaled 0 4 false 2
  , valid_ops.addScaled 2 0 false 0
  , valid_ops.addScaled 2 4 true 0
  , valid_ops.shiftR 2 2
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 3 true 1
  , valid_ops.addScaled 2 1 true 1
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 0 3 false 0
  , valid_ops.shiftR 0 2
  , valid_ops.addScaled 2 0 true 0
  , valid_ops.addScaled 0 2 false 2
  , valid_ops.addScaled 0 4 true 0
  , valid_ops.addScaled 4 3 true 0
  , valid_ops.addScaled 0 4 false 4
  , valid_ops.addScaled 0 1 true 0
  , valid_ops.phaseProduct 0
  , valid_ops.addScaled 0 4 true 4
  , valid_ops.addScaled 0 2 true 2
  , valid_ops.addScaled 2 3 false 1
  , valid_ops.addScaled 0 1 false 1
  ]
theorem tab6_k5Hpts : tab6_k5Pts.length = q tab6_k5K := rfl
def tab6_k5 : ShorLoweringSetup where
  k := tab6_k5K
  hk := by decide
  pts := tab6_k5Pts
  hpts := tab6_k5Hpts
  good := goodToomCookPoints_of_distinct tab6_k5Hpts (by decide +kernel)
  ops := tab6_k5Ops
  consumes := by decide +kernel
  returns := by decide +kernel

abbrev tab7_k4K : ℕ := 4
def tab7_k4Pts : List Point := [Point.int 0, Point.frac 0, Point.int 2, Point.int (-2), Point.int (-1), Point.frac (-2), Point.frac 2]
def tab7_k4Ops : Prog tab7_k4K :=
  [ valid_ops.phaseProduct 0
  , valid_ops.phaseProduct 3
  , valid_ops.addScaled 0 2 false 2
  , valid_ops.addScaled 1 3 false 2
  , valid_ops.addScaled 0 1 false 1
  , valid_ops.phaseProduct 0
  , valid_ops.addScaled 0 1 true 2
  , valid_ops.phaseProduct 0
  , valid_ops.addScaled 0 1 false 0
  , valid_ops.addScaled 1 3 true 2
  , valid_ops.addScaled 3 2 true 0
  , valid_ops.addScaled 0 3 false 2
  , valid_ops.addScaled 0 3 true 0
  , valid_ops.phaseProduct 0
  , valid_ops.addScaled 0 3 false 0
  , valid_ops.addScaled 3 0 true 2
  , valid_ops.addScaled 0 1 false 0
  , valid_ops.addScaled 2 0 false 2
  , valid_ops.addScaled 3 2 true 0
  , valid_ops.phaseProduct 3
  , valid_ops.addScaled 3 2 false 2
  , valid_ops.phaseProduct 3
  , valid_ops.addScaled 3 1 true 2
  , valid_ops.addScaled 3 2 true 1
  , valid_ops.addScaled 2 0 true 2
  ]
theorem tab7_k4Hpts : tab7_k4Pts.length = q tab7_k4K := rfl
def tab7_k4 : ShorLoweringSetup where
  k := tab7_k4K
  hk := by decide
  pts := tab7_k4Pts
  hpts := tab7_k4Hpts
  good := goodToomCookPoints_of_distinct tab7_k4Hpts (by decide +kernel)
  ops := tab7_k4Ops
  consumes := by decide +kernel
  returns := by decide +kernel

abbrev tab8_k3K : ℕ := 3
def tab8_k3Pts : List Point := [Point.int 0, Point.int (-2), Point.int (-1), Point.int 1, Point.frac 0]
def tab8_k3Ops : Prog tab8_k3K :=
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
theorem tab8_k3Hpts : tab8_k3Pts.length = q tab8_k3K := rfl
def tab8_k3 : ShorLoweringSetup where
  k := tab8_k3K
  hk := by decide
  pts := tab8_k3Pts
  hpts := tab8_k3Hpts
  good := goodToomCookPoints_of_distinct tab8_k3Hpts (by decide +kernel)
  ops := tab8_k3Ops
  consumes := by decide +kernel
  returns := by decide +kernel

abbrev tab9_k3K : ℕ := 3
def tab9_k3Pts : List Point := [Point.frac 0, Point.frac (-2), Point.int (-1), Point.int 1, Point.int 0]
def tab9_k3Ops : Prog tab9_k3K :=
  [ valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 1 true 1
  , valid_ops.addScaled 2 0 false 2
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 1 false 0
  , valid_ops.addScaled 2 0 true 2
  , valid_ops.addScaled 2 0 false 0
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 1 false 1
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 1 true 0
  , valid_ops.addScaled 2 0 true 0
  , valid_ops.phaseProduct 0
  ]
theorem tab9_k3Hpts : tab9_k3Pts.length = q tab9_k3K := rfl
def tab9_k3 : ShorLoweringSetup where
  k := tab9_k3K
  hk := by decide
  pts := tab9_k3Pts
  hpts := tab9_k3Hpts
  good := goodToomCookPoints_of_distinct tab9_k3Hpts (by decide +kernel)
  ops := tab9_k3Ops
  consumes := by decide +kernel
  returns := by decide +kernel

abbrev tab10_k2K : ℕ := 2
def tab10_k2Pts : List Point := [Point.int 0, Point.frac 0, Point.int 1]
def tab10_k2Ops : Prog tab10_k2K :=
  [ valid_ops.phaseProduct 0
  , valid_ops.phaseProduct 1
  , valid_ops.addScaled 0 1 false 0
  , valid_ops.phaseProduct 0
  , valid_ops.addScaled 0 1 true 0
  ]
theorem tab10_k2Hpts : tab10_k2Pts.length = q tab10_k2K := rfl
def tab10_k2 : ShorLoweringSetup where
  k := tab10_k2K
  hk := by decide
  pts := tab10_k2Pts
  hpts := tab10_k2Hpts
  good := goodToomCookPoints_of_distinct tab10_k2Hpts (by decide +kernel)
  ops := tab10_k2Ops
  consumes := by decide +kernel
  returns := by decide +kernel

abbrev tab11_k2K : ℕ := 2
def tab11_k2Pts : List Point := [Point.int 0, Point.frac 0, Point.int 1]
def tab11_k2Ops : Prog tab11_k2K :=
  [ valid_ops.shiftL 0 40
  , valid_ops.shiftR 0 40
  , valid_ops.phaseProduct 0
  , valid_ops.phaseProduct 1
  , valid_ops.addScaled 0 1 false 0
  , valid_ops.phaseProduct 0
  , valid_ops.addScaled 0 1 true 0
  ]
theorem tab11_k2Hpts : tab11_k2Pts.length = q tab11_k2K := rfl
def tab11_k2 : ShorLoweringSetup where
  k := tab11_k2K
  hk := by decide
  pts := tab11_k2Pts
  hpts := tab11_k2Hpts
  good := goodToomCookPoints_of_distinct tab11_k2Hpts (by decide +kernel)
  ops := tab11_k2Ops
  consumes := by decide +kernel
  returns := by decide +kernel

def policy : ShorPolicySubmission where
  bands := [(2348, tab0_k5), (2200, tab1_k8), (2048, tab2_k7), (1175, tab3_k7), (1101, tab4_k6), (1026, tab1_k8), (1025, tab5_k8), (551, tab0_k5), (514, tab6_k5), (298, tab7_k4), (295, tab8_k3), (276, tab7_k4), (258, tab9_k3), (148, tab7_k4), (138, tab8_k3), (125, tab7_k4), (120, tab8_k3), (112, tab7_k4), (102, tab8_k3), (80, tab9_k3), (79, tab10_k2), (76, tab8_k3), (74, tab9_k3), (70, tab11_k2), (69, tab8_k3), (66, tab11_k2), (65, tab10_k2)]
  sorted := by decide

def submittedDesign : Shor.SubmissionDesign := { readout := .semiclassical }

end PolicySubmission
