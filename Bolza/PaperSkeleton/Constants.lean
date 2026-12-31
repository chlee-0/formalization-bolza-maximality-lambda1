/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Data.Real.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.Constants


def epsilon : ℝ := 31 / 20
def thinBound : ℝ := 3823719 / 1000000
def cutLength : ℝ := 7538 / 1000
def cutBound : ℝ := 3838161 / 1000000
def threshold : ℝ := 3838882375554 / 1000000000000

end Bolza.PaperSkeleton.Constants
