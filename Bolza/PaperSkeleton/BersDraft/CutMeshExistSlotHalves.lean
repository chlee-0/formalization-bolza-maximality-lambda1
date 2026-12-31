/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Data.Real.Basic

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotHalves

open Set

variable {Y : Type*}

def strictHalf (f : Y → ℝ) (b : Bool) : Set Y :=
  {y | if b then 0 < f y else f y < 0}

def closedHalf (f : Y → ℝ) (b : Bool) : Set Y :=
  {y | if b then 0 ≤ f y else f y ≤ 0}

end Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotHalves
