/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.Antipodal
public import Bolza.GeneratorTransport
public import Bolza.GlobalQuarter

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Signed coordinate laws for the three native generators and the quarter turn. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeTraceCovariance

open GluedCurve GeneratorTransport

/-- The actual generator permutation on the frame and kernel axes. -/
def axes : Generator → Equiv.Perm (Fin 3)
  | .reciprocal => Equiv.refl _
  | .negation => Equiv.refl _
  | .cycle =>
    { toFun := fun i => i + 2
      invFun := fun i => i + 1
      left_inv := by intro i; fin_cases i <;> decide
      right_inv := by intro i; fin_cases i <;> decide }

theorem axes_index (g : Generator) (i : Fin 3) : axes g i = g.index i := by
  cases g <;> fin_cases i <;> rfl

/-- The trial signs are the entries of the checked sphere action. -/
def trialSign (g : Generator) (i : Fin 3) : ℝ :=
  SphereGeneratorAction.matrix g i (axes g i)

theorem trialSign_sq (g : Generator) (i : Fin 3) : trialSign g i ^ 2 = 1 := by
  cases g <;> fin_cases i <;>
    norm_num [trialSign, axes, SphereGeneratorAction.matrix,
      Octahedral.turnX, Octahedral.turnZ, Octahedral.cycle]

theorem coordinates_action (g : Generator) (p : Space) (i : Fin 3) :
    SphereGeneratorAction.coordinates (g.homeomorph p) i =
      trialSign g i * SphereGeneratorAction.coordinates p (axes g i) := by
  rw [SphereGeneratorAction.coordinate_matrix]
  cases g <;> fin_cases i <;>
    simp [trialSign, axes, SphereGeneratorAction.matrix, Octahedral.turnX, Octahedral.turnZ,
      Octahedral.cycle, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

end Bolza.NativeTraceCovariance

namespace Bolza.NativeQuarterCovariance

open GluedCurve

local notation "coord" => SphereGeneratorAction.coordinates
local notation "Q" => GlobalQuarter.homeomorph

/-- The quarter-turn permutation of the frame index, in the trial order `(Z, X, Y)`. -/
def framePerm : Equiv.Perm (Fin 3) where
  toFun := ![0, 2, 1]
  invFun := ![0, 2, 1]
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

/-- The quarter-turn signs of the frame index. -/
def frameSign : Fin 3 → ℝ := ![1, -1, 1]

theorem frameSign_sq (i : Fin 3) : frameSign i ^ 2 = 1 := by
  fin_cases i <;> norm_num [frameSign]

theorem coordinates_quarter (p : Space) :
    coord (Q p) = ![coord p 0, -coord p 2, coord p 1] :=
  GlobalQuarter.coordinate_law p

theorem coordinates_quarter_zero (p : Space) : coord (Q p) 0 = coord p 0 :=
  congrFun (coordinates_quarter p) 0

theorem coordinates_quarter_one (p : Space) : coord (Q p) 1 = -coord p 2 :=
  congrFun (coordinates_quarter p) 1

theorem coordinates_quarter_two (p : Space) : coord (Q p) 2 = coord p 1 :=
  congrFun (coordinates_quarter p) 2

theorem coordinates_quarter_apply (p : Space) (i : Fin 3) :
    coord (Q p) i = frameSign i * coord p (framePerm i) := by
  fin_cases i <;> simp [coordinates_quarter, frameSign, framePerm]

end Bolza.NativeQuarterCovariance

namespace Bolza.NativeFrozenBarriers

open GluedCurve

theorem coordinates_antipodal (p : Space) (i : Fin 3) :
    SphereGeneratorAction.coordinates (Antipodal.antipodal p) i =
      -SphereGeneratorAction.coordinates p i := by
  unfold SphereGeneratorAction.coordinates
  rw [Antipodal.sphere_action]
  fin_cases i <;> simp

end Bolza.NativeFrozenBarriers
