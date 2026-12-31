/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.NativeDirectionCapTransferBase
public import Bolza.ReflectionBeltramiAction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Conjugation under the reflection preserves the three squared norms. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeDirectionCapTransferReflection

open GluedCurve
open NativeDirectionCapTransferBase (directionSq directionSq_eq_source sq_of_phase)

theorem reflection_sq (G : WPNativeBolzaEvaluation.Geometry) (k : Fin 3) (p : Space) :
    directionSq G k (GlobalReflection.homeomorph p) = directionSq G k p := by
  obtain ⟨phase, hPhase, _, h⟩ :=
    ReflectionBeltramiAction.cell_beltrami_at G MeasurableFrame.canonicalCover p
  have hSign : GlobalReflection.sign k ^ 2 = 1 := by
    fin_cases k <;> norm_num [GlobalReflection.sign]
  rw [directionSq_eq_source, directionSq_eq_source]
  simpa only [Complex.norm_conj] using sq_of_phase hPhase hSign (h k)

end Bolza.NativeDirectionCapTransferReflection
