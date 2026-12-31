/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ReflectionBeltramiAction
public import Bolza.T3NativeTrialLaws
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Reflection of the three literal trial components on the Bolza curve. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeConeReflectionEntries

open GluedCurve

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

def trialSign (n : Fin 3) : ℝ := ![1, 1, -1] n

/-- Reflection changes only the sign of the third literal trial column. -/
theorem component_reflection {J : Type*} (s : Finset J) (coef : J → ℝ) (a b : J → ℕ)
    (c d : J → Fin 2) (i : Fin 3) (p : Space) :
    T3NativeTrialLaws.component s coef a b c d i (GlobalReflection.homeomorph p) =
      trialSign i * T3NativeTrialLaws.component s coef a b c d i p := by
  unfold T3NativeTrialLaws.component
  change EquivariantTrial.trial s coef a b c d (GlobalReflection.reflection p) i = _
  rw [EquivariantTrial.reflection_action]
  fin_cases i <;> simp [trialSign]

end Bolza.NativeConeReflectionEntries

#print axioms Bolza.NativeConeReflectionEntries.component_reflection
