/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.NativeDirectionCapTransferBase
public import Bolza.NativeQuarterBeltrami
public import Bolza.NativeQuarterCovariance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The quarter turn uses the permutation of the source directions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeDirectionCapTransferQuarter

open GluedCurve
open NativeDirectionCapTransferBase (directionSq directionSq_eq_source sq_of_phase)

theorem quarter_sq (G : WPNativeBolzaEvaluation.Geometry) (k : Fin 3) (p : Space) :
    directionSq G k (GlobalQuarter.homeomorph p) =
      directionSq G (NativeQuarterCovariance.dirPerm k) p := by
  obtain ⟨phase, hPhase, _, h⟩ :=
    NativeQuarterBeltrami.cell_beltrami_at G MeasurableFrame.canonicalCover p
  have hSign : NativeQuarterSource.sourceSign k ^ 2 = 1 := by
    fin_cases k <;> norm_num [NativeQuarterSource.sourceSign]
  rw [directionSq_eq_source, directionSq_eq_source, NativeQuarterCovariance.dirPerm_apply]
  exact sq_of_phase hPhase hSign (h k)

end Bolza.NativeDirectionCapTransferQuarter
