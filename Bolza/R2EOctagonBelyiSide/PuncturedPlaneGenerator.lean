/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2DCurvePeripheralMonodromy.Loops
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The positive half-radius circle generates the fundamental group of the plane punctured at 0. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.PuncturedPlaneGenerator

open Set Topology
open Bolza.R2CCyclicCoverIdentification.Base (U)
open Bolza.R2DCurvePeripheralMonodromy.Loops

abbrev PuncturedZero := {z : ℂ // z ≠ 0}

def forgetSecond : C(U, PuncturedZero) :=
  ⟨fun x => ⟨x.val, x.property.1⟩, continuous_subtypeVal.subtype_mk _⟩

def halfPoint : PuncturedZero := forgetSecond basePt

def halfLoop : Path halfPoint halfPoint := loop0.map forgetSecond.continuous

def halfGenerator : FundamentalGroup PuncturedZero halfPoint :=
  FundamentalGroup.fromPath (.mk halfLoop)

def expCover (w : ℂ) : PuncturedZero := ⟨Complex.exp w, Complex.exp_ne_zero w⟩

abbrev PeriodGroup := AddSubgroup.zmultiples fullTurn

def period : PeriodGroup := ⟨fullTurn, AddSubgroup.mem_zmultiples fullTurn⟩

theorem expCover_quotient : IsAddQuotientCoveringMap expCover PeriodGroup :=
  Complex.isAddQuotientCoveringMap_exp

def halfLog : expCover ⁻¹' ({halfPoint} : Set PuncturedZero) :=
  ⟨Complex.log (halfPoint : ℂ), Subtype.ext (Complex.exp_log halfPoint.property)⟩

def logLift : C(unitInterval, ℂ) :=
  ⟨fun s => halfLog.val + turn s, continuous_const.add turn_continuous⟩

theorem logLift_projection : expCover ∘ logLift = (halfLoop : unitInterval → PuncturedZero) := by
  funext s
  apply Subtype.ext
  change Complex.exp (Complex.log (halfPoint : ℂ) + turn s) = (loop0 s : ℂ)
  rw [Complex.exp_add, Complex.exp_log halfPoint.property, coe_loop0]
  change (1 / 2 : ℂ) * Complex.exp (turn s) = wave s / 2
  rw [wave]
  ring

theorem generator_period :
    expCover_quotient.fundamentalGroupEquiv halfLog halfGenerator =
      MulOpposite.op (Multiplicative.ofAdd period) := by
  change expCover_quotient.fundamentalGroupToMulOpposite halfLog
    (FundamentalGroup.fromPath (.mk halfLoop)) = _
  apply expCover_quotient.fundamentalGroupToMulOpposite_apply_mk_eq
    (Γ := logLift) logLift_projection
  · change halfLog.val + turn 0 = halfLog.val
    rw [turn_zero, add_zero]
  · change halfLog.val + turn 1 = fullTurn + halfLog.val
    rw [turn_one, add_comm]

/-- Every loop in the once-punctured plane is an integral power of the positive circle. -/
theorem exists_zpow_halfGenerator (γ : FundamentalGroup PuncturedZero halfPoint) :
    ∃ n : ℤ, halfGenerator ^ n = γ := by
  let E := expCover_quotient.fundamentalGroupEquiv halfLog
  have hper : (E γ).unop.toAdd.val ∈ AddSubgroup.zmultiples fullTurn := (E γ).unop.toAdd.property
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hper
  refine ⟨n, E.injective ?_⟩
  have he : E halfGenerator = MulOpposite.op (Multiplicative.ofAdd period) := generator_period
  rw [map_zpow, he]
  apply MulOpposite.unop_injective
  rw [MulOpposite.unop_zpow, MulOpposite.unop_op]
  apply Multiplicative.toAdd.injective
  rw [toAdd_zpow]
  apply Subtype.ext
  exact hn

end Bolza.R2EOctagonBelyiSide.PuncturedPlaneGenerator
