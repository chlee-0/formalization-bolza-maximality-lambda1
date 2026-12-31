/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.KYGlobal.Decrease
import Bolza.PaperSkeleton.KYGlobal.MarkedWitness
import Bolza.PaperSkeleton.LocalQualitative

/-! The marked KY comparison in the closed ball of radius 0.30.
The local endpoint uses the realized family agreement and one moduli neighborhood. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.KYGlobal.MarkedLocal

open Model Reference HarmonicModel Local
open KYBall
open KYBall.MarkedFrameTypes (markedGeometry)
open LocalMaxTopComponents (RealizedMember)
open NativeRegionTwoFamily (memberLambda)
open WPNativeBolzaEvaluation (normedGroup)
open KYGlobal.MarkedWitness (witness)
open scoped Topology

variable (inputs : Inputs.KYInputs markedGeometry witness.cover)

include inputs

/-- Each realized member of a field with norm at most 0.30 is below the actual Bolza eigenvalue. -/
theorem member_lt {F : WPNativeBeltramiComplex.fields witness.geometry.rho}
    (M : RealizedMember witness.geometry witness.systoleInput F) (hF : wpNorm witness F ≤ 3 / 10) :
    memberLambda M.cover < BolzaSpectralInput.lambdaB witness.geometry witness.cover :=
  Statement.coefficientDecrease_of_kyDecrease witness.geometry witness.cover witness.systoleInput le_rfl
    (Decrease.kyDecrease_of_inputs_and_axis_marks witness.cover witness.systoleInput inputs) M.t M.xh M.yh M.positive
    ((LocalMaxTop.realized_norm witness.geometry witness.systoleInput F M).trans_le hF) M.unit M.small M.cover

/-- A surface that is one realized member of such a field has a smaller first eigenvalue than the Bolza surface. -/
theorem surface_lt {X : Surface} {F : WPNativeBeltramiComplex.fields witness.geometry.rho} (hF : wpNorm witness F ≤ 3 / 10)
    (h : ∃ (M : RealizedMember witness.geometry witness.systoleInput F) (o : MemberOrientation witness M),
      OrientedIsometric X (memberSurface witness M o)) :
    lambda1 X < lambda1 (surface witness) := by
  obtain ⟨M, o, ho⟩ := h
  rw [_root_.Bolza.PaperSkeleton.IsometricSpectrum.isometricSpectrum _ _ (oriented_to_isometric ho), member_lambda_eq witness M o,
    lambda_eq witness]
  exact member_lt inputs M hF

/-- The marked theta ball from a realized member at each field in the ball. -/
theorem ball (chart : HarmonicChart witness)
    (agreement : ∀ F : WPNativeBeltramiComplex.fields witness.geometry.rho, 0 < wpNorm witness F → wpNorm witness F ≤ radius →
      ∃ (M : RealizedMember witness.geometry witness.systoleInput F) (o : MemberOrientation witness M),
        OrientedIsometric (chart.member F).val (memberSurface witness M o)) :
    BolzaBall witness chart := fun F hp hr =>
  surface_lt inputs (hr.trans (by norm_num [radius])) (agreement F hp hr)

/-- Strict local maximality at Bolza from agreement below one radius
and the image of that ball. Spectral comparison forces the zero field
to represent the Bolza point. -/
theorem strict_local [TopologicalSpace ModuliPoint] (gB : HasGenus (surface witness) 2) (chart : HarmonicChart witness)
    {r : ℝ} (hr : r ≤ 3 / 10)
    (agreement : ∀ F : WPNativeBeltramiComplex.fields witness.geometry.rho, 0 < wpNorm witness F → wpNorm witness F < r →
      ∃ (M : RealizedMember witness.geometry witness.systoleInput F) (o : MemberOrientation witness M),
        OrientedIsometric (chart.member F).val (memberSurface witness M o))
    (image : (moduliPoint ∘ chart.member) '' {F | wpNorm witness F < r} ∈ 𝓝 (moduliPoint ⟨surface witness, gB⟩)) :
    StrictLocal ⟨surface witness, gB⟩ := by
  letI := normedGroup witness.systoleInput witness.geometry
  have hlt (F : WPNativeBeltramiComplex.fields witness.geometry.rho) (h₀ : F ≠ 0) (hF : wpNorm witness F < r) :
      lambda1 (chart.member F).val < lambda1 (surface witness) :=
    surface_lt inputs (hF.le.trans hr) (agreement F (norm_pos_iff.mpr h₀) hF)
  have spectrum {X Y : GenusTwo} (h : moduliPoint X = moduliPoint Y) : lambda1 X.val = lambda1 Y.val :=
    _root_.Bolza.PaperSkeleton.IsometricSpectrum.isometricSpectrum _ _ (oriented_to_isometric (member_of_same_moduli_point h))
  have center : moduliPoint (chart.member 0) = moduliPoint ⟨surface witness, gB⟩ := by
    obtain ⟨F, hF, he⟩ := mem_of_mem_nhds image
    change moduliPoint (chart.member F) = _ at he
    by_cases h₀ : F = 0
    · rwa [h₀] at he
    · exact absurd (spectrum he) (hlt F h₀ hF).ne
  refine ⟨interior _, isOpen_interior, mem_interior_iff_mem_nhds.mpr image, fun Y hY hne => ?_⟩
  obtain ⟨F, hF, he⟩ := interior_subset hY
  change moduliPoint (chart.member F) = moduliPoint Y at he
  have h₀ : F ≠ 0 := fun h => hne (by rw [← he, h, center])
  exact (spectrum he).symm.trans_lt (hlt F h₀ hF)

end Bolza.PaperSkeleton.KYGlobal.MarkedLocal

set_option pp.fullNames true in
#print axioms Bolza.PaperSkeleton.KYGlobal.MarkedLocal.member_lt
set_option pp.fullNames true in
#print axioms Bolza.PaperSkeleton.KYGlobal.MarkedLocal.surface_lt
set_option pp.fullNames true in
#print axioms Bolza.PaperSkeleton.KYGlobal.MarkedLocal.ball
set_option pp.fullNames true in
#print axioms Bolza.PaperSkeleton.KYGlobal.MarkedLocal.strict_local
