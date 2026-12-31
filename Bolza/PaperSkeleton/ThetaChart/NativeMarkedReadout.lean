/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.LocalMaxFamilyMarking
import Bolza.NativeMemberBeltramiChart
import Bolza.PaperSkeleton.ThetaChart.QCMarkedBeltramiAgreement
import Bolza.PaperSkeleton.ThetaChart.QCNativeCoefficient
import Bolza.PaperSkeleton.HarmonicModel

/-! Compare physical marked covers at a single literal harmonic coefficient.
The actual classical chart and its local openness are separate inputs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.PaperSkeleton.ThetaChart.NativeMarkedReadout

open Model Reference HarmonicModel LocalMaxTopComponents
open LocalMaxFamilyMarking (MarkedBeltramiLift)
open WPNativeBeltramiDifferential
open WPNativeQuadraticPullback (upperExpression upperExpression_apply upper_source_mem)
open scoped ContDiff Manifold Topology UpperHalfPlane

/-- Both cover markings are measured against the same reference fibers and
the preferred coefficient of the same native harmonic field. -/
structure CoverMarking (B : BolzaWitness)
    (F : WPNativeBeltramiComplex.fields B.geometry.rho) (X : GenusTwo) (U : ℍ ≃ₜ ℍ) : Prop where
  analytic : ∀ z : ℍ, AnalyticAt ℝ (upperExpression U) (z : ℂ)
  beltrami : ∀ z : ℍ,
    let L := fderiv ℝ (upperExpression U) (z : ℂ)
    antiPart L = WPNativeUpperPlanarLInfinity.zeroExtend
        (QCNativeCoefficient.coverCoefficient B.geometry B.systoleInput F) (z : ℂ) *
      linearPart L ∧ 0 < realDet L
  fibers : ∀ z w : ℍ, X.val.projection (U z) = X.val.projection (U w) ↔
    B.geometry.projection z = B.geometry.projection w

/-- The identity marking of a realized member gives the reference fibers
and reads the Beltrami coefficient through its field equality. -/
theorem coverMarking_of_realized (B : BolzaWitness)
    {F : WPNativeBeltramiComplex.fields B.geometry.rho}
    (M : RealizedMember B.geometry B.systoleInput F) (o : MemberOrientation B M)
    (g : HasGenus (memberSurface B M o) 2) (U : ℍ ≃ₜ ℍ)
    (hU : MarkedBeltramiLift B.geometry M.cover U) :
    CoverMarking B F ⟨memberSurface B M o, g⟩ U := by
  refine ⟨fun z => hU.analytic (z : ℂ) z.im_pos, ?_, ?_⟩
  · intro z
    rw [← QCNativeCoefficient.memberCoefficient_eq_zeroExtend B.geometry B.systoleInput M]
    exact hU.beltrami z
  · intro z w
    change M.cover.prh (U z) = M.cover.prh (U w) ↔ _
    rw [hU.projection z, hU.projection w]

private theorem strict_coefficient {L : ℂ →L[ℝ] ℂ} {μ : ℂ}
    (he : antiPart L = μ * linearPart L) (hdet : 0 < realDet L) :
    ‖μ‖ < 1 ∧ linearPart L ≠ 0 := by
  rw [beltrami_determinant L μ he] at hdet
  have hμ : 0 < 1 - Complex.normSq μ := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn (Complex.normSq_nonneg _))) hdet
  refine ⟨(sq_lt_sq₀ (norm_nonneg μ) zero_le_one).mp ?_, ?_⟩
  · rw [one_pow, ← Complex.normSq_eq_norm_sq]
    exact sub_pos.mp hμ
  · intro hz
    simp [hz] at hdet

private theorem inverse_analytic (U : ℍ ≃ₜ ℍ) (z : ℍ) (μ : ℂ)
    (hAnalytic : AnalyticAt ℝ (upperExpression U) (z : ℂ))
    (he : antiPart (fderiv ℝ (upperExpression U) (z : ℂ)) =
      μ * linearPart (fderiv ℝ (upperExpression U) (z : ℂ)))
    (hdet : 0 < realDet (fderiv ℝ (upperExpression U) (z : ℂ))) :
    AnalyticAt ℝ (upperExpression U.symm) (U z : ℂ) := by
  obtain ⟨hμ, hL⟩ := strict_coefficient he hdet
  obtain ⟨e, hz, hEq, hInv⟩ := NativeMemberBeltramiChart.analytic_inverse_of_beltrami
    (upperExpression U) (z : ℂ) μ hAnalytic hμ he hL
  rw [upperExpression_apply] at hInv
  have hContinuous : ContinuousAt (upperExpression U.symm) (U z : ℂ) :=
    UpperHalfPlane.continuous_coe.continuousAt.comp
      (U.symm.continuous.continuousAt.comp
        (UpperHalfPlane.contMDiffAt_ofComplex (n := ω) (U z).im_pos).continuousAt)
  have hNear : ∀ᶠ w in 𝓝 (U z : ℂ), upperExpression U.symm w ∈ e.source := by
    apply hContinuous.preimage_mem_nhds
    rw [upperExpression_apply, U.symm_apply_apply]
    exact e.open_source.mem_nhds hz
  apply hInv.congr
  filter_upwards [hNear, UpperHalfPlane.ofComplex.open_source.mem_nhds (upper_source_mem (U z))]
    with w hw hUpper
  have hValue : e (upperExpression U.symm w) = w := by
    rw [hEq]
    change (upperExpression U ∘ upperExpression U.symm) w = w
    rw [← NativeMemberBeltramiComposition.upperExpression_comp]
    change (U (U.symm (UpperHalfPlane.ofComplex w)) : ℂ) = w
    rw [U.apply_symm_apply]
    exact UpperHalfPlane.ofComplex.left_inv hUpper
  calc
    e.symm w = e.symm (e (upperExpression U.symm w)) := congrArg (fun v => e.symm v) hValue.symm
    _ = upperExpression U.symm w := e.left_inv hw

/-- A common harmonically marked cover determines one oriented moduli point.
The positive Jacobians supply the inverse regularity used by the transition. -/
theorem moduliPoint_eq (B : BolzaWitness)
    {F : WPNativeBeltramiComplex.fields B.geometry.rho} {X Y : GenusTwo}
    {U V : ℍ ≃ₜ ℍ} (hU : CoverMarking B F X U) (hV : CoverMarking B F Y V) :
    Model.moduliPoint X = Model.moduliPoint Y := by
  let μ := WPNativeUpperPlanarLInfinity.zeroExtend
    (QCNativeCoefficient.coverCoefficient B.geometry B.systoleInput F)
  refine QCMarkedBeltramiAgreement.moduli_eq_of_marked_beltrami X Y U V μ
    (fun z => (hU.analytic z).differentiableAt) ?_
    (fun z => (hV.analytic z).differentiableAt) ?_
    (fun z => (hU.beltrami z).1) (fun z => (hV.beltrami z).1)
    (fun z => (strict_coefficient (hU.beltrami z).1 (hU.beltrami z).2).1)
    (fun z w => (hU.fibers z w).trans (hV.fibers z w).symm)
  · intro w
    obtain ⟨z, rfl⟩ := U.surjective w
    exact (inverse_analytic U z (μ (z : ℂ)) (hU.analytic z)
      (hU.beltrami z).1 (hU.beltrami z).2).differentiableAt
  · intro w
    obtain ⟨z, rfl⟩ := V.surjective w
    exact (inverse_analytic V z (μ (z : ℂ)) (hV.analytic z)
      (hV.beltrami z).1 (hV.beltrami z).2).differentiableAt

#print axioms coverMarking_of_realized
#print axioms moduliPoint_eq

end Bolza.PaperSkeleton.ThetaChart.NativeMarkedReadout
