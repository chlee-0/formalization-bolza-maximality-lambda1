/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionBankPlane
import Bolza.ThinPartFermiCovering
import Bolza.ThinPartIsometryAnalytic
import Mathlib.Tactic.Abel

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionTwistRegularity

open Set Filter Topology Model Theta
open MetricPants.ActualCutInputs (CutInputs)
open MetricPants.CutCollarLift (signedRadius)
open MetricPants.FermiStrips (chart)
open ThetaFamily.CuffCircle (period)
open ThetaFamily.Dumbbell.RealizeCutPants (CutPants)
open ThetaFamily.Dumbbell.RealizeMarkedCuts (angularSign)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open ThinPartFermi (Plane)
open ThinPartFermiCovering (lift_analytic inverse_analytic coe_analytic)
open ThinPartIsometryAnalytic (isometry_analytic)
open ThinPartUniformizingAction (nativeSL2)
open WPNativeQuadraticPullback (upperExpression)
open AC0070ThetaDistortionBankPlane (fixedBankPlane)
open AC0070ThetaDistortionFermiFrame (liftedShear halfTwist_hasFDerivAt)
open AC0070ThetaDistortionSewing (halfTwist)
open scoped UpperHalfPlane Manifold ContDiff Topology

local notation "K" => thetaHexagon BolzaFN.lengths
local notation "CP" => 𝓘(ℝ, Plane)
local notation "CH" => 𝓘(ℝ, ℂ)

private def bankAffine (r a : Bool) (c : ℝ) : Plane ≃ₜ Plane where
  toFun q := (signedRadius r q.1, c + angularSign a * q.2)
  invFun q := (signedRadius r q.1, angularSign a * (q.2 - c))
  left_inv q := by
    cases r <;> cases a <;> apply Prod.ext <;> simp [signedRadius, angularSign] <;> abel
  right_inv q := by
    cases r <;> cases a <;> apply Prod.ext <;> simp [signedRadius, angularSign] <;> abel
  continuous_toFun := by
    have h : Continuous (fun q : Plane => signedRadius r q.1) := by
      cases r
      · exact continuous_fst.neg
      · exact continuous_fst
    exact h.prodMk (continuous_const.add (continuous_const.mul continuous_snd))
  continuous_invFun := by
    have h : Continuous (fun q : Plane => signedRadius r q.1) := by
      cases r
      · exact continuous_fst.neg
      · exact continuous_fst
    exact h.prodMk (continuous_const.mul (continuous_snd.sub continuous_const))

private theorem bankAffine_analytic (r a : Bool) (c : ℝ) :
    ContMDiff CP CP ω (bankAffine r a c) := by
  have h : ContDiff ℝ ω (fun q : Plane => signedRadius r q.1) := by
    cases r
    · exact contDiff_fst.neg
    · exact contDiff_fst
  exact (h.prodMk (contDiff_const.add (contDiff_const.mul contDiff_snd))).contMDiff

private theorem bankAffine_inv_analytic (r a : Bool) (c : ℝ) :
    ContMDiff CP CP ω (bankAffine r a c).symm := by
  have h : ContDiff ℝ ω (fun q : Plane => signedRadius r q.1) := by
    cases r
    · exact contDiff_fst.neg
    · exact contDiff_fst
  exact (h.prodMk (contDiff_const.mul (contDiff_snd.sub contDiff_const))).contMDiff

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {b : Bool} {cut : CutInputs D b}

/-- The real Fermi readout of a reference half-bank extends to a native
coordinate homeomorphism on the entire developed half-plane. -/
def fixedBankHomeomorph (P : CutPants cut) (i : Fin 3) : Plane ≃ₜ ℍ :=
  (bankAffine (cut.q i).val.2 (P.side₀ i) (cut.s i)).trans (chart (cut.A.axis (cut.q i).val.1))

theorem fixedBankHomeomorph_apply (P : CutPants cut) (i : Fin 3) (q : Plane) :
    fixedBankHomeomorph P i q = fixedBankPlane P i q := rfl

theorem fixedBankHomeomorph_analytic (P : CutPants cut) (i : Fin 3) :
    ContMDiff CP CH ω (fixedBankHomeomorph P i) := by
  let a := cut.A.axis (cut.q i).val.1
  exact ((isometry_analytic (nativeSL2 a.matrix)).comp (lift_analytic _)).comp
    (bankAffine_analytic (cut.q i).val.2 (P.side₀ i) (cut.s i))

theorem fixedBankHomeomorph_inv_analytic (P : CutPants cut) (i : Fin 3) :
    ContMDiff CH CP ω (fixedBankHomeomorph P i).symm := by
  let a := cut.A.axis (cut.q i).val.1
  exact (bankAffine_inv_analytic (cut.q i).val.2 (P.side₀ i) (cut.s i)).comp
    ((inverse_analytic _).comp (isometry_analytic (nativeSL2 a.matrix).symm))

private theorem ofComplex_real_differentiable (z : ℍ) :
    MDifferentiableAt CH CH UpperHalfPlane.ofComplex (z : ℂ) := by
  have hEq := UpperHalfPlane.eventuallyEq_coe_comp_ofComplex z.im_pos
  have hD : DifferentiableAt ℝ (((↑) : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) (z : ℂ) :=
    differentiableAt_id.congr_of_eventuallyEq hEq
  exact mdifferentiableAt_iff_target.mpr
    ⟨UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.isInducing.continuousAt_iff.mpr hD.continuousAt,
      hD.mdifferentiableAt⟩

set_option maxHeartbeats 4000000 in
/-- The actual twist lift has a real differential wherever its native Fermi
germ is supplied. The target deck correction does not affect this conclusion. -/
theorem twist_differentiable_of_bank_germ (P : CutPants cut) (p : Point) (i : Fin 3) (q : Plane)
    (T : ℍ ≃ₜ ℍ) (A B G : ℍ ≃ᵢ ℍ)
    (h : (fun v => G (T (A (fixedBankPlane P i v)))) =ᶠ[𝓝 q]
      fun v => B (fixedBankPlane P i (liftedShear (period K i) (9 / 16) (halfTwist p i) v))) :
    DifferentiableAt ℝ (upperExpression T) (A (fixedBankPlane P i q) : ℂ) := by
  let E := fixedBankHomeomorph P i
  let V := liftedShear (period K i) (9 / 16) (halfTwist p i)
  let e := E.trans A.toHomeomorph
  let f := G.symm ∘ B ∘ E ∘ V
  let z := e q
  have hf : MDifferentiableAt CP CH f q :=
    ((isometry_analytic G.symm).mdifferentiableAt (by simp)).comp q
      (((isometry_analytic B).mdifferentiableAt (by simp)).comp q
        (((fixedBankHomeomorph_analytic P i).mdifferentiableAt (by simp)).comp q
          (halfTwist_hasFDerivAt (period K i) p i q).differentiableAt.mdifferentiableAt))
  have hi : MDifferentiableAt CH CP e.symm z :=
    ((fixedBankHomeomorph_inv_analytic P i).mdifferentiableAt (by simp)).comp z
      ((isometry_analytic A.symm).mdifferentiableAt (by simp))
  have hz : e.symm z = q := e.symm_apply_apply q
  have hExpected : MDifferentiableAt CH CH (f ∘ e.symm) z := by
    have hAt : MDifferentiableAt CP CH f (e.symm z) := by rwa [hz]
    exact hAt.comp z hi
  have hLocal : (T : ℍ → ℍ) =ᶠ[𝓝 z] f ∘ e.symm := by
    rw [show z = e q from rfl, ← e.map_nhds_eq]
    change ∀ᶠ w in Filter.map e (𝓝 q), T w = f (e.symm w)
    rw [Filter.eventually_map]
    filter_upwards [h] with v hv
    change T (e v) = f (e.symm (e v))
    rw [e.symm_apply_apply]
    exact G.injective (by
      change G (T (A (fixedBankPlane P i v))) = G (G.symm (B (fixedBankPlane P i (V v))))
      rw [G.apply_symm_apply]
      exact hv)
  have hd := hExpected.congr_of_eventuallyEq hLocal
  have hCoe := (coe_analytic (T z)).mdifferentiableAt (by simp)
  have hOf : MDifferentiableAt CH CH UpperHalfPlane.ofComplex (z : ℂ) :=
    ofComplex_real_differentiable z
  have hLift : MDifferentiableAt CH CH (T : ℍ → ℍ) (UpperHalfPlane.ofComplex (z : ℂ)) := by
    rw [UpperHalfPlane.ofComplex_apply]
    exact hd
  have hComp := hLift.comp (z : ℂ) hOf
  have hCoe' : MDifferentiableAt CH CH ((↑) : ℍ → ℂ) (T (UpperHalfPlane.ofComplex (z : ℂ))) := by
    rw [UpperHalfPlane.ofComplex_apply]
    exact hCoe
  exact (hCoe'.comp (z : ℂ) hComp).differentiableAt

#print axioms twist_differentiable_of_bank_germ

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionTwistRegularity
