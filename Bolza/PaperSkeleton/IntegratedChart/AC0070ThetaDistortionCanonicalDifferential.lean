/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCanonicalFrame

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCanonicalDifferential

open Filter Model Theta
open MetricPants.ActualCutInputs (CutInputs)
open ThetaFamily.CuffCircle (period)
open ThetaFamily.Dumbbell.RealizeCutPants (CutPants)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open ThinPartFermi (Plane)
open ThinPartUniformizingAction (nativeSL2)
open WPNativeQuadraticPullback (upperExpression)
open AC0070ThetaDistortionBankFrame (frameOrientation)
open AC0070ThetaDistortionBankPlane (fixedBankPlane)
open AC0070ThetaDistortionCanonicalBank (bankMotion)
open AC0070ThetaDistortionCanonicalFrame (canonical_bank_frame)
open AC0070ThetaDistortionFermiFrame (planeFrame liftedShear)
open AC0070ThetaDistortionFrames (shearMap)
open AC0070ThetaDistortionSewing (halfTwist)
open AC0070ThetaDistortionShear (shearCoefficient)
open AC0070ThetaDistortionTwistDifferential
open scoped UpperHalfPlane MatrixGroups Topology

local notation "K" => thetaHexagon BolzaFN.lengths
local notation "w" => (9 / 16 : ℝ)

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {b : Bool} {cut : CutInputs D b}

/-- The canonical bank germ gives the actual twist differential in the
native chart, with one orientation bit for the entire paired bank. -/
theorem canonical_twist_differential (P : CutPants cut)
    (hL : ∀ j, l.val j = WPLeaf.bolzaLength) (m : ℍ ≃ᵢ ℍ) (i : Fin 3) :
    ∃ flip : Bool, ∀ (p : Point) (j : Bool) (a c : Bool × Bool → SL(2, ℝ))
      (q : Plane) (T : ℍ ≃ₜ ℍ) (G : SL(2, ℝ)),
      let A := bankMotion P m i j a
      let B := bankMotion P m i j c
      let f := fixedBankPlane P i
      let V := liftedShear (period K i) w (halfTwist p i)
      (fun v => nativeSL2 G (T (A (f v)))) =ᶠ[𝓝 q] (fun v => B (f (V v))) →
      ∃ α β : ℂ, α ≠ 0 ∧ β ≠ 0 ∧
        (∀ v, fderiv ℝ (bankExpression P i A) q (planeFrame (period K i) q.1 v) =
          α * frameOrientation flip v) ∧
        (∀ v, fderiv ℝ (bankExpression P i (B.trans (nativeSL2 G).symm))
          (V q) (planeFrame (period K i) q.1 v) = β * frameOrientation flip v) ∧
        ∀ v, fderiv ℝ (upperExpression T) (A (f q) : ℂ) v =
          β * shearMap (if flip then -shearCoefficient p i else shearCoefficient p i) (α⁻¹ * v) := by
  obtain ⟨flip, hFrame⟩ := canonical_bank_frame P hL m i
  refine ⟨flip, ?_⟩
  intro p j a c q T G
  dsimp only
  intro hg
  let A := bankMotion P m i j a
  let B := bankMotion P m i j c
  let f := fixedBankPlane P i
  let V := liftedShear (period K i) w (halfTwist p i)
  obtain ⟨α, hα, hA⟩ := hFrame j a 1 q
  obtain ⟨β, hβ, hB⟩ := hFrame j c G⁻¹ (V q)
  have hSource : ∀ v, fderiv ℝ (bankExpression P i A) q (planeFrame (period K i) q.1 v) =
      α * frameOrientation flip v := by
    change ∀ v, fderiv ℝ (fun z => (A (f z) : ℂ)) q (planeFrame (period K i) q.1 v) =
      α * frameOrientation flip v
    simpa only [nativeSL2.map_one, IsometryEquiv.coe_one, id_eq] using hA
  have hTarget : ∀ v, fderiv ℝ (bankExpression P i (B.trans (nativeSL2 G).symm))
      (V q) (planeFrame (period K i) q.1 v) = β * frameOrientation flip v := by
    have he : (fun v => (nativeSL2 G⁻¹ (B (f v)) : ℂ)) =
        bankExpression P i (B.trans (nativeSL2 G).symm) := by
      funext v
      rw [nativeSL2.map_inv]
      rfl
    change ∀ v, fderiv ℝ (fun v => (nativeSL2 G⁻¹ (B (f v)) : ℂ))
      (V q) (planeFrame (period K i) q.1 v) = β * frameOrientation flip v at hB
    rwa [he] at hB
  refine ⟨α, β, hα, hβ, hSource, hTarget, ?_⟩
  cases flip
  · exact twist_in_positive_frames P p i q T A B (nativeSL2 G) hg hα hSource hTarget
  · exact twist_in_reversing_frames P p i q T A B (nativeSL2 G) hg hα hSource hTarget

#print axioms canonical_twist_differential

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCanonicalDifferential
