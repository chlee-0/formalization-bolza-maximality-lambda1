/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.MetricPants.ActualCollars
import Bolza.PaperSkeleton.MetricPants.BolzaCollarArea

/-! Identify the measure-preserving strip image with the cuff tube used
by the native pants decomposition. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.BolzaTubeArea

open Set Model Theta ClosedGeodesics
open ActualCollars (Collars tubeImage)
open ThinPartFermi (lift homeomorph radius_lift)
open ThinPartFermiQuotient (Space quotientMap quotientMap_surjective)
open ThinPartEmbeddedCollar (ambientProjection ambientMap ambientMap_mk strip radius_mk)
open ThinPartUniformizingAction (nativeSL2)
open ThinPartConjugatedAction (conjugated quotientHomeomorph quotientForward quotientForward_mk)
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}

/-- The native area transport uses the same strip image as `tubeImage`. -/
theorem strip_image (A : Collars D) (i : Fin 3) (w : ℝ) :
    let a := A.axis i
    let ell := translationLength X.val (A.deck.element i)
    letI : NeZero ell := ⟨a.positive.ne'⟩
    let E := nativeSL2 a.matrix
    let Δ := conjugated X.val.group E
    let F := X.val.quotient ∘ quotientHomeomorph X.val.group E ∘
      ambientMap ell Δ (SystolicCuffVolume.period_le a)
    F '' strip ell w = tubeImage A w i := by
  let a := A.axis i
  let ell := translationLength X.val (A.deck.element i)
  letI : NeZero ell := ⟨a.positive.ne'⟩
  let E := nativeSL2 a.matrix
  let Δ := conjugated X.val.group E
  let F := X.val.quotient ∘ quotientHomeomorph X.val.group E ∘
    ambientMap ell Δ (SystolicCuffVolume.period_le a)
  have hEval (p : ℝ × ℝ) :
      F (quotientMap ell (lift ell p)) = X.val.projection (FermiStrips.chart a p) := by
    change X.val.quotient (quotientHomeomorph X.val.group E
      (ambientMap ell Δ (SystolicCuffVolume.period_le a) (quotientMap ell (lift ell p)))) = _
    rw [ambientMap_mk]
    change X.val.quotient (quotientForward X.val.group E (ambientProjection Δ (lift ell p))) = _
    rw [quotientForward_mk, X.val.projection_eq]
    rfl
  have hStrip (p : ℝ × ℝ) :
      quotientMap ell (lift ell p) ∈ strip ell w ↔ p ∈ Ioo (-w) w ×ˢ (univ : Set ℝ) := by
    change (-w < ThinPartFermiRiemannian.radius ell (quotientMap ell (lift ell p)) ∧
      ThinPartFermiRiemannian.radius ell (quotientMap ell (lift ell p)) < w) ↔ _
    rw [radius_mk, radius_lift]
    simp only [mem_prod, mem_Ioo, mem_univ, and_true]
  change F '' strip ell w = tubeImage A w i
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨z, rfl⟩ := quotientMap_surjective ell q
    obtain ⟨p, rfl⟩ := (homeomorph ell a.positive.ne').surjective z
    change quotientMap ell (lift ell p) ∈ strip ell w at hq
    exact ⟨FermiStrips.chart a p, ⟨p, (hStrip p).mp hq, rfl⟩, (hEval p).symm⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨quotientMap ell (lift ell p), (hStrip p).mpr hp, hEval p⟩

/-- The native tube of a reference-length cuff has area below 3.64
whenever the width criterion holds on the supplied surface. -/
theorem native_area_lt (A : Collars D) (i : Fin 3)
    (hWidth : 2 * (9 / 16 : ℝ) + translationLength X.val (A.deck.element i) / 2 <
      (systole X.val).toReal)
    (hLength : l.val i ≤ WPLeaf.bolzaLength) :
    (Model.volume X.val).real (tubeImage A (9 / 16) i) < (3.64 : ℝ) := by
  have h := BolzaCollarArea.native_area_lt (A.axis i) hWidth ((A.deck.length i).trans_le hLength)
  dsimp only at h
  rw [strip_image A i (9 / 16)] at h
  exact h

end Bolza.PaperSkeleton.MetricPants.BolzaTubeArea

#print axioms Bolza.PaperSkeleton.MetricPants.BolzaTubeArea.strip_image
#print axioms Bolza.PaperSkeleton.MetricPants.BolzaTubeArea.native_area_lt
