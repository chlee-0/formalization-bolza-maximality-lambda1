/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.MetricPants.SystolicCuffCylinder
import Bolza.ThinPartConjugatedGeometry
import Bolza.ThetaFamily.OrbitSurface.NativeTransport

/-! The area of the systolic cuff strip in its normalized coordinates
and after transfer to the original surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.PaperSkeleton.MetricPants.SystolicCuffVolume

open Set MeasureTheory Model ClosedGeodesics ClosedGeodesicsLoops
open Straightening.Simplicity Straightening.AxisTranslations
open FermiStrips (chart chart_add_int)
open ThinPartFermi ThinPartFermiQuotient ThinPartUniformizingAction
open ThinPartEmbeddedCollar ThinPartConjugatedAction ThinPartCollarVolume
open scoped UpperHalfPlane

variable {X : Surface} {g : X.group}

private theorem conjugate_period (A : AxisData X g) (n : ℤ) :
    letI : NeZero (translationLength X g) := ⟨A.positive.ne'⟩
    (nativeSL2 A.matrix)⁻¹ * ((g ^ n : X.group) : ℍ ≃ᵢ ℍ) * nativeSL2 A.matrix =
      shiftEquiv (translationLength X g) n := by
  letI : NeZero (translationLength X g) := ⟨A.positive.ne'⟩
  let ell := translationLength X g
  let E := nativeSL2 A.matrix
  apply IsometryEquiv.ext
  intro z
  obtain ⟨p, rfl⟩ := (homeomorph ell A.positive.ne').surjective z
  change E.symm (((g ^ n : X.group) : ℍ ≃ᵢ ℍ) (chart A p)) = _
  rw [← chart_add_int A p.1 p.2 n]
  change E.symm (E (lift ell (p.1, p.2 + (n : ℝ)))) =
    shift ell (n : ℝ) (lift ell p)
  rw [E.symm_apply_apply, lift_add]

/-- In the coordinate system of a cuff, its whole period group is contained
in the normalized surface group. -/
theorem period_le (A : AxisData X g) :
    letI : NeZero (translationLength X g) := ⟨A.positive.ne'⟩
    periodGroup (translationLength X g) ≤ conjugated X.group (nativeSL2 A.matrix) := by
  letI : NeZero (translationLength X g) := ⟨A.positive.ne'⟩
  intro m hm
  obtain ⟨n, rfl⟩ := (periodGroup_iff _ m).mp hm
  rw [← conjugate_period A n]
  exact conjugated_mem X.group (nativeSL2 A.matrix) _ (g ^ n : X.group).property

/-- The systolic width test gives the strip separation needed for native
collar area transport. -/
theorem separated (A : AxisData X g) {w : ℝ}
    (hWidth : 2 * w + translationLength X g / 2 < (systole X).toReal) :
    letI : NeZero (translationLength X g) := ⟨A.positive.ne'⟩
    Separated (translationLength X g) (conjugated X.group (nativeSL2 A.matrix)) w := by
  letI : NeZero (translationLength X g) := ⟨A.positive.ne'⟩
  let ell := translationLength X g
  let E := nativeSL2 A.matrix
  intro m hm hn
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ hy
  obtain ⟨p, rfl⟩ := (homeomorph ell A.positive.ne').surjective x
  obtain ⟨q, hq⟩ := (homeomorph ell A.positive.ne').surjective (m (lift ell p))
  change lift ell q = m (lift ell p) at hq
  have hpStrip : -w < radius (lift ell p) ∧ radius (lift ell p) < w := hx
  have hqStrip : -w < radius (lift ell q) ∧ radius (lift ell q) < w := hq.symm ▸ hy
  rw [radius_lift] at hpStrip hqStrip
  obtain ⟨k, hk⟩ := element_lift X.group E ⟨m, hm⟩
  have he : (k : ℍ ≃ᵢ ℍ) (chart A p) = chart A q := by
    change (k : ℍ ≃ᵢ ℍ) (E (lift ell p)) = E (lift ell q)
    rw [hq]
    exact (hk (lift ell p)).symm
  have hproj := (projection_eq_iff_deck X _ _).mpr ⟨k, he⟩
  obtain ⟨n, hn'⟩ := (SystolicCuffCylinder.projection_eq_iff A hWidth
    (u := p) (v := q) (abs_lt.mpr hpStrip).le (abs_lt.mpr hqStrip).le).mp hproj
  have hk' : k = g ^ n := by
    apply deck_eval_injective X (chart A p)
    change (k : ℍ ≃ᵢ ℍ) (chart A p) = ((g ^ n : X.group) : ℍ ≃ᵢ ℍ) (chart A p)
    calc
      _ = chart A q := he
      _ = chart A (p.1, p.2 + (n : ℝ)) := congrArg (chart A) hn'.symm
      _ = _ := chart_add_int A p.1 p.2 n
  apply hn
  refine (periodGroup_iff _ m).mpr ⟨n, ?_⟩
  apply IsometryEquiv.ext
  intro z
  apply E.injective
  have hz : E (m z) = (k : ℍ ≃ᵢ ℍ) (E z) := hk z
  rw [hz, hk', ← conjugate_period A n]
  change (↑(g ^ n : X.group) : ℍ ≃ᵢ ℍ) (E z) =
    E (E.symm ((↑(g ^ n : X.group) : ℍ ≃ᵢ ℍ) (E z)))
  exact (E.apply_symm_apply _).symm

/-- The actual open cuff collar preserves hyperbolic area at the
systolic width. The target is the native volume of the original surface. -/
theorem native_measurePreserving (A : AxisData X g) {w : ℝ}
    (hWidth : 2 * w + translationLength X g / 2 < (systole X).toReal) :
    let ell := translationLength X g
    letI : NeZero ell := ⟨A.positive.ne'⟩
    let E := nativeSL2 A.matrix
    let Δ := conjugated X.group E
    let F := X.quotient ∘ quotientHomeomorph X.group E ∘ ambientMap ell Δ (period_le A)
    MeasurePreserving F
      ((ThinPartFermiMetricVolume.metricVolume ell).restrict (strip ell w))
      ((Model.volume X).restrict (F '' strip ell w)) := by
  let ell := translationLength X g
  letI : NeZero ell := ⟨A.positive.ne'⟩
  let E := nativeSL2 A.matrix
  let Δ := conjugated X.group E
  let map := ambientMap ell Δ (period_le A)
  let h := ThinPartConjugatedAction.localDisjoint X.group E X.disjoint
  have ha := ThinPartIsometryAnalytic.groups_analytic X.group
  have hm := collar_measurePreserving ell Δ A.positive h
    (ThinPartConjugatedGeometry.analyticAction X.group A.matrix ha)
    (period_le A) w (separated A hWidth)
  have hImage : range (collarMap ell Δ (period_le A) w) = map '' strip ell w := by
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p.val, p.property, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp⟩, rfl⟩
  rw [hImage] at hm
  let e := (quotientHomeomorph X.group E).trans X.quotient
  have he : MeasurePreserving e (ThinPartAmbientVolume.metricVolume Δ h) (Model.volume X) :=
    (ThetaFamily.OrbitSurface.NativeTransport.quotient_volume X).comp
      (ThinPartConjugatedGeometry.forward_measurePreserving X.group A.matrix X.disjoint ha)
  change MeasurePreserving (e ∘ map)
    ((ThinPartFermiMetricVolume.metricVolume ell).restrict (strip ell w))
    ((Model.volume X).restrict ((e ∘ map) '' strip ell w))
  rw [image_comp]
  exact (he.restrict_image_emb e.toMeasurableEquiv.measurableEmbedding _).comp hm

end Bolza.PaperSkeleton.MetricPants.SystolicCuffVolume

#print axioms Bolza.PaperSkeleton.MetricPants.SystolicCuffVolume.period_le
#print axioms Bolza.PaperSkeleton.MetricPants.SystolicCuffVolume.separated
#print axioms Bolza.PaperSkeleton.MetricPants.SystolicCuffVolume.native_measurePreserving
