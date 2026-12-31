/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.MetricPants.BolzaTubeArea

/-! The normalized open and closed cylinders on the native systolic tube. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.PaperSkeleton.MetricPants.SystolicTubeChart

open Set Topology Model Theta ClosedGeodesics
open Straightening.Simplicity
open FermiStrips (chart)
open ThinPartFermiQuotient (Cylinder cylinderHomeomorph cylinderHomeomorph_mk project_lift
  quotientMap circle_eq_iff)
open ThinPartEmbeddedCollar (ambientMap ambientMap_continuous ambientMap_open ambientMap_mk)
open ThinPartUniformizingAction (nativeSL2)
open ThinPartConjugatedAction (conjugated quotientHomeomorph quotientForward quotientForward_mk)
open ActualCollars (Collars tubeImage)

variable {X : Surface} {g : X.group}

private def periodMap (A : AxisData X g) :
    ThinPartFermiQuotient.Space (translationLength X g) →
      ThinPartEmbeddedCollar.Ambient (conjugated X.group (nativeSL2 A.matrix)) := by
  letI : NeZero (translationLength X g) := ⟨A.positive.ne'⟩
  exact ambientMap _ _ (SystolicCuffVolume.period_le A)

private def toSurface (A : AxisData X g) :
    ThinPartEmbeddedCollar.Ambient (conjugated X.group (nativeSL2 A.matrix)) ≃ₜ X.carrier :=
  (quotientHomeomorph X.group (nativeSL2 A.matrix)).trans X.quotient

/-- The native tube map uses the period-one angular coordinate of the
Fermi strip. -/
def nativeMap (A : AxisData X g) : Cylinder → X.carrier :=
  toSurface A ∘ periodMap A ∘ (cylinderHomeomorph _ A.positive.ne').symm

theorem nativeMap_apply (A : AxisData X g) (r t : ℝ) :
    nativeMap A (r, (t : UnitAddCircle)) = X.projection (chart A (r, t)) := by
  let ell := translationLength X g
  letI : NeZero ell := ⟨A.positive.ne'⟩
  let E := nativeSL2 A.matrix
  let e := cylinderHomeomorph ell A.positive.ne'
  have h : e (quotientMap ell (ThinPartFermi.lift ell (r, t))) = (r, (t : UnitAddCircle)) := by
    dsimp only [e]
    rw [cylinderHomeomorph_mk, project_lift ell A.positive.ne']
    rfl
  change toSurface A (periodMap A (e.symm (r, (t : UnitAddCircle)))) = _
  rw [← h, e.symm_apply_apply]
  change X.quotient (quotientHomeomorph X.group E
    (ambientMap ell _ (SystolicCuffVolume.period_le A)
      (quotientMap ell (ThinPartFermi.lift ell (r, t))))) = _
  rw [ambientMap_mk]
  change X.quotient (quotientForward X.group E
    (ThinPartEmbeddedCollar.ambientProjection _ (ThinPartFermi.lift ell (r, t)))) = _
  rw [quotientForward_mk, X.projection_eq]
  rfl

theorem nativeMap_continuous (A : AxisData X g) : Continuous (nativeMap A) := by
  letI : NeZero (translationLength X g) := ⟨A.positive.ne'⟩
  have h : Continuous (periodMap A) := ambientMap_continuous _ _ _
  exact (toSurface A).continuous.comp (h.comp (cylinderHomeomorph _ A.positive.ne').symm.continuous)

theorem nativeMap_open (A : AxisData X g) : IsOpenMap (nativeMap A) := by
  letI : NeZero (translationLength X g) := ⟨A.positive.ne'⟩
  have h : IsOpenMap (periodMap A) := ambientMap_open _ _ _
  exact (toSurface A).isOpenMap.comp (h.comp (cylinderHomeomorph _ A.positive.ne').symm.isOpenMap)

theorem nativeMap_injOn (A : AxisData X g) {R : ℝ}
    (hWidth : 2 * R + translationLength X g / 2 < (systole X).toReal) :
    InjOn (nativeMap A) (Icc (-R) R ×ˢ (univ : Set UnitAddCircle)) := by
  intro p hp q hq he
  obtain ⟨r, s⟩ := p
  obtain ⟨v, t⟩ := q
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective s
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [nativeMap_apply, nativeMap_apply] at he
  obtain ⟨n, hn⟩ := (SystolicCuffCylinder.projection_eq_iff A hWidth
    (u := (r, s)) (v := (v, t)) (abs_le.mpr hp.1) (abs_le.mpr hq.1)).mp he
  have hr : r = v := congrArg (fun p : ℝ × ℝ => p.1) hn
  have ht : s + (n : ℝ) = t := congrArg (fun p : ℝ × ℝ => p.2) hn
  exact Prod.ext hr ((circle_eq_iff s t).mpr ⟨n, ht.symm⟩)

theorem nativeMap_image (A : AxisData X g) (J : Set ℝ) :
    nativeMap A '' (J ×ˢ (univ : Set UnitAddCircle)) =
      X.projection '' (chart A '' (J ×ˢ (univ : Set ℝ))) := by
  ext x
  constructor
  · rintro ⟨⟨r, s⟩, hp, rfl⟩
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective s
    exact ⟨chart A (r, t), ⟨(r, t), ⟨hp.1, mem_univ _⟩, rfl⟩, (nativeMap_apply A r t).symm⟩
  · rintro ⟨_, ⟨⟨r, t⟩, hp, rfl⟩, rfl⟩
    exact ⟨(r, (t : UnitAddCircle)), ⟨hp.1, mem_univ _⟩, nativeMap_apply A r t⟩

/-- The open chart has the same image used in the native area bound. -/
theorem openTube_image {Y : GenusTwo} {l : Lengths}
    {D : PantsDecomposition Y l} (A : Collars D) (i : Fin 3) (R : ℝ) :
    nativeMap (A.axis i) '' (Ioo (-R) R ×ˢ (univ : Set UnitAddCircle)) =
      tubeImage A R i :=
  nativeMap_image (A.axis i) _

theorem openTube_embedding (A : AxisData X g) {R : ℝ}
    (hWidth : 2 * R + translationLength X g / 2 < (systole X).toReal) :
    IsOpenEmbedding (fun p : ↥(Ioo (-R) R ×ˢ (univ : Set UnitAddCircle)) => nativeMap A p.val) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact (nativeMap_continuous A).comp continuous_subtypeVal
  · intro p q hpq
    exact Subtype.ext (nativeMap_injOn A hWidth
      ⟨⟨p.property.1.1.le, p.property.1.2.le⟩, p.property.2⟩
      ⟨⟨q.property.1.1.le, q.property.1.2.le⟩, q.property.2⟩ hpq)
  · exact (nativeMap_open A).comp (isOpen_Ioo.prod isOpen_univ).isOpenMap_subtypeVal

/-- The closed cylinder maps homeomorphically to the image of the
closed Fermi tube in the actual surface. -/
def closedTubeChart (A : AxisData X g) {R : ℝ}
    (hWidth : 2 * R + translationLength X g / 2 < (systole X).toReal) :
    ↥(Icc (-R) R ×ˢ (univ : Set UnitAddCircle)) ≃ₜ
      ↥(X.projection '' (chart A '' (Icc (-R) R ×ˢ (univ : Set ℝ)))) := by
  let J := Icc (-R) R ×ˢ (univ : Set UnitAddCircle)
  let F (p : J) := nativeMap A p.val
  letI : CompactSpace J := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_univ)
  have hF : Continuous F := (nativeMap_continuous A).comp continuous_subtypeVal
  have hInj : Function.Injective F := fun p q h => Subtype.ext
    (nativeMap_injOn A hWidth p.property q.property h)
  have hRange : range F = nativeMap A '' J := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p.val, p.property, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp⟩, rfl⟩
  exact (hF.isClosedEmbedding hInj).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (hRange.trans (nativeMap_image A _)))

theorem closedTubeChart_apply (A : AxisData X g) {R : ℝ}
    (hWidth : 2 * R + translationLength X g / 2 < (systole X).toReal)
    (p : ↥(Icc (-R) R ×ˢ (univ : Set UnitAddCircle))) :
    (closedTubeChart A hWidth p).val = nativeMap A p.val := rfl

/-- Only the two end circles can lie on the frontier of the closed
tube. An interior-radius point is in the image of an open strip. -/
theorem closedTube_frontier_radius (A : AxisData X g) {R : ℝ} {p : Cylinder}
    (hp : p ∈ Icc (-R) R ×ˢ (univ : Set UnitAddCircle))
    (hf : nativeMap A p ∈ frontier (nativeMap A '' (Icc (-R) R ×ˢ (univ : Set UnitAddCircle)))) :
    p.1 = -R ∨ p.1 = R := by
  by_contra! hn
  have hi : p ∈ Ioo (-R) R ×ˢ (univ : Set UnitAddCircle) :=
    ⟨⟨lt_of_le_of_ne hp.1.1 (Ne.symm hn.1), lt_of_le_of_ne hp.1.2 hn.2⟩, hp.2⟩
  have hOpen : IsOpen (nativeMap A '' (Ioo (-R) R ×ˢ (univ : Set UnitAddCircle))) :=
    nativeMap_open A _ (isOpen_Ioo.prod isOpen_univ)
  have hSubset : nativeMap A '' (Ioo (-R) R ×ˢ (univ : Set UnitAddCircle)) ⊆
      nativeMap A '' (Icc (-R) R ×ˢ (univ : Set UnitAddCircle)) :=
    image_mono (fun _ hx => ⟨Ioo_subset_Icc_self hx.1, hx.2⟩)
  exact hf.2 (hOpen.subset_interior_iff.mpr hSubset ⟨p, hi, rfl⟩)

end Bolza.PaperSkeleton.MetricPants.SystolicTubeChart

#print axioms Bolza.PaperSkeleton.MetricPants.SystolicTubeChart.nativeMap_apply
#print axioms Bolza.PaperSkeleton.MetricPants.SystolicTubeChart.nativeMap_injOn
#print axioms Bolza.PaperSkeleton.MetricPants.SystolicTubeChart.openTube_image
#print axioms Bolza.PaperSkeleton.MetricPants.SystolicTubeChart.openTube_embedding
#print axioms Bolza.PaperSkeleton.MetricPants.SystolicTubeChart.closedTubeChart_apply
#print axioms Bolza.PaperSkeleton.MetricPants.SystolicTubeChart.closedTube_frontier_radius
