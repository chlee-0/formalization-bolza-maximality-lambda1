/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeMarkedClosedChamber
import Bolza.KYBall.OctagonMarkedOblique
import Bolza.Gendulphe.TorusModel.Midpoint
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo

/-!
Rigidity of the marked mirror transitions. The KY trial uses
the ordered chamber and its three literal walls.
-/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.NativeMarkedTrialSideRigidity

open Set
open scoped UpperHalfPlane MatrixGroups
open TauCeti.UpperHalfPlane
open R2AOctagonGenerators.MatrixBase (R a u)
open R2AOctagonGenerators.MatrixRelations (project)
open R2EOctagonBelyiSide.SectorReflection (mirror mirror_mirror)
open SpectralTrace.BolzaTriangleGeometry (nativeProjective nativeProjective_apply
  nativeProjective_project)
open SpectralTrace.BolzaTriangleGeometryBase (edgeHalfTurn edgeHeight edgeHeight_sq edgeMotion)
open SpectralTrace.BolzaTriangleGeometryMirrors (polygon)
open OctagonTriangleInteriors (reflectedRegion)
open Gendulphe.TorusModel.Midpoint (midpoint)
open ThinPartFermi (Plane)

inductive Face
  | axis
  | circular
  | oblique

/-- Affine inequalities in (Re z, |z|²), positive on the open triangle. -/
private def slack : Face → Plane → ℝ
  | .axis, p => -p.1
  | .circular, p => u - p.2
  | .oblique, p => 2 * p.1 + (Real.sqrt 2 - 1) * (p.2 - 1)

def referenceFace (i : Face) : Set ℍ :=
  closure reflectedRegion ∩
    {z | match i with
      | .axis => z.re = 0
      | .circular => Complex.normSq (z : ℂ) = u
      | .oblique => 2 * z.re = -(Real.sqrt 2 - 1) * (Complex.normSq (z : ℂ) - 1)}

private theorem mem_referenceFace_iff {i : Face} {z : ℍ} :
    z ∈ referenceFace i ↔ z ∈ closure reflectedRegion ∧
      slack i (ThinPartNativeHalfspaces.coordinates z) = 0 := by
  have hn : Complex.normSq (z : ℂ) = z.re ^ 2 + z.im ^ 2 :=
    R2EOctagonBelyiSide.CompactBisectors.modulusSq_eq z
  cases i with
  | axis => exact and_congr_right fun _ => neg_eq_zero.symm
  | circular =>
      change (_ ∧ Complex.normSq (z : ℂ) = u) ↔ (_ ∧ u - (z.re ^ 2 + z.im ^ 2) = 0)
      rw [← hn, sub_eq_zero, eq_comm (a := u)]
  | oblique =>
      change (_ ∧ 2 * z.re = -(Real.sqrt 2 - 1) * (Complex.normSq (z : ℂ) - 1)) ↔
        (_ ∧ 2 * z.re + (Real.sqrt 2 - 1) * (z.re ^ 2 + z.im ^ 2 - 1) = 0)
      rw [← hn]
      refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩ <;> linarith only [h]

/-- The positive factor of each literal reflection, with the axis on the right. -/
def faceProjective : Face → PSL(2, ℝ)
  | .axis => 1
  | .circular => project edgeHalfTurn
  | .oblique => project R

/-- A tile moving the reflected chamber by a projectivity, optionally after
reflection in the imaginary axis. -/
def tileMap (reversing : Bool) (g : PSL(2, ℝ)) : ℍ ≃ᵢ ℍ :=
  if reversing then nativeProjective g * imaginaryAxisReflection else nativeProjective g

def faceReflection (i : Face) : ℍ ≃ᵢ ℍ := tileMap true (faceProjective i)

private theorem mirror_eq_axis (z : ℍ) : mirror z = imaginaryAxisReflection z := by
  apply UpperHalfPlane.ext_re_im
  · exact (imaginaryAxisReflection_re z).symm
  · exact (imaginaryAxisReflection_im z).symm

theorem faceReflection_axis : faceReflection .axis = imaginaryAxisReflection := by
  simp only [faceReflection, tileMap, if_true, faceProjective, map_one, one_mul]

theorem faceReflection_circular :
    (faceReflection .circular : ℍ → ℍ) = KleinCircularMirror.mirror := by
  funext z
  rw [show faceReflection .circular z = edgeMotion (imaginaryAxisReflection z) by
    simp only [faceReflection, tileMap, if_true, faceProjective, IsometryEquiv.mul_apply,
      nativeProjective_project] <;> rfl,
    ← mirror_eq_axis, ← OctagonMarkedMirrorFaces.circle_mirror_eq_edge_axis]

theorem faceReflection_oblique :
    (faceReflection .oblique : ℍ → ℍ) = OctagonMarkedOblique.reflectedOblique := by
  funext z
  simp only [faceReflection, tileMap, if_true, faceProjective, IsometryEquiv.mul_apply,
    nativeProjective_project, OctagonMarkedOblique.reflectedOblique, ← mirror_eq_axis] <;> rfl

theorem faceReflection_fixes {i : Face} {z : ℍ} (hz : z ∈ referenceFace i) :
    faceReflection i z = z := by
  cases i with
  | axis =>
      rw [faceReflection_axis, imaginaryAxisReflection_apply_eq_self_iff]
      exact hz.2
  | circular =>
      change (faceReflection .circular : ℍ → ℍ) z = z
      rw [faceReflection_circular, OctagonMarkedMirrorFaces.circle_mirror_eq_edge_axis]
      exact OctagonMarkedHalfTurn.circular_mirror_fixes hz.2
  | oblique =>
      have hw : 2 * z.re = -(Real.sqrt 2 - 1) * (Complex.normSq (z : ℂ) - 1) := hz.2
      rw [neg_mul] at hw
      have h := R2EOctagonBelyiSide.SectorReflection.negativeRay_eq_mirror (z := z) hw
      change (faceReflection .oblique : ℍ → ℍ) z = z
      rw [faceReflection_oblique, OctagonMarkedOblique.reflectedOblique, ← h]
      exact smul_inv_smul R2EOctagonBelyiSide.Action.r z

open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity (d lift project_d_pos lift_project)

private theorem klein_injective : Function.Injective KleinOctagonMirrors.coordinates := by
  intro z w h
  let K := PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity.project
  have he : K z = K w :=
    Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  let inv : {p : Plane // 0 < d p} → ℍ := fun p => lift p.val p.property
  have hsub : (⟨K z, project_d_pos z⟩ : {p : Plane // 0 < d p}) =
      ⟨K w, project_d_pos w⟩ := Subtype.ext he
  have hinv := congrArg inv hsub
  change lift (K z) (project_d_pos z) = lift (K w) (project_d_pos w) at hinv
  simpa only [K, lift_project] using hinv

private theorem faceReflection_involutive (i : Face) : Function.Involutive (faceReflection i) := by
  intro z
  cases i with
  | axis =>
      rw [faceReflection_axis, imaginaryAxisReflection_imaginaryAxisReflection]
  | circular =>
      change (faceReflection .circular : ℍ → ℍ) ((faceReflection .circular : ℍ → ℍ) z) = z
      rw [faceReflection_circular]
      exact geodesicReflection_geodesicReflection (polygon.sideGeodesic 1) z
  | oblique =>
      change (faceReflection .oblique : ℍ → ℍ) ((faceReflection .oblique : ℍ → ℍ) z) = z
      rw [faceReflection_oblique]
      apply (klein_injective.comp (show Function.Involutive mirror from mirror_mirror).injective)
      change KleinOctagonMirrors.coordinates (mirror (OctagonMarkedOblique.reflectedOblique
        (OctagonMarkedOblique.reflectedOblique z))) = KleinOctagonMirrors.coordinates (mirror z)
      rw [OctagonMarkedOblique.klein_reflectedOblique,
        OctagonMarkedOblique.klein_reflectedOblique, OctagonTrialColumns.swapXY_involutive]

private theorem faceReflection_inv (i : Face) : (faceReflection i)⁻¹ = faceReflection i := by
  apply inv_eq_of_mul_eq_one_right
  apply IsometryEquiv.ext
  intro z
  change faceReflection i (faceReflection i z) = z
  exact faceReflection_involutive i z

private theorem projective_eq_of_agree {g k : PSL(2, ℝ)} {z w : ℍ}
    (hne : z ≠ w) (hz : g • z = k • z) (hw : g • w = k • w) : g = k := by
  symm
  apply eq_of_inv_mul_eq_one
  have hzFix : (k⁻¹ * g) • z = z := by rw [mul_smul, hz, inv_smul_smul]
  have hwFix : (k⁻¹ * g) • w = w := by rw [mul_smul, hw, inv_smul_smul]
  exact Matrix.ProjectiveSpecialLinearGroup.eq_one_of_smul_eq_self_of_smul_eq_self
    (z := z) (w := w) hzFix hwFix hne.symm

/-- Equal orientation and agreement at two distinct points determine the PSL factor. -/
theorem same_orientation_projective_eq (b : Bool) {g k : PSL(2, ℝ)} {z w : ℍ}
    (hne : z ≠ w) (hz : tileMap b g z = tileMap b k z)
    (hw : tileMap b g w = tileMap b k w) : g = k := by
  cases b
  · apply projective_eq_of_agree hne
    · simpa only [tileMap, Bool.false_eq_true, if_false, nativeProjective_apply] using hz
    · simpa only [tileMap, Bool.false_eq_true, if_false, nativeProjective_apply] using hw
  · apply projective_eq_of_agree (imaginaryAxisReflection.injective.ne hne)
    · simpa only [tileMap, if_true, IsometryEquiv.mul_apply, nativeProjective_apply] using hz
    · simpa only [tileMap, if_true, IsometryEquiv.mul_apply, nativeProjective_apply] using hw

theorem same_orientation_relative_eq_one (b : Bool) {g k : PSL(2, ℝ)} {z w : ℍ}
    (hne : z ≠ w) (hz : tileMap b g z = tileMap b k z)
    (hw : tileMap b g w = tileMap b k w) : (tileMap b g)⁻¹ * tileMap b k = 1 := by
  rw [same_orientation_projective_eq b hne hz hw, inv_mul_cancel]

/-- With the positive tile first, the mixed PSL product is the positive
factor of the literal wall reflection. -/
theorem mixed_orientation_projective_eq {g k : PSL(2, ℝ)} {i : Face} {z w : ℍ}
    (hne : z ≠ w) (hz : z ∈ referenceFace i) (hw : w ∈ referenceFace i)
    (hz' : tileMap false g z = tileMap true k z)
    (hw' : tileMap false g w = tileMap true k w) : g⁻¹ * k = faceProjective i := by
  have h_agree (v : ℍ) (hv : v ∈ referenceFace i)
      (he : tileMap false g v = tileMap true k v) :
      (g⁻¹ * k) • imaginaryAxisReflection v = faceProjective i • imaginaryAxisReflection v := by
    have hfix := faceReflection_fixes hv
    simp only [faceReflection, tileMap, if_true, IsometryEquiv.mul_apply, nativeProjective_apply]
      at hfix
    simp only [tileMap, Bool.false_eq_true, if_false, if_true, IsometryEquiv.mul_apply,
      nativeProjective_apply] at he
    rw [mul_smul, ← he, inv_smul_smul, hfix]
  exact projective_eq_of_agree (imaginaryAxisReflection.injective.ne hne)
    (h_agree z hz hz') (h_agree w hw hw')

private theorem relative_positive_negative {g k : PSL(2, ℝ)} {i : Face} {z w : ℍ}
    (hne : z ≠ w) (hz : z ∈ referenceFace i) (hw : w ∈ referenceFace i)
    (hz' : tileMap false g z = tileMap true k z)
    (hw' : tileMap false g w = tileMap true k w) :
    (tileMap false g)⁻¹ * tileMap true k = faceReflection i := by
  change (nativeProjective g)⁻¹ * (nativeProjective k * imaginaryAxisReflection) =
    nativeProjective (faceProjective i) * imaginaryAxisReflection
  rw [← mul_assoc, ← map_inv, ← map_mul, mixed_orientation_projective_eq hne hz hw hz' hw']

/-- Both orders of the mixed transition give the same literal involution. -/
theorem opposite_orientation_relative_eq_reflection {b c : Bool} (hbc : b ≠ c)
    {g k : PSL(2, ℝ)} {i : Face} {z w : ℍ}
    (hne : z ≠ w) (hz : z ∈ referenceFace i) (hw : w ∈ referenceFace i)
    (hz' : tileMap b g z = tileMap c k z) (hw' : tileMap b g w = tileMap c k w) :
    (tileMap b g)⁻¹ * tileMap c k = faceReflection i := by
  cases b <;> cases c
  · exact (hbc rfl).elim
  · exact relative_positive_negative hne hz hw hz' hw'
  · calc
      _ = ((tileMap false k)⁻¹ * tileMap true g)⁻¹ := by rw [mul_inv_rev, inv_inv]
      _ = _ := by rw [relative_positive_negative hne hz hw hz'.symm hw'.symm, faceReflection_inv]
  · exact (hbc rfl).elim

open HyperbolicPolygons.Coordinates (coord) in
private theorem map_midpoint (f : ℍ ≃ᵢ ℍ) (z w : ℍ) :
    f (midpoint z w) = midpoint (f z) (f w) := by
  apply dist_eq_zero.mp
  apply Real.cosh_strictMonoOn.injOn dist_nonneg (le_refl (0 : ℝ))
  have h := Gendulphe.TorusModel.Midpoint.form_midpoint z w (coord (midpoint z w))
  have h' := Gendulphe.TorusModel.Midpoint.form_midpoint (f z) (f w) (coord (f (midpoint z w)))
  simp only [HyperbolicPolygons.Coordinates.form_coord_self,
    HyperbolicPolygons.Coordinates.form_coord, f.dist_eq] at h h'
  rw [dist_comm (f (midpoint z w)), Real.cosh_zero]
  linarith only [h, h']

private theorem mem_reflectedRegion_iff_slack (z : ℍ) :
    z ∈ reflectedRegion ↔ ∀ i, 0 < slack i (ThinPartNativeHalfspaces.coordinates z) := by
  rw [OctagonTriangleInteriors.mem_reflectedRegion_iff]
  change (0 < (mirror z).re ∧ 2 * a * (mirror z).re <
    Complex.normSq (mirror z : ℂ) - 1 ∧ Complex.normSq (mirror z : ℂ) < edgeHeight ^ 2) ↔ _
  rw [R2EOctagonBelyiSide.SectorReflection.mirror_re, edgeHeight_sq]
  change (0 < -z.re ∧ 2 * a * -z.re <
    R2EOctagonBelyiSide.CompactBisectors.modulusSq (mirror z) - 1 ∧
    R2EOctagonBelyiSide.CompactBisectors.modulusSq (mirror z) < u) ↔ _
  rw [R2EOctagonBelyiSide.SectorReflection.mirror_modulusSq,
    R2EOctagonBelyiSide.CompactBisectors.modulusSq_eq]
  have ha : 0 < a := by unfold a; positivity
  have hχ : a * (Real.sqrt 2 - 1) = 1 := by
    have hs := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
    unfold a
    nlinarith only [hs]
  have hoblique : 0 < slack .oblique (ThinPartNativeHalfspaces.coordinates z) ↔
      2 * a * -z.re < z.re ^ 2 + z.im ^ 2 - 1 := by
    rw [← mul_lt_mul_iff_of_pos_left ha, mul_zero]
    have hscale : a * slack .oblique (ThinPartNativeHalfspaces.coordinates z) =
        (z.re ^ 2 + z.im ^ 2 - 1) - 2 * a * -z.re := by
      dsimp [slack, ThinPartNativeHalfspaces.coordinates]
      linear_combination (z.re ^ 2 + z.im ^ 2 - 1) * hχ
    rw [hscale, sub_pos]
  have hcircular : 0 < slack .circular (ThinPartNativeHalfspaces.coordinates z) ↔
      z.re ^ 2 + z.im ^ 2 < u := sub_pos
  constructor
  · intro h i
    cases i with
    | axis => exact h.1
    | circular => exact hcircular.mpr h.2.2
    | oblique => exact hoblique.mpr h.2.1
  · intro h
    exact ⟨h .axis, hoblique.mp (h .oblique), hcircular.mp (h .circular)⟩

private theorem slack_nonneg_of_mem_closure {z : ℍ} (hz : z ∈ closure reflectedRegion)
    (i : Face) : 0 ≤ slack i (ThinPartNativeHalfspaces.coordinates z) := by
  have hcont : Continuous (fun w : ℍ => slack i (ThinPartNativeHalfspaces.coordinates w)) := by
    have hr := UpperHalfPlane.continuous_re
    have hn := (hr.pow 2).add (UpperHalfPlane.continuous_im.pow 2)
    cases i with
    | axis => exact hr.neg
    | circular => exact continuous_const.sub hn
    | oblique =>
        change Continuous (fun w : ℍ => 2 * w.re + (Real.sqrt 2 - 1) *
          (w.re ^ 2 + w.im ^ 2 - 1))
        exact (continuous_const.mul hr).add (continuous_const.mul (hn.sub continuous_const))
  have hsub : reflectedRegion ⊆ {w | 0 ≤ slack i (ThinPartNativeHalfspaces.coordinates w)} :=
    fun w hw => ((mem_reflectedRegion_iff_slack w).mp hw i).le
  exact closure_minimal hsub (isClosed_le continuous_const hcont) hz

private theorem slack_affine (i : Face) (p q : Plane) (t : ℝ) :
    slack i ((1 - t) • p + t • q) = (1 - t) * slack i p + t * slack i q := by
  cases i <;>
    simp only [slack, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    ring

/-- The fixed geodesic midpoint lies on a wall, so affinity and the closed
half-space inequalities place both endpoints on that same wall. -/
theorem common_face_of_agreement {f k : ℍ ≃ᵢ ℍ} {z w : ℍ}
    (hdisj : Disjoint (f '' reflectedRegion) (k '' reflectedRegion))
    (hz : z ∈ closure reflectedRegion) (hw : w ∈ closure reflectedRegion)
    (hz' : f z = k z) (hw' : f w = k w) :
    ∃ i, z ∈ referenceFace i ∧ w ∈ referenceFace i := by
  have he : f (midpoint z w) = k (midpoint z w) := by
    rw [map_midpoint f, map_midpoint k, hz', hw']
  have hm : midpoint z w ∉ reflectedRegion := by
    intro h
    exact Set.disjoint_left.mp hdisj ⟨_, h, rfl⟩ ⟨_, h, he.symm⟩
  have hbad : ∃ i, ¬ 0 < slack i (ThinPartNativeHalfspaces.coordinates (midpoint z w)) := by
    simpa only [mem_reflectedRegion_iff_slack, not_forall] using hm
  obtain ⟨i, hi⟩ := hbad
  obtain ⟨t, ht, ht₁, ht'⟩ := Gendulphe.TorusModel.Midpoint.midpoint_affine z w
  rw [ht', slack_affine] at hi
  have hsum := le_of_not_gt hi
  have hz₀ := slack_nonneg_of_mem_closure hz i
  have hw₀ := slack_nonneg_of_mem_closure hw i
  have hs := sub_pos.mpr ht₁
  have hzt := mul_nonneg hs.le hz₀
  have hwt := mul_nonneg ht.le hw₀
  have hze := le_antisymm (by linarith only [hsum, hwt]) hzt
  have hwe := le_antisymm (by linarith only [hsum, hzt]) hwt
  exact ⟨i, mem_referenceFace_iff.mpr ⟨hz, (mul_eq_zero.mp hze).resolve_left hs.ne'⟩,
    mem_referenceFace_iff.mpr ⟨hw, (mul_eq_zero.mp hwe).resolve_left ht.ne'⟩⟩

open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open ThinPartCoordinateChambers (Label motion)
open NativeMarkedClosedChamber (CenterMark MidpointMark closedHomeomorph closedHomeomorph_apply
  coordinates_injOn_closed_reflected)

local notation "mark[" G "," F "]" =>
  (SphereGeneratorAction.coordinates ∘ OctagonMarkedInterior.point G F)

/-- Closed pullbacks of a common point agree whenever their markings are signed
normalizations of that point's coordinates. -/
theorem closed_pullbacks_eq_of_normalizations (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (hc : CenterMark F) (hm : MidpointMark F)
    {f k : ℍ ≃ᵢ ℍ} {x : ℍ} {g l : Label}
    (hf : f.symm x ∈ closure reflectedRegion) (hk : k.symm x ∈ closure reflectedRegion)
    (hg : mark[G, F] (f.symm x) = motion g (mark[G, F] x))
    (hl : mark[G, F] (k.symm x) = motion l (mark[G, F] x)) :
    f.symm x = k.symm x := by
  have hclosed (z : ℍ) (hz : z ∈ closure reflectedRegion) :
      mark[G, F] z ∈ OctagonTrialFold.closedChamber := by
    have h := (closedHomeomorph G F hc hm ⟨z, hz⟩).property
    rw [closedHomeomorph_apply] at h
    exact h.1
  apply coordinates_injOn_closed_reflected G F hf hk
  have ha := hclosed _ hf
  have hb := hclosed _ hk
  rw [hg] at ha
  rw [hl] at hb
  rw [hg, hl]
  exact OctagonTrialFold.normalized_unique ha hb

/-- Two distinct points in the closed overlap determine a face transition
once the tile-index construction supplies its signed inverse actions. -/
theorem overlap_relative_eq_reflection_of_upstream (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (hc : CenterMark F) (hm : MidpointMark F)
    {b c : Bool} {g k : PSL(2, ℝ)} {l m : Label} {x y : ℍ} (hne : x ≠ y)
    (hdisj : Disjoint (tileMap b g '' reflectedRegion) (tileMap c k '' reflectedRegion))
    (hx : x ∈ tileMap b g '' closure reflectedRegion ∩ tileMap c k '' closure reflectedRegion)
    (hy : y ∈ tileMap b g '' closure reflectedRegion ∩ tileMap c k '' closure reflectedRegion)
    (hl : ∀ p, mark[G, F] ((tileMap b g).symm p) = motion l (mark[G, F] p))
    (hmotion : ∀ p, mark[G, F] ((tileMap c k).symm p) = motion m (mark[G, F] p)) :
    b ≠ c ∧ ∃ i, (tileMap b g).symm x ∈ referenceFace i ∧
      (tileMap b g).symm y ∈ referenceFace i ∧ (tileMap b g)⁻¹ * tileMap c k = faceReflection i := by
  have hpull (f : ℍ ≃ᵢ ℍ) {p : ℍ} (hp : p ∈ f '' closure reflectedRegion) :
      f.symm p ∈ closure reflectedRegion := by
    obtain ⟨z, hz, rfl⟩ := hp
    simpa only [IsometryEquiv.symm_apply_apply] using hz
  have hleft := hpull _ hx.1
  have hright := hpull _ hy.1
  have hagree (p : ℍ) (hp : (tileMap b g).symm p ∈ closure reflectedRegion)
      (hq : (tileMap c k).symm p ∈ closure reflectedRegion) :
      tileMap b g ((tileMap b g).symm p) = tileMap c k ((tileMap b g).symm p) := by
    have he := closed_pullbacks_eq_of_normalizations G F hc hm hp hq (hl p) (hmotion p)
    calc
      _ = p := (tileMap b g).apply_symm_apply p
      _ = tileMap c k ((tileMap c k).symm p) := ((tileMap c k).apply_symm_apply p).symm
      _ = _ := congrArg (tileMap c k) he.symm
  have hzx := hagree x hleft (hpull _ hx.2)
  have hzy := hagree y hright (hpull _ hy.2)
  have hzw := (tileMap b g).symm.injective.ne hne
  have hbc : b ≠ c := by
    intro hbc
    subst c
    have hgk := same_orientation_projective_eq b hzw hzx hzy
    rw [hgk] at hdisj
    obtain ⟨p, hp⟩ := closure_nonempty_iff.mp (show (closure reflectedRegion).Nonempty from ⟨_, hleft⟩)
    exact Set.disjoint_left.mp hdisj ⟨p, hp, rfl⟩ ⟨p, hp, rfl⟩
  obtain ⟨i, hz, hw⟩ := common_face_of_agreement hdisj hleft hright hzx hzy
  exact ⟨hbc, i, hz, hw, opposite_orientation_relative_eq_reflection hbc hzw hz hw hzx hzy⟩

end Bolza.KYBall.NativeMarkedTrialSideRigidity
