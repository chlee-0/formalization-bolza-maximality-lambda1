/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistIndexedSignedLift
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistLocalCuffLine
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistAffineBankAngle
import Bolza.ThinPartCellRadial
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistIndexedAffineBank

open Set Filter Topology Metric Model Geodesics ClosedGeodesicsLoops
open HyperbolicPolygons.Lines HyperbolicPolygons.Hexagon
open CutTopologyHalfPatches (signedValue)
open CutMeshExistIndexedSignedLift CutMeshExistLocalCuffLine CutMeshExistAffineBankAngle
open CutMeshExistNativeStarRegion
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutSignedExtension
open ThinPartFermi (Plane)
open ThinPartNativeHalfspaces ThinPartCellRadial
open scoped UpperHalfPlane

private theorem signedScore_affine (L : GeodesicLine) (d : ℝ) :
    Convex ℝ {p : Plane | 0 < d * affineScore L p} := by
  intro p hp q hq a b ha hb hab
  change 0 < d * affineScore L p at hp
  change 0 < d * affineScore L q at hq
  change 0 < d * affineScore L (a • p + b • q)
  have he : a = 1 - b := by linarith
  rw [he, score_affine_two, ← he, mul_add, mul_left_comm d a, mul_left_comm d b]
  by_cases h : a = 0
  · have hb' : 0 < b := by linarith
    simpa only [h, zero_mul, zero_add] using mul_pos hb' hq
  · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm h)) hp) (mul_nonneg hb hq.le)

private theorem same_strict_sign {B : Set Plane} (hB : Convex ℝ B)
    (L : GeodesicLine) (f : B → ℝ) (hf : Continuous f)
    (hzero : ∀ x : B, f x = 0 ↔ affineScore L x.val = 0)
    (d : ℝ) (p q : B) (hp : 0 < d * affineScore L p.val) (hq : 0 < d * affineScore L q.val) :
    (0 < f p ↔ 0 < f q) := by
  let U := {x : B | 0 < d * affineScore L x.val}
  have hU : IsPreconnected U := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    have he : Subtype.val '' U = B ∩ {x : Plane | 0 < d * affineScore L x} := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p.property, hp⟩
      · intro h
        exact ⟨⟨x, h.1⟩, h.2, rfl⟩
    rw [he]
    exact (hB.inter (signedScore_affine L d)).isPreconnected
  have hne (x : B) (hx : x ∈ U) : f x ≠ 0 := by
    intro hz
    have hpos : 0 < d * affineScore L x.val := hx
    rw [(hzero x).mp hz, mul_zero] at hpos
    exact (lt_irrefl 0) hpos
  rcases hU.mapsTo_Ioi_or_Iio hf.continuousOn hne with h | h
  · exact iff_of_true (h hp) (h hq)
  · have hp' : f p < 0 := h hp
    have hq' : f q < 0 := h hq
    exact iff_of_false (not_lt_of_ge hp'.le) (not_lt_of_ge hq'.le)

private theorem orient_score {B : Set Plane} (hB : Convex ℝ B)
    (L : GeodesicLine) (f : B → ℝ) (hf : Continuous f)
    (hzero : ∀ x : B, f x = 0 ↔ affineScore L x.val = 0)
    (p q : B) (hp : 0 < f p) (hq : f q < 0) :
    ∃ d : ℝ, d ≠ 0 ∧ ∀ x : B, (0 ≤ f x ↔ 0 ≤ d * affineScore L x.val) := by
  let d := affineScore L p.val
  have hd : d ≠ 0 := fun h => hp.ne' ((hzero p).mpr h)
  have hsP : 0 < d * affineScore L p.val := mul_self_pos.mpr hd
  have hsQ : d * affineScore L q.val < 0 := by
    by_contra! h
    have hn : affineScore L q.val ≠ 0 := fun h' => hq.ne ((hzero q).mpr h')
    have hq' := lt_of_le_of_ne h (Ne.symm (mul_ne_zero hd hn))
    exact (not_lt_of_ge hq.le) ((same_strict_sign hB L f hf hzero d p q hsP hq').mp hp)
  refine ⟨d, hd, fun x => ?_⟩
  rcases lt_trichotomy (d * affineScore L x.val) 0 with h | h | h
  · have h1 : 0 < (-d) * affineScore L x.val := by rwa [neg_mul, neg_pos]
    have h2 : 0 < (-d) * affineScore L q.val := by rwa [neg_mul, neg_pos]
    have hf' : ¬ 0 < f x := fun h' =>
      (not_lt_of_ge hq.le) ((same_strict_sign hB L f hf hzero (-d) x q h1 h2).mp h')
    have hfn : f x ≠ 0 := fun h' => h.ne (by rw [(hzero x).mp h', mul_zero])
    have hfneg : f x < 0 := lt_of_le_of_ne (le_of_not_gt hf') hfn
    exact iff_of_false (not_le_of_gt hfneg) (not_le_of_gt h)
  · rw [(hzero x).mpr ((mul_eq_zero.mp h).resolve_left hd), h]
  · exact iff_of_true ((same_strict_sign hB L f hf hzero d p x hsP h).mp hp).le h.le

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X}

private theorem signedValue_neg_of_opposite_positive (b : Bool) {r : ℝ}
    (h : 0 < signedValue (!b) r) : signedValue b r < 0 := by
  cases b <;> simp [signedValue] at h ⊢ <;> linarith only [h]

private theorem strict_sample_at_indexed_cuff (A : Collars c) (b : Fin n × Bool)
    (z : ℍ) (hz : X.projection z ∈ range (c b.1).path)
    {V : Set ℍ} (hV : IsOpen V) (hzV : z ∈ V) :
    ∃ (u : indexedSignedDomain A b), u.val ∈ V ∧
      0 < signedValue b.2 (radius A b.1 (indexedTubePoint A b u)) := by
  have ht : X.projection z ∈ A.tube b.1 := by
    rw [← A.centerTrace b.1] at hz
    obtain ⟨θ, hθ⟩ := hz
    exact hθ ▸ (A.chart b.1 (CutTopologyCuffCylinder.center, θ)).property
  let w : A.tube b.1 := ⟨X.projection z, ht⟩
  have hw : radius A b.1 w = 0 := (radius_zero_iff A b.1 w).mpr hz
  let u : indexedSignedDomain A b := ⟨z, ht, by
    change 0 ≤ signedValue b.2 (radius A b.1 w)
    rw [hw]
    cases h : b.2 <;> simp [signedValue, h]⟩
  obtain ⟨w, hwV, hw⟩ := (mem_closure_iff_nhds.mp (indexed_strict_signed_dense A b u)) _
    ((hV.preimage continuous_subtypeVal).mem_nhds hzV)
  exact ⟨w, hwV, hw⟩

/-- The weak signed lift of an indexed collar is the affine half-plane
of the native angle theorem in a neighborhood of the actual cuff. -/
theorem indexedSignedDomain_eq_starRegion_near (A : Collars c) (b : Fin n × Bool)
    (z : indexedSignedDomain A b) (hz : X.projection z.val ∈ range (c b.1).path) :
    ∃ (θ : Real.Angle) (r : ℝ), 0 < r ∧
      ∀ u ∈ ball z.val r, u ∈ indexedSignedDomain A b ↔ u ∈ starRegion z.val (some θ) := by
  obtain ⟨L, r₀, hr₀, hzL, hline⟩ := exists_local_cuff_line (c b.1) z.val hz
  let O := ball z.val r₀ ∩ X.projection ⁻¹' A.tube b.1
  have hO : IsOpen O := isOpen_ball.inter ((A.openTube b.1).preimage (projection_continuous X))
  have hzO : z.val ∈ O := ⟨mem_ball_self hr₀, (indexedTubePoint A b z).property⟩
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp (coordinates_openMap _ hO) (coordinates z.val)
    (mem_image_of_mem _ hzO)
  let B := ball (coordinates z.val) ε
  have hcoordDom (p : B) : p.val.1 ^ 2 < p.val.2 := by
    obtain ⟨u, _, h⟩ := hsub p.property
    exact h ▸ coordinates_domain u
  let x (p : B) : ℍ := coordinateHomeomorph.symm ⟨p.val, hcoordDom p⟩
  have hx (p : B) : coordinates (x p) = p.val :=
    congrArg Subtype.val (coordinateHomeomorph.apply_symm_apply ⟨p.val, hcoordDom p⟩)
  have hregion (p : B) : x p ∈ O := by
    obtain ⟨u, hu, h⟩ := hsub p.property
    exact (coordinates_injective (h.trans (hx p).symm)) ▸ hu
  let t (p : B) : A.tube b.1 := ⟨X.projection (x p), (hregion p).2⟩
  let f (p : B) := signedValue b.2 (radius A b.1 (t p))
  have ht : Continuous t := ((projection_continuous X).comp
    (coordinateHomeomorph.symm.continuous.comp (continuous_subtypeVal.subtype_mk _))).subtype_mk _
  have hf : Continuous f := by
    have h := (radius_continuous A b.1).comp ht
    cases hb : b.2
    · simpa [f, signedValue, hb, Function.comp_def] using h.neg
    · simpa [f, signedValue, hb, Function.comp_def] using h
  have hzero (p : B) : f p = 0 ↔ affineScore L p.val = 0 := by
    have he : f p = 0 ↔ radius A b.1 (t p) = 0 := by
      cases hb : b.2 <;> simp [f, signedValue, hb]
    rw [he, radius_zero_iff]
    change (X.projection (x p) ∈ range (c b.1).path) ↔ _
    rw [hline _ (hregion p).1, ← hx p]
    exact carrier_iff_equation L _
  let U := coordinates ⁻¹' B
  have hU : IsOpen U := isOpen_ball.preimage coordinates_continuous
  have hzU : z.val ∈ U := mem_ball_self hε
  obtain ⟨p, hp, hpos⟩ := strict_sample_at_indexed_cuff A b z.val hz hU hzU
  obtain ⟨q, hq, hneg⟩ := strict_sample_at_indexed_cuff A (b.1, !b.2) z.val hz hU hzU
  have hread (u : U) (h : X.projection u.val ∈ A.tube b.1) :
      t ⟨coordinates u.val, u.property⟩ = ⟨X.projection u.val, h⟩ :=
    Subtype.ext (congrArg X.projection (coordinates_injective (hx ⟨coordinates u.val, u.property⟩)))
  have hfP : 0 < f ⟨coordinates p.val, hp⟩ := by
    change 0 < signedValue b.2 (radius A b.1 (t ⟨coordinates p.val, hp⟩))
    rw [hread ⟨p.val, hp⟩ (indexedTubePoint A b p).property]
    exact hpos
  have hfQ : f ⟨coordinates q.val, hq⟩ < 0 := by
    change signedValue b.2 (radius A b.1 (t ⟨coordinates q.val, hq⟩)) < 0
    rw [hread ⟨q.val, hq⟩ (indexedTubePoint A (b.1, !b.2) q).property]
    exact signedValue_neg_of_opposite_positive b.2 hneg
  obtain ⟨d, hd, hsign⟩ := orient_score (convex_ball _ _) L f hf hzero
    ⟨coordinates p.val, hp⟩ ⟨coordinates q.val, hq⟩ hfP hfQ
  obtain ⟨θ, hθ⟩ := exists_starRegion_eq_affineBank L z.val hzL d hd
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z.val hzU
  refine ⟨θ, r, hr, fun u hu => ?_⟩
  let w : B := ⟨coordinates u, hball hu⟩
  have huT : X.projection u ∈ A.tube b.1 := by
    have h : x w = u := coordinates_injective (hx w)
    exact h ▸ (hregion w).2
  have hS : u ∈ indexedSignedDomain A b ↔ 0 ≤ f w := by
    change u ∈ indexedSignedDomain A b ↔ 0 ≤ signedValue b.2 (radius A b.1 (t ⟨coordinates u, hball hu⟩))
    rw [hread ⟨u, hball hu⟩ huT]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨huT, h⟩⟩
  exact hS.trans ((hsign w).trans (hθ u).symm)

end Bolza.PaperSkeleton.BersDraft.CutMeshExistIndexedAffineBank
