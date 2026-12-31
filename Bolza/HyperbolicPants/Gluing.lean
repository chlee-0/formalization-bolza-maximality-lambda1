/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPolygons.Area
public import Mathlib.Topology.MetricSpace.Gluing

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPants.Gluing
open scoped UpperHalfPlane
open Set Topology HyperbolicPolygons.Hexagon HyperbolicPolygons.Area
open ThinPartFanMeasure ThinPartNativeHalfspaces

/-- The cuffs are sides 0, 2, 4 in cyclic order. -/
def cuffIndex (i : Fin 3) : Fin 6 := ⟨2 * i.val, by omega⟩

/-- The sides sewn in Buser's pasting (3.1.3) are sides 1, 3, 5. -/
def seamIndex (i : Fin 3) : Fin 6 := cuffIndex i + 1

abbrev Piece (H : RightAngledHexagon) := region H

theorem vertex_mem_region (H : RightAngledHexagon) (i : Fin 6) :
    H.vertex i ∈ region H :=
  mem_iInter.mpr (fun j => H.vertex_in_halfPlane j i)

theorem spoke_subset_region (H : RightAngledHexagon) {x y : ℍ}
    (hx : x ∈ region H) (hy : y ∈ region H) : spoke x y ⊆ region H := by
  rintro z ⟨t, ht, ht', hz⟩
  refine mem_iInter.mpr fun j => ?_
  have hscore (p : ℍ) (hp : p ∈ region H) :
      affineScore (H.line j) (coordinates p) ≤ 0 := by
    rw [score_eq]
    exact mul_nonpos_of_nonpos_of_nonneg (mem_iInter.mp hp j) (by positivity)
  have h := score_eq (H.line j) z
  rw [hz, score_affine_two] at h
  change HyperbolicPolygons.Coordinates.form (HyperbolicPolygons.Coordinates.coord z)
    (H.line j).outward ≤ 0
  apply nonpos_of_mul_nonpos_left _ (show 0 < 2 * z.im by positivity)
  rw [← h]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht') (hscore x hx))
    (mul_nonpos_of_nonneg_of_nonpos ht (hscore y hy))

theorem side_subset_region (H : RightAngledHexagon) (i : Fin 6) :
    H.side i ⊆ region H :=
  spoke_subset_region H (vertex_mem_region H i) (vertex_mem_region H (i + 1))

theorem vertex_mem_side_start (H : RightAngledHexagon) (i : Fin 6) :
    H.vertex i ∈ H.side i := by
  exact ⟨0, le_rfl, zero_le_one, by simp⟩

theorem vertex_mem_side_end (H : RightAngledHexagon) (i : Fin 6) :
    H.vertex (i + 1) ∈ H.side i := by
  exact ⟨1, zero_le_one, le_rfl, by simp⟩

/-- Union of the three labelled closed seam segments in the upper half-plane. -/
def seams (H : RightAngledHexagon) : Set ℍ := ⋃ i : Fin 3, H.side (seamIndex i)

def seamSet (H : RightAngledHexagon) : Set (Piece H) := Subtype.val ⁻¹' seams H

instance seamSetNonempty (H : RightAngledHexagon) : Nonempty (seamSet H) :=
  ⟨⟨⟨H.vertex (seamIndex 0), vertex_mem_region H _⟩,
    mem_iUnion.mpr ⟨0, vertex_mem_side_start H _⟩⟩⟩

theorem seams_compact (H : RightAngledHexagon) : IsCompact (seams H) :=
  isCompact_iUnion (fun i => spoke_compact (H.vertex (seamIndex i)) (H.vertex (seamIndex i + 1)))

private theorem seams_subset_region (H : RightAngledHexagon) : seams H ⊆ region H := by
  intro z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  exact side_subset_region H (seamIndex i) hi

private theorem seamSet_compact (H : RightAngledHexagon) : IsCompact (seamSet H) := by
  have hsub : seams H ⊆ range (Subtype.val : Piece H → ℍ) := by
    rw [Subtype.range_val]
    exact seams_subset_region H
  have he : IsEmbedding (Subtype.val : Piece H → ℍ) := IsEmbedding.subtypeVal
  exact he.isInducing.isCompact_preimage' (seams_compact H) hsub

/-- The metric separation quotient of the two copies, identifying
corresponding points on the odd sides by the identity map. -/
abbrev Pants (H : RightAngledHexagon) :=
  Metric.GlueSpace (isometry_subtype_coe (s := seamSet H)) (isometry_subtype_coe (s := seamSet H))

abbrev left (H : RightAngledHexagon) : Piece H → Pants H := Metric.toGlueL _ _

abbrev right (H : RightAngledHexagon) : Piece H → Pants H := Metric.toGlueR _ _

theorem left_isometry (H : RightAngledHexagon) : Isometry (left H) :=
  Metric.toGlueL_isometry _ _

theorem right_isometry (H : RightAngledHexagon) : Isometry (right H) :=
  Metric.toGlueR_isometry _ _

theorem seam_identified (H : RightAngledHexagon) (p : Piece H) (hp : p ∈ seamSet H) :
    left H p = right H p :=
  congrFun (Metric.toGlue_commute (isometry_subtype_coe (s := seamSet H))
    (isometry_subtype_coe (s := seamSet H))) ⟨p, hp⟩

private theorem glueDist_lr (H : RightAngledHexagon) (p q : Piece H) :
    dist (left H p) (right H q) =
      ⨅ z : seamSet H, dist p z.val + dist q z.val := by
  change (⨅ z : seamSet H, dist p z.val + dist q z.val) + 0 = _
  exact add_zero _

private theorem exists_attained_iInf {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : IsCompact s) (hne : s.Nonempty) (f : X → ℝ) (hf : Continuous f) :
    ∃ z : s, (⨅ w : s, f w.val) = f z.val := by
  obtain ⟨x, hx, hmin⟩ := hs.exists_isMinOn hne hf.continuousOn
  let z : s := ⟨x, hx⟩
  have hleast : IsLeast (range (fun w : s => f w.val)) (f z.val) := by
    refine ⟨mem_range_self z, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact (isMinOn_iff.mp hmin) w.val w.property
  exact ⟨z, hleast.csInf_eq⟩

/-- The distance between points of opposite hexagons is attained by going
through a point of one of the three closed seams. -/
theorem dist_across (H : RightAngledHexagon) (p q : Piece H) :
    ∃ z : seamSet H,
      dist (left H p) (right H q) = dist p z.val + dist q z.val := by
  let w : seamSet H := Classical.choice (inferInstance : Nonempty (seamSet H))
  have hne : (seamSet H).Nonempty := ⟨w.val, w.property⟩
  let f : Piece H → ℝ := fun z => dist p z + dist q z
  have hcont : Continuous f :=
    (continuous_const.dist continuous_id).add (continuous_const.dist continuous_id)
  obtain ⟨z, hz⟩ := exists_attained_iInf (seamSet_compact H) hne f hcont
  exact ⟨z, (glueDist_lr H p q).trans hz⟩

theorem left_eq_right_iff (H : RightAngledHexagon) (p q : Piece H) :
    left H p = right H q ↔ p = q ∧ p ∈ seamSet H := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := dist_across H p q
    rw [h, dist_self] at hz
    have hp₀ : 0 ≤ dist p z.val := dist_nonneg
    have hq₀ : 0 ≤ dist q z.val := dist_nonneg
    have hp : p = z.val := dist_eq_zero.mp (by linarith)
    have hq : q = z.val := dist_eq_zero.mp (by linarith)
    exact ⟨hp.trans hq.symm, hp.symm ▸ z.property⟩
  · rintro ⟨rfl, hp⟩
    exact seam_identified H p hp

theorem range_left_union_right (H : RightAngledHexagon) :
    range (left H) ∪ range (right H) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨a, rfl⟩ := Quotient.mk_surjective x
  cases a with
  | inl p => exact Or.inl ⟨p, rfl⟩
  | inr p => exact Or.inr ⟨p, rfl⟩

end Bolza.HyperbolicPants.Gluing
