/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyDirichletLines
public import Bolza.ThinPartCellSegments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyTraceEndpoints

open Set Topology Model
open ThinPartFermi (Plane)
open ThinPartNativeDirichlet ThinPartNativeHalfspaces ThinPartBisectorMeasure ThinPartCellSegments
open HyperbolicPolygons.Coordinates (form)
open HyperbolicPolygons.Lines HyperbolicPolygons.Hexagon CutTopologyDirichletLines
open scoped UpperHalfPlane

private theorem eq_segment_of_linear_projection
    {S : Set Plane} (hc : IsCompact S) (hv : Convex ℝ S) (hne : S.Nonempty)
    (f : Plane →ₗ[ℝ] ℝ) (hf : Continuous f) (hi : InjOn f S) :
    ∃ p ∈ S, ∃ q ∈ S, S = segment ℝ p q := by
  obtain ⟨a, b, hab, he⟩ :=
    compact_convex_interval (f '' S) (hc.image hf) (hv.linear_image f) (hne.image f)
  obtain ⟨p, hp, hpa⟩ := (show a ∈ f '' S from he.symm ▸ left_mem_Icc.mpr hab)
  obtain ⟨q, hq, hqb⟩ := (show b ∈ f '' S from he.symm ▸ right_mem_Icc.mpr hab)
  refine ⟨p, hp, q, hq, Set.Subset.antisymm ?_ (hv.segment_subset hp hq)⟩
  intro z hz
  have hz' : f z ∈ segment ℝ a b := by
    rw [segment_eq_Icc hab, ← he]
    exact mem_image_of_mem f hz
  obtain ⟨s, t, hs, ht, hst, hsum⟩ := hz'
  have hw : s • p + t • q ∈ S := hv hp hq hs ht hst
  have hwz : f (s • p + t • q) = f z := by
    simpa only [map_add, map_smul, hpa, hqb] using hsum
  exact ⟨s, t, hs, ht, hst, hi hw hz hwz⟩

private theorem eq_segment_on_line (L : GeodesicLine)
    {S : Set Plane} (hc : IsCompact S) (hv : Convex ℝ S) (hne : S.Nonempty)
    (hS : S ⊆ {p | affineScore L p = 0}) :
    ∃ p ∈ S, ∃ q ∈ S, S = segment ℝ p q := by
  by_cases hd : L.outward.2.1 - L.outward.2.2 = 0
  · have hn : L.outward.1 ≠ 0 := by
      intro h
      have hu := L.unit
      change L.outward.1 * L.outward.1 + L.outward.2.1 * L.outward.2.1 -
        L.outward.2.2 * L.outward.2.2 = 1 at hu
      rw [sub_eq_zero.mp hd, h] at hu
      linarith
    apply eq_segment_of_linear_projection hc hv hne (LinearMap.snd ℝ ℝ ℝ) continuous_snd
    intro p hp q hq he
    have hp' : affineScore L p = 0 := hS hp
    have hq' : affineScore L q = 0 := hS hq
    simp only [affineScore, hd, zero_mul, add_zero] at hp' hq'
    have hx : (2 * L.outward.1) * p.1 = (2 * L.outward.1) * q.1 := by linarith
    exact Prod.ext (mul_left_cancel₀ (mul_ne_zero (by norm_num) hn) hx) he
  · apply eq_segment_of_linear_projection hc hv hne (LinearMap.fst ℝ ℝ ℝ) continuous_fst
    intro p hp q hq he
    have hp' : affineScore L p = 0 := hS hp
    have hq' : affineScore L q = 0 := hS hq
    change p.1 = q.1 at he
    simp only [affineScore, he] at hp'
    unfold affineScore at hq'
    have hy : (L.outward.2.1 - L.outward.2.2) * p.2 =
        (L.outward.2.1 - L.outward.2.2) * q.2 := by linarith
    exact Prod.ext he (mul_left_cancel₀ hd hy)

private theorem affine_zero_convex (f : Plane → ℝ)
    (hf : ∀ p q t, f ((1 - t) • p + t • q) = (1 - t) * f p + t * f q) :
    Convex ℝ {p | f p = 0} := by
  intro p hp q hq a b _ _ hab
  have ha : 1 - b = a := by linarith
  change f (a • p + b • q) = 0
  rw [← ha, hf, (show f p = 0 from hp), (show f q = 0 from hq)]
  simp

private theorem cell_trace_compact_convex (X : Surface) (x : ℍ) (L : GeodesicLine) :
    IsCompact (coordinates '' (cell X.group x ∩ L.carrier)) ∧
    Convex ℝ (coordinates '' (cell X.group x ∩ L.carrier)) := by
  letI compactQuotient : CompactSpace (ThinPartEmbeddedCollar.Ambient X.group) :=
    X.quotient.symm.compactSpace
  have hs : Continuous (affineScore L) :=
    ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).sub continuous_const
  rw [cell_trace_image (X := X) x L]
  exact ⟨((cell_compact X.group x).image coordinates_continuous).inter_right
      (isClosed_eq hs continuous_const),
    (cell_image_convex X.group x).inter (affine_zero_convex _ (score_affine_two L))⟩

/-- A nonempty clipped cuff line is a closed affine segment, with the
coincident-endpoint case retained. -/
theorem cell_trace_segment (X : Surface) (x : ℍ) (L : GeodesicLine)
    (hne : (cell X.group x ∩ L.carrier).Nonempty) :
    ∃ p ∈ cell X.group x ∩ L.carrier, ∃ q ∈ cell X.group x ∩ L.carrier,
      coordinates '' (cell X.group x ∩ L.carrier) = segment ℝ (coordinates p) (coordinates q) := by
  obtain ⟨hc, hv⟩ := cell_trace_compact_convex X x L
  have hs : coordinates '' (cell X.group x ∩ L.carrier) ⊆ {p | affineScore L p = 0} := by
    rw [cell_trace_image (X := X) x L]
    exact inter_subset_right
  obtain ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, he⟩ :=
    eq_segment_on_line L hc hv (hne.image coordinates) hs
  exact ⟨p, hp, q, hq, he⟩

private theorem side_trace_image (X : Surface) (x : ℍ) (g : X.group) (L : GeodesicLine) :
    coordinates '' (cellOverlap X.group x g ∩ L.carrier) =
      (coordinates '' (cell X.group x ∩ L.carrier)) ∩
        {p | cut x ((g : ℍ ≃ᵢ ℍ) x) p = 0} := by
  rw [cellOverlap_eq]
  ext p
  constructor
  · rintro ⟨w, ⟨⟨hw, hcut⟩, hL⟩, rfl⟩
    exact ⟨⟨w, ⟨hw, hL⟩, rfl⟩, (distance_eq_iff_cut w x _).mp hcut⟩
  · rintro ⟨⟨w, ⟨hw, hL⟩, rfl⟩, hcut⟩
    exact ⟨w, ⟨⟨hw, (distance_eq_iff_cut w x _).mpr hcut⟩, hL⟩, rfl⟩

/-- A wall clipped to a closed Dirichlet side is empty, a point, or a
closed segment. This includes a cuff coincident with a whole side. -/
theorem side_trace_segment (X : Surface) (x : ℍ) (g : X.group) (L : GeodesicLine)
    (hne : (cellOverlap X.group x g ∩ L.carrier).Nonempty) :
    ∃ p ∈ cellOverlap X.group x g ∩ L.carrier, ∃ q ∈ cellOverlap X.group x g ∩ L.carrier,
      coordinates '' (cellOverlap X.group x g ∩ L.carrier) =
        segment ℝ (coordinates p) (coordinates q) := by
  let y := (g : ℍ ≃ᵢ ℍ) x
  have hcut : Continuous (cut x y) := by
    unfold cut
    fun_prop
  obtain ⟨hc, hv⟩ := cell_trace_compact_convex X x L
  have hco : IsCompact (coordinates '' (cellOverlap X.group x g ∩ L.carrier)) := by
    rw [side_trace_image]
    exact hc.inter_right (isClosed_eq hcut continuous_const)
  have hconv : Convex ℝ (coordinates '' (cellOverlap X.group x g ∩ L.carrier)) := by
    rw [side_trace_image]
    exact hv.inter (affine_zero_convex _ (cut_segment x y))
  have hsub : coordinates '' (cellOverlap X.group x g ∩ L.carrier) ⊆
      {p | affineScore L p = 0} := by
    rw [side_trace_image, cell_trace_image (X := X) x L]
    exact inter_subset_left.trans inter_subset_right
  obtain ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, he⟩ :=
    eq_segment_on_line L hco hconv (hne.image coordinates) hsub
  exact ⟨p, hp, q, hq, he⟩

end Bolza.PaperSkeleton.BersDraft.CutTopologyTraceEndpoints
