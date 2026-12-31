/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeBranchCover
public import Bolza.PaperSkeleton.BersDraft.CutTopologyTriangleProjection
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeSubtriangle

open Set Metric Model Geodesics
open ThinPartFermi (Plane)
open ThinPartFanTriangles ThinPartNativeHalfspaces ThinPartTriangleSquare ThinPartAmbientCharts
open CutMeshPolygonMarks CutMeshClosedFan CutTopologyCuffAxes CutTopologyCuffCylinder
open CutTopologyTriangleProjection CutMeshEqualityPantsNativeBranchCover
open scoped UpperHalfPlane BigOperators

/-- A coordinate convex set containing the three vertices contains
every point of the literal closed native triangle. -/
theorem triangle_subset_coordinate_preimage {V : Set Plane} (hV : Convex ℝ V)
    {u v w : ℍ} (hu : coordinates u ∈ V) (hv : coordinates v ∈ V) (hw : coordinates w ∈ V) :
    triangle u v w ⊆ coordinates ⁻¹' V := by
  intro y hy
  obtain ⟨a, b, ha, hb, hab, hy⟩ := hy
  let coeff : Fin 3 → ℝ := ![1 - a - b, a, b]
  let pt : Fin 3 → Plane := ![coordinates u, coordinates v, coordinates w]
  have hnonneg (i : Fin 3) (_ : i ∈ (Finset.univ : Finset (Fin 3))) : 0 ≤ coeff i := by
    fin_cases i
    · change 0 ≤ 1 - a - b
      linarith only [hab]
    · exact ha
    · exact hb
  have hsum : ∑ i, coeff i = 1 := by
    rw [Fin.sum_univ_three]
    change 1 - a - b + a + b = 1
    ring
  have hmem (i : Fin 3) (_ : i ∈ (Finset.univ : Finset (Fin 3))) : pt i ∈ V := by
    fin_cases i
    · exact hu
    · exact hv
    · exact hw
  have h := hV.sum_mem hnonneg hsum hmem
  change coordinates y ∈ V
  rw [hy]
  rw [Fin.sum_univ_three] at h
  exact h

private theorem coordinate_triangle_convex (u v w : ℍ) :
    Convex ℝ (coordinates '' triangle u v w) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  obtain ⟨s, t, hs, ht, hst, hx⟩ := hx
  obtain ⟨p, q, hp, hq, hpq, hy⟩ := hy
  have hble : b ≤ 1 := by linarith only [ha, hab]
  let z := interpolate x y b hb hble
  have hz : coordinates z = a • coordinates x + b • coordinates y := by
    change coordinates (interpolate x y b hb hble) = _
    rw [coordinates_interpolate, show 1 - b = a by linarith only [hab]]
  refine ⟨z, ⟨a * s + b * p, a * t + b * q,
    add_nonneg (mul_nonneg ha hs) (mul_nonneg hb hp),
    add_nonneg (mul_nonneg ha ht) (mul_nonneg hb hq), ?_, ?_⟩, hz⟩
  · nlinarith only [hab, mul_le_mul_of_nonneg_left hst ha, mul_le_mul_of_nonneg_left hpq hb]
  · rw [hz, hx, hy, show b = 1 - a by linarith only [hab]]
    apply Prod.ext <;> dsimp <;> ring

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {o : ℍ}

/-- Choosing all three vertices in one realized face keeps the literal
closed refinement triangle in that face. -/
theorem triangle_in_fan_face (P : MarkedPolygonFamily A D o) (q : FanFace P)
    (u v w : faceDomain P q) : triangle u.val v.val w.val ⊆ faceDomain P q := by
  have hconv : Convex ℝ (coordinates '' faceDomain P q) := coordinate_triangle_convex _ _ _
  have hsub := triangle_subset_coordinate_preimage hconv
    (mem_image_of_mem coordinates u.property) (mem_image_of_mem coordinates v.property)
    (mem_image_of_mem coordinates w.property)
  intro z hz
  obtain ⟨a, ha, he⟩ := hsub hz
  exact (coordinates_injective he) ▸ ha

/-- A common scale for every realized fan face. A nondegenerate triangle
at that scale gives an actual native patch with the specified three vertices. -/
theorem exists_small_fan_triangle_patches (P : MarkedPolygonFamily A D o) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (q : FanFace P) (u : faceDomain P q) (v w : ℍ),
      dist (coordinates v) (coordinates u.val) < δ →
      dist (coordinates w) (coordinates u.val) < δ →
      determinant u.val v w ≠ 0 →
      ∃ T : TrianglePatch X, T.x = u.val ∧ T.p = v ∧ T.q = w := by
  obtain ⟨δ, hδ, hbranch⟩ := exists_fan_branch_radius P
  refine ⟨δ, hδ, fun q u v w hv hw hn => ?_⟩
  obtain ⟨a, ha⟩ := hbranch q u
  have hs : triangle u.val v w ⊆ coordinates ⁻¹' ball (coordinates u.val) δ :=
    triangle_subset_coordinate_preimage (convex_ball _ _) (mem_ball_self hδ)
      (mem_ball.mpr hv) (mem_ball.mpr hw)
  exact ⟨⟨a, u.val, v, w, hn, hs.trans ha⟩, rfl, rfl, rfl⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeSubtriangle
