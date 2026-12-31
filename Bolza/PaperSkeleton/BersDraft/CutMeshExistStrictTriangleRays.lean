/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartAngularFan
public import Bolza.PaperSkeleton.BersDraft.CutMeshTriangleInterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistStrictTriangleRays

open Set Topology
open ThinPartFermi (Plane)
open ThinPartNativeHalfspaces ThinPartFanTriangles ThinPartTriangleDirections ThinPartTriangleSquare
open ThinPartTangentFan ThinPartAngularFan CutMeshTriangleCoordinates CutMeshTriangleInterior
open scoped UpperHalfPlane

theorem circleDirection_ne_zero (θ : Real.Angle) : circleDirection θ ≠ 0 := by
  intro h
  have hu := circleDirection_unit θ
  rw [h] at hu
  norm_num at hu

private theorem pos_coefficients {x p q : ℍ} {θ : Real.Angle}
    (h : θ ∈ angularCone x p q) (hp : circleDirection θ ∉ unitRay x p)
    (hq : circleDirection θ ∉ unitRay x q) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      circleDirection θ = a • velocity x p 0 + b • velocity x q 0 := by
  obtain ⟨a, b, ha, hb, he⟩ := h
  refine ⟨a, b, lt_of_le_of_ne ha ?_, lt_of_le_of_ne hb ?_, he⟩
  · intro hzero
    rw [← hzero, zero_smul, zero_add] at he
    have hb' : 0 < b := by
      refine lt_of_le_of_ne hb (fun h₀ => circleDirection_ne_zero θ ?_)
      simpa only [← h₀, zero_smul] using he
    exact hq ⟨circleDirection_unit θ, b, hb', he⟩
  · intro hzero
    rw [← hzero, zero_smul, add_zero] at he
    have ha' : 0 < a := by
      refine lt_of_le_of_ne ha (fun h₀ => circleDirection_ne_zero θ ?_)
      simpa only [← h₀, zero_smul] using he
    exact hp ⟨circleDirection_unit θ, a, ha', he⟩

private theorem ray_coordinate_affine {x p q u : ℍ} {v : Plane} {a b t : ℝ}
    (hv : v = a • velocity x p 0 + b • velocity x q 0)
    (hu : coordinates u = coordinates x + t • coordinateTangent x v) :
    coordinates u = faceAffine x p q (t * a, t * b) := by
  rw [hv, coordinateTangent_add, coordinateTangent_smul, coordinateTangent_smul,
    coordinateTangent_velocity, coordinateTangent_velocity] at hu
  rw [hu]
  apply Prod.ext <;> dsimp [faceAffine] <;> ring

/-- A direction in a native corner sector away from both edge rays
has an arbitrarily short ray inside the open triangle. -/
theorem angularCone_interior_ray {x p q : ℍ} {θ : Real.Angle} (hd : determinant x p q ≠ 0)
    (h : θ ∈ angularCone x p q) (hp : circleDirection θ ∉ unitRay x p)
    (hq : circleDirection θ ∉ unitRay x q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t ≤ ε →
      ∃ u ∈ interior (triangle x p q),
        coordinates u = coordinates x + t • coordinateTangent x (circleDirection θ) := by
  obtain ⟨a, b, ha, hb, he⟩ := pos_coefficients h hp hq
  obtain ⟨δ, hδ, hray⟩ := cone_small_ray x p q (circleDirection θ) h (circleDirection_ne_zero θ)
  have hpos : 0 < a + b := add_pos ha hb
  let R := 1 / (2 * (a + b))
  have hR : 0 < R := one_div_pos.mpr (mul_pos (by norm_num) hpos)
  refine ⟨min δ R, lt_min hδ hR, fun t ht htmin => ?_⟩
  obtain ⟨u, _, hu⟩ := hray t ht (htmin.trans (min_le_left _ _))
  have htR : t ≤ 1 / (2 * (a + b)) := htmin.trans (min_le_right _ _)
  have ht' := (le_div_iff₀ (mul_pos (by norm_num) hpos)).mp htR
  have hsum : t * a + t * b < 1 := by nlinarith only [ht']
  refine ⟨u, (mem_triangle_interior_iff_weights x p q hd u).mpr ?_, hu⟩
  rw [ray_coordinate_affine he hu, faceWeights_affine x p q hd]
  exact ⟨mul_pos ht ha, mul_pos ht hb, hsum⟩

/-- Disjoint native open triangles can share only edge-ray directions
in their angular sectors at the common vertex. -/
theorem angularCone_inter_finite {x p q r s : ℍ}
    (hd : determinant x p q ≠ 0) (hd' : determinant x r s ≠ 0)
    (hdis : Disjoint (interior (triangle x p q)) (interior (triangle x r s))) :
    (angularCone x p q ∩ angularCone x r s).Finite := by
  let E (p : ℍ) := circleDirection ⁻¹' unitRay x p
  have hE (p : ℍ) : (E p).Finite :=
    (unitRay_subsingleton x p).finite.preimage circleDirection_injective.injOn
  apply (((hE p).union (hE q)).union ((hE r).union (hE s))).subset
  intro θ hθ
  by_contra h
  have hp : circleDirection θ ∉ unitRay x p := fun hp => h (Or.inl (Or.inl hp))
  have hq : circleDirection θ ∉ unitRay x q := fun hq => h (Or.inl (Or.inr hq))
  have hr : circleDirection θ ∉ unitRay x r := fun hr => h (Or.inr (Or.inl hr))
  have hs : circleDirection θ ∉ unitRay x s := fun hs => h (Or.inr (Or.inr hs))
  obtain ⟨ε, hε, hleft⟩ := angularCone_interior_ray hd hθ.1 hp hq
  obtain ⟨δ, hδ, hright⟩ := angularCone_interior_ray hd' hθ.2 hr hs
  have ht := lt_min hε hδ
  obtain ⟨u, hu, he⟩ := hleft _ ht (min_le_left _ _)
  obtain ⟨w, hw, he'⟩ := hright _ ht (min_le_right _ _)
  have huw : u = w := coordinates_injective (he.trans he'.symm)
  exact Set.disjoint_left.mp hdis hu (huw.symm ▸ hw)

end Bolza.PaperSkeleton.BersDraft.CutMeshExistStrictTriangleRays
