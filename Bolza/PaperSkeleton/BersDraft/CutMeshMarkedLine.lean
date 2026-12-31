/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshTriangleBoundary
import Bolza.PaperSkeleton.BersDraft.CutTopologyMarkedEdgeIntervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshMarkedLine

open Set CutMeshTriangleBoundary CutTopologyMarkedEdgeIntervals ThinPartNativeHalfspaces
open ThinPartFermi (Plane)
open scoped UpperHalfPlane

private theorem affine_line_convex (a b d : ℝ) :
    Convex ℝ {p : Plane | a * p.1 + b * p.2 + d = 0} := by
  intro p hp q hq α β _ _ hab
  change a * p.1 + b * p.2 + d = 0 at hp
  change a * q.1 + b * q.2 + d = 0 at hq
  change a * (α • p + β • q).1 + b * (α • p + β • q).2 + d = 0
  have he : a * (α • p + β • q).1 + b * (α • p + β • q).2 + d =
      α * (a * p.1 + b * p.2 + d) + β * (a * q.1 + b * q.2 + d) := by
    rw [show α = 1 - β by linarith]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [he, hp, hq, mul_zero, mul_zero, add_zero]

private theorem affine_line_coordinate {a b : ℝ} (hn : a ≠ 0 ∨ b ≠ 0) (d : ℝ) :
    ∃ f : Plane →ᵃ[ℝ] ℝ, InjOn f {p : Plane | a * p.1 + b * p.2 + d = 0} := by
  by_cases ha : a = 0
  · have hb : b ≠ 0 := hn.resolve_left (fun h => h ha)
    refine ⟨(LinearMap.fst ℝ ℝ ℝ).toAffineMap, ?_⟩
    intro p hp q hq he
    change p.1 = q.1 at he
    change a * p.1 + b * p.2 + d = 0 at hp
    change a * q.1 + b * q.2 + d = 0 at hq
    rw [he] at hp
    have h : b * p.2 = b * q.2 := by linarith only [hp, hq]
    exact Prod.ext he (mul_left_cancel₀ hb h)
  · refine ⟨(LinearMap.snd ℝ ℝ ℝ).toAffineMap, ?_⟩
    intro p hp q hq he
    change p.2 = q.2 at he
    change a * p.1 + b * p.2 + d = 0 at hp
    change a * q.1 + b * q.2 + d = 0 at hq
    rw [he] at hp
    have h : a * p.1 = a * q.1 := by linarith only [hp, hq]
    exact Prod.ext (mul_left_cancel₀ ha h) he

private theorem marks_disjoint_coordinates {W : Set ℍ} {p q : ℍ}
    (h : Disjoint W (openSpoke p q)) :
    Disjoint (coordinates '' W) (openSegment ℝ (coordinates p) (coordinates q)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨u, hu, rfl⟩ huO
  exact Set.disjoint_left.mp h hu huO

private theorem marked_endpoint {W : Set ℍ} {p q u : ℍ}
    (hu : u ∈ W) (hgap : Disjoint W (openSpoke p q))
    (h : coordinates u ∈ segment ℝ (coordinates p) (coordinates q)) :
    u = p ∨ u = q := by
  by_contra! hn
  exact Set.disjoint_left.mp hgap hu
    (mem_openSegment_of_ne_left_right (coordinates_injective.ne (Ne.symm hn.1))
      (coordinates_injective.ne (Ne.symm hn.2)) h)

/-- Consecutive marked intervals on one actual affine line that meet in
their relative interiors have the same two endpoints, up to reversal. -/
theorem endpoints_eq_of_common_affine_line {W : Set ℍ} {p q r s w : ℍ}
    {a b d : ℝ} (hn : a ≠ 0 ∨ b ≠ 0)
    (hp : p ∈ W) (hq : q ∈ W) (hr : r ∈ W) (hs : s ∈ W)
    (hpq : p ≠ q) (hrs : r ≠ s)
    (hpL : a * (coordinates p).1 + b * (coordinates p).2 + d = 0)
    (hqL : a * (coordinates q).1 + b * (coordinates q).2 + d = 0)
    (hrL : a * (coordinates r).1 + b * (coordinates r).2 + d = 0)
    (hsL : a * (coordinates s).1 + b * (coordinates s).2 + d = 0)
    (hg₁ : Disjoint W (openSpoke p q)) (hg₂ : Disjoint W (openSpoke r s))
    (hw₁ : w ∈ openSpoke p q) (hw₂ : w ∈ openSpoke r s) :
    (p = r ∧ q = s) ∨ (p = s ∧ q = r) := by
  obtain ⟨f, hf⟩ := affine_line_coordinate hn d
  have hseg := segment_eq_of_marked_overlap (affine_line_convex a b d) hf
    ⟨mem_image_of_mem coordinates hp, hpL⟩ ⟨mem_image_of_mem coordinates hq, hqL⟩
    ⟨mem_image_of_mem coordinates hr, hrL⟩ ⟨mem_image_of_mem coordinates hs, hsL⟩
    (coordinates_injective.ne hpq) (coordinates_injective.ne hrs)
    (marks_disjoint_coordinates hg₁) (marks_disjoint_coordinates hg₂)
    (show coordinates w ∈ openSegment ℝ (coordinates p) (coordinates q) from hw₁)
    (show coordinates w ∈ openSegment ℝ (coordinates r) (coordinates s) from hw₂)
  have hp' := marked_endpoint hp hg₂ (hseg.le (left_mem_segment ℝ _ _))
  have hq' := marked_endpoint hq hg₂ (hseg.le (right_mem_segment ℝ _ _))
  rcases hp' with he | he <;> rcases hq' with he' | he'
  · exact (hpq (he.trans he'.symm)).elim
  · exact Or.inl ⟨he, he'⟩
  · exact Or.inr ⟨he, he'⟩
  · exact (hpq (he.trans he'.symm)).elim

end Bolza.PaperSkeleton.BersDraft.CutMeshMarkedLine
