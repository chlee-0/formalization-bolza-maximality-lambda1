/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyBoundaryContacts
import Bolza.PaperSkeleton.BersDraft.CutTopologyMarkedEdgeIntervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyBoundaryEdgeContact

open Set Topology Model Geodesics CutTopologyCuffAxes CutTopologyDirichletChambers
open CutTopologyPolygonBoundary CutTopologyBoundaryContacts CutTopologyMarkedEdgeIntervals
open ThinPartFermi (Plane)
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffAxes c} {x : ℍ}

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

/-- Two clipped frontier edges whose interiors avoid the shared marks can
meet at an interior point only if they represent the same closed edge. -/
theorem weakRegion_edge_eq_of_interior_overlap {z : ℍ} (hz : z ∈ cellWithoutCuffs c x)
    {W : Set Plane} {p q r s t : Plane} (hp : p ∈ W) (hq : q ∈ W) (hr : r ∈ W) (hs : s ∈ W)
    (hpq : p ≠ q) (hrs : r ≠ s)
    (hp' : p ∈ weakRegion A x z) (hq' : q ∈ weakRegion A x z)
    (hr' : r ∈ weakRegion A x z) (hs' : s ∈ weakRegion A x z)
    (ht : t ∈ frontier (weakRegion A x z))
    (ht₁ : t ∈ openSegment ℝ p q) (ht₂ : t ∈ openSegment ℝ r s)
    (hg₁ : Disjoint W (openSegment ℝ p q)) (hg₂ : Disjoint W (openSegment ℝ r s)) :
    segment ℝ p q = segment ℝ r s := by
  obtain ⟨a, b, d, hn, hzero, hsupport⟩ := exists_weakRegion_support hz ht
  obtain ⟨hpl, hql⟩ := endpoints_on_support (hsupport p hp') (hsupport q hq') ht₁ hzero
  obtain ⟨hrl, hsl⟩ := endpoints_on_support (hsupport r hr') (hsupport s hs') ht₂ hzero
  obtain ⟨f, hf⟩ := affine_line_coordinate hn d
  exact segment_eq_of_marked_overlap (affine_line_convex a b d) hf
    ⟨hp, hpl⟩ ⟨hq, hql⟩ ⟨hr, hrl⟩ ⟨hs, hsl⟩ hpq hrs hg₁ hg₂ ht₁ ht₂

end Bolza.PaperSkeleton.BersDraft.CutTopologyBoundaryEdgeContact
