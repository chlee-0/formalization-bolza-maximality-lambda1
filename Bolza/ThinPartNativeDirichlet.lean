/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartCurvatureIntegral

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartNativeDirichlet
open Topology Set Metric
open scoped UpperHalfPlane
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartNativeMinimum

/-- The actual closed nearest-orbit region in the hyperbolic plane. -/
def cell (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) : Set ℍ :=
  {z | ∀ g : Γ, dist z x ≤ dist z ((g : ℍ ≃ᵢ ℍ) x)}

/-- Only actual orbit points within twice a cell radius can meet a boundary bisector. -/
def neighbors (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (R : ℝ) : Set Γ :=
  {g | dist x ((g : ℍ ≃ᵢ ℍ) x) ≤ 2*R}

theorem cell_closed (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) : IsClosed (cell Γ x) := by
  have he : cell Γ x = ⋂ g : Γ, {z | dist z x ≤ dist z ((g : ℍ ≃ᵢ ℍ) x)} := by
    ext z
    simp [cell]
  rw [he]
  exact isClosed_iInter (fun _ => isClosed_le (continuous_id.dist continuous_const)
    (continuous_id.dist continuous_const))

theorem center_mem (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) : x ∈ cell Γ x := by
  intro g
  simpa only [dist_self] using dist_nonneg (x := x) (y := (g : ℍ ≃ᵢ ℍ) x)

/-- Local disjointness and finite bounded orbits give a nearest actual orbit point. -/
theorem closest_orbit (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x z : ℍ) :
    ∃ g : Γ, ∀ k : Γ, dist z ((g : ℍ ≃ᵢ ℍ) x) ≤ dist z ((k : ℍ ≃ᵢ ℍ) x) := by
  let S := {g : Γ | dist x ((g : ℍ ≃ᵢ ℍ) x) ≤ 2*dist z x}
  have h1 : (1 : Γ) ∈ S := by
    simp only [S,mem_setOf_eq,OneMemClass.coe_one,IsometryEquiv.coe_one,id_eq,dist_self]
    positivity
  obtain ⟨g,hg,hmin⟩ := Set.exists_min_image S (fun g : Γ => dist z ((g : ℍ ≃ᵢ ℍ) x))
    (orbit_finite Γ h x (2*dist z x)) ⟨1,h1⟩
  refine ⟨g,fun k => ?_⟩
  by_cases hk : k ∈ S
  · exact hmin k hk
  · have hfar : 2*dist z x < dist x ((k : ℍ ≃ᵢ ℍ) x) := lt_of_not_ge hk
    have hbase := hmin 1 h1
    simp only [OneMemClass.coe_one,IsometryEquiv.coe_one,id_eq] at hbase
    have ht := dist_triangle x z ((k : ℍ ≃ᵢ ℍ) x)
    rw [dist_comm x z] at ht
    linarith

/-- Actual translates of the closed cell cover every upstairs point, including cell boundaries. -/
theorem translates_cover (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x z : ℍ) :
    ∃ (g : Γ) (q : ℍ), q ∈ cell Γ x ∧ (g : ℍ ≃ᵢ ℍ) q = z := by
  obtain ⟨g,hmin⟩ := closest_orbit Γ h x z
  let q := (g : ℍ ≃ᵢ ℍ).symm z
  refine ⟨g,q,?_,(g : ℍ ≃ᵢ ℍ).apply_symm_apply z⟩
  intro k
  have he (u : ℍ) : dist q u = dist z ((g : ℍ ≃ᵢ ℍ) u) := by
    have hh := (g : ℍ ≃ᵢ ℍ).dist_eq q u
    rw [show (g : ℍ ≃ᵢ ℍ) q = z from (g : ℍ ≃ᵢ ℍ).apply_symm_apply z] at hh
    exact hh.symm
  rw [he x,he ((k : ℍ ≃ᵢ ℍ) x)]
  exact hmin (g*k)

/-- Orbit separation supplies a genuine open neighborhood of the center inside the actual cell. -/
theorem contains_ball (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x : ℍ) :
    ∃ r>0, ball x r ⊆ cell Γ x := by
  obtain ⟨r,hr,hsep⟩ := orbit_separation Γ h x
  refine ⟨r/2,half_pos hr,?_⟩
  intro z hz g
  by_cases hg : g=1
  · subst g
    simp
  · have hs := hsep 1 g (Ne.symm hg)
    simp only [OneMemClass.coe_one,IsometryEquiv.coe_one,id_eq] at hs
    have ht := dist_triangle x z ((g : ℍ ≃ᵢ ℍ) x)
    rw [dist_comm x z] at ht
    have hz' : dist z x < r/2 := hz
    linarith

/-- A compact orbit cover bounds the entire literal cell in a finite hyperbolic ball. -/
theorem cell_bound (Γ : Subgroup (ℍ ≃ᵢ ℍ)) [CompactSpace (Ambient Γ)] (x : ℍ) :
    ∃ R>0, cell Γ x ⊆ closedBall x R := by
  obtain ⟨K,hK,hcover⟩ := ThinPartCompactDisplacement.compact_orbits_exist Γ
  obtain ⟨R,hR,hKR⟩ := hK.isBounded.subset_closedBall_lt 0 x
  refine ⟨R,hR,?_⟩
  intro z hz
  obtain ⟨g,u,hu,hgu⟩ := hcover z
  have hd := hz g
  have he : dist z ((g : ℍ ≃ᵢ ℍ) x) = dist u x := by
    rw [← hgu]
    exact (g : ℍ ≃ᵢ ℍ).dist_eq u x
  have huR : dist u x ≤ R := hKR hu
  change dist z x ≤ R
  rw [he] at hd
  exact hd.trans huR

/-- This is an actual compact geometric region, with no supplied fundamental-domain predicate. -/
theorem cell_compact (Γ : Subgroup (ℍ ≃ᵢ ℍ)) [CompactSpace (Ambient Γ)] (x : ℍ) :
    IsCompact (cell Γ x) := by
  obtain ⟨R,_,hR⟩ := cell_bound Γ x
  exact (isCompact_closedBall x R).of_isClosed_subset (cell_closed Γ x) hR

theorem neighbors_finite (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x : ℍ) (R : ℝ) :
    (neighbors Γ x R).Finite := orbit_finite Γ h x (2*R)

/-- On a known containing ball, the infinite cell inequalities reduce to the finite nearby orbit set.
The ball is retained explicitly; this does not claim a geodesic polygon theorem. -/
theorem finite_constraints (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (R : ℝ)
    (hR : cell Γ x ⊆ closedBall x R) :
    cell Γ x = closedBall x R ∩
      {z | ∀ g ∈ neighbors Γ x R, dist z x ≤ dist z ((g : ℍ ≃ᵢ ℍ) x)} := by
  ext z
  constructor
  · intro hz
    exact ⟨hR hz,fun g _ => hz g⟩
  · rintro ⟨hz,hzS⟩ g
    by_cases hg : g ∈ neighbors Γ x R
    · exact hzS g hg
    · have hfar : 2*R < dist x ((g : ℍ ≃ᵢ ℍ) x) := lt_of_not_ge hg
      have hzR : dist z x ≤ R := hz
      have ht := dist_triangle x z ((g : ℍ ≃ᵢ ℍ) x)
      rw [dist_comm x z] at ht
      linarith

/-- Every actual boundary bisector meeting the bounded cell comes from a nearby native element. -/
theorem active_subset_neighbors (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x : ℍ) (R : ℝ)
    (hR : cell Γ x ⊆ closedBall x R) :
    {g : Γ | ∃ z ∈ cell Γ x, dist z x = dist z ((g : ℍ ≃ᵢ ℍ) x)} ⊆ neighbors Γ x R := by
  rintro g ⟨z,hz,he⟩
  have hzR : dist z x ≤ R := hR hz
  have ht := dist_triangle x z ((g : ℍ ≃ᵢ ℍ) x)
  rw [dist_comm x z,← he] at ht
  change dist x ((g : ℍ ≃ᵢ ℍ) x) ≤ 2*R
  linarith

/-- Compact quotient geometry and local disjointness give finitely many actual active side candidates. -/
theorem active_finite (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    {g : Γ | ∃ z ∈ cell Γ x, dist z x = dist z ((g : ℍ ≃ᵢ ℍ) x)}.Finite := by
  obtain ⟨R,_,hR⟩ := cell_bound Γ x
  exact (neighbors_finite Γ h x R).subset (active_subset_neighbors Γ x R hR)

/-- The genuine noncompact cylinder supplies a real cell with interior and full translate coverage. -/
theorem cyclic_cell_instance :
    ∃ r>0, ball UpperHalfPlane.I r ⊆ cell (periodGroup 1) UpperHalfPlane.I ∧
      ∀ z : ℍ, ∃ (g : periodGroup 1) (q : ℍ),
        q ∈ cell (periodGroup 1) UpperHalfPlane.I ∧ (g : ℍ ≃ᵢ ℍ) q = z := by
  obtain ⟨r,hr,hb⟩ := contains_ball (periodGroup 1) (cyclic_localDisjoint 1) UpperHalfPlane.I
  exact ⟨r,hr,hb,translates_cover (periodGroup 1) (cyclic_localDisjoint 1) UpperHalfPlane.I⟩

end Bolza.ThinPartNativeDirichlet
