/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import TauCeti.Analysis.Complex.Conformal.PrimeEnd.Crosscut.Decomposition
public import TauCeti.Analysis.Normed.Module.FilledHull
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.Straightening.AnnulusCrosscutOrder

open Metric Set TauCeti
open scoped Topology

private theorem filledHull_idem_jordan {J : Set ℂ} (hJ : IsJordanCurve J) :
    filledHull (filledHull J) = filledHull J := by
  have hb := hJ.isCompact.isBounded
  have hconn := (isConnected_compl_filledHull
    (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) hb).isPreconnected
  apply filledHull_eq_self hconn
  intro h
  exact NormedSpace.unbounded_univ ℂ ℂ (by
    simpa using (isBounded_filledHull.mpr hb).union h)

private theorem filledHull_mono_jordan {J K : Set ℂ} (hK : IsJordanCurve K)
    (h : J ⊆ filledHull K) : filledHull J ⊆ filledHull K :=
  (filledHull_mono h).trans_eq (filledHull_idem_jordan hK)

private theorem range_subset_closed_of_interior {x y : ℂ} {b : Path x y} {D : Set ℂ}
    (hD : IsClosed D) (h : b '' Ioo (0 : unitInterval) 1 ⊆ D) : range b ⊆ D := by
  have hparam : closure (Ioo (0 : unitInterval) 1) = univ := by
    rw [closure_Ioo zero_ne_one]
    exact Icc_bot_top
  rw [← image_univ, ← hparam]
  exact (image_closure_subset_closure_image b.continuous).trans (closure_minimal h hD)

private theorem crosscut_range_side {x y : ℂ} {a b : Path x y}
    (hb : b.IsCrosscut (ball (0 : ℂ) 1))
    {A B : Set ℂ} (hA : IsClosed A) (hB : IsClosed B)
    (hcover : A ∪ B = closedBall 0 1) (hinter : A ∩ B = range a)
    (hd : Disjoint (range a ∩ ball (0 : ℂ) 1) (range b ∩ ball (0 : ℂ) 1)) :
    range b ⊆ A ∨ range b ⊆ B := by
  have hBcover : range b ∩ ball (0 : ℂ) 1 ⊆ A ∪ B := by
    rw [hcover]
    exact inter_subset_right.trans ball_subset_closedBall
  have hne : (range b ∩ ball (0 : ℂ) 1) ∩ (A ∩ B) = ∅ := by
    rw [hinter]
    exact eq_empty_of_forall_notMem fun _ hz =>
      Set.disjoint_left.mp hd ⟨hz.2, hz.1.2⟩ hz.1
  have hs := isPreconnected_iff_subset_of_disjoint_closed.mp
    hb.isConnected_range_inter.isPreconnected A B hA hB hBcover hne
  rw [hb.range_inter_eq_image_Ioo isOpen_ball] at hs
  exact hs.imp (range_subset_closed_of_interior hA) (range_subset_closed_of_interior hB)

private theorem different_hulls {x y : ℂ} {a b α : Path x y}
    (ha : a.IsCrosscut (ball (0 : ℂ) 1)) (hα : range α ⊆ sphere 0 1)
    (hJa : IsJordanCurve (range a ∪ range α)) (hJb : IsJordanCurve (range b ∪ range α))
    (hd : Disjoint (range a ∩ ball (0 : ℂ) 1) (range b ∩ ball (0 : ℂ) 1)) :
    filledHull (range a ∪ range α) ≠ filledHull (range b ∪ range α) := by
  intro he
  have hj : range a ∪ range α = range b ∪ range α := by
    rw [← hJa.frontier_filledHull, ← hJb.frontier_filledHull, he]
  let t : unitInterval := ⟨1 / 2, by norm_num⟩
  have ht : t ∈ Ioo (0 : unitInterval) 1 := by
    change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
    norm_num
  have har : a t ∈ range a := mem_range_self t
  have hab : a t ∈ ball (0 : ℂ) 1 := ha.mapsTo_interior ht
  have h : a t ∈ range b ∪ range α := hj ▸ Or.inl har
  rcases h with h | h
  · exact Set.disjoint_left.mp hd ⟨har, hab⟩ ⟨h, hab⟩
  · exact (not_lt_of_ge ((mem_sphere_zero_iff_norm.mp (hα h)).ge)) (mem_ball_zero_iff.mp hab)

private theorem hulls_eq_of_two_inclusions {x y : ℂ} {a b α : Path x y}
    (hJa : IsJordanCurve (range a ∪ range α)) (hJb : IsJordanCurve (range b ∪ range α))
    (hab : range a ⊆ filledHull (range b ∪ range α))
    (hba : range b ⊆ filledHull (range a ∪ range α)) :
    filledHull (range a ∪ range α) = filledHull (range b ∪ range α) := by
  apply Set.Subset.antisymm
  · exact filledHull_mono_jordan hJb (union_subset hab (subset_union_right.trans subset_filledHull))
  · exact filledHull_mono_jordan hJa (union_subset hba (subset_union_right.trans subset_filledHull))

/-- Two crosscuts with common endpoints and disjoint open traces give strictly
nested filled hulls when joined to the same boundary arc. -/
theorem strict_nesting {x y : ℂ} (a b α β : Path x y)
    (ha : a.IsCrosscut (ball (0 : ℂ) 1)) (hb : b.IsCrosscut (ball (0 : ℂ) 1))
    (hiα : Function.Injective α) (hiβ : Function.Injective β)
    (hα : range α ⊆ sphere 0 1) (hβ : range β ⊆ sphere 0 1)
    (hends : range α ∩ range β = {x, y})
    (hd : Disjoint (range a ∩ ball (0 : ℂ) 1) (range b ∩ ball (0 : ℂ) 1)) :
    filledHull (range a ∪ range α) ⊂ filledHull (range b ∪ range α) ∨
      filledHull (range b ∪ range α) ⊂ filledHull (range a ∪ range α) := by
  have Jaα := ha.isJordanCurve_range_union_range_of_subset_sphere hiα hα
  have Jaβ := ha.isJordanCurve_range_union_range_of_subset_sphere hiβ hβ
  have Jbα := hb.isJordanCurve_range_union_range_of_subset_sphere hiα hα
  have Jbβ := hb.isJordanCurve_range_union_range_of_subset_sphere hiβ hβ
  have ac := ha.filledHull_union_filledHull_eq_closedBall hiα hiβ hα hβ hends
  have ai := ha.filledHull_inter_filledHull_eq_range_of_subset_sphere hiα hiβ hα hβ hends
  have bc := hb.filledHull_union_filledHull_eq_closedBall hiα hiβ hα hβ hends
  have bi := hb.filledHull_inter_filledHull_eq_range_of_subset_sphere hiα hiβ hα hβ hends
  have an := different_hulls ha hα Jaα Jbα hd
  rcases crosscut_range_side hb Jaα.isCompact.isClosed.isClosed_filledHull
      Jaβ.isCompact.isClosed.isClosed_filledHull ac ai hd with hba | hba
  · exact Or.inr (ssubset_of_ne_of_subset an.symm (filledHull_mono_jordan Jaα
      (union_subset hba (subset_union_right.trans subset_filledHull))))
  · rcases crosscut_range_side ha Jbα.isCompact.isClosed.isClosed_filledHull
        Jbβ.isCompact.isClosed.isClosed_filledHull bc bi hd.symm with hab | hab
    · exact Or.inl (ssubset_of_ne_of_subset an (filledHull_mono_jordan Jbα
        (union_subset hab (subset_union_right.trans subset_filledHull))))
    · have he := hulls_eq_of_two_inclusions Jaβ Jbβ hab hba
      exact (different_hulls ha hβ Jaβ Jbβ hd he).elim

end Bolza.PaperSkeleton.Straightening.AnnulusCrosscutOrder
