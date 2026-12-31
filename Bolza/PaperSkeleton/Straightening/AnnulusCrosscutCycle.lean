/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Straightening.AnnulusBoundaryArc
public import Bolza.PaperSkeleton.Straightening.AnnulusCrosscutOrder
public import Bolza.PaperSkeleton.Straightening.AnnulusHullTransport
public import Mathlib.Order.Iterate

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.Straightening.AnnulusCrosscutCycle

open Function Set Metric TauCeti
open AnnulusDiskDilation AnnulusBoundaryArc AnnulusCrosscutOrder AnnulusHullTransport

private theorem no_strict_image_cycle {Y : Type*} (f : Y → Y) (D : Set Y)
    {n : ℕ} (hn : 0 < n) (h : (f^[n]) '' D = D) :
    ¬ (D ⊂ f '' D ∨ f '' D ⊂ D) := by
  have hm : Monotone (Set.image f) := fun _ _ ht => image_mono ht
  have he : ((Set.image f)^[n]) D = D := by
    rw [← Set.image_iterate_eq]
    exact h
  intro hs
  rcases hs with hs | hs
  · have hmon := hm.monotone_iterate_of_le_map hs.le (show 1 ≤ n by omega)
    change ((Set.image f)^[1]) D ⊆ ((Set.image f)^[n]) D at hmon
    rw [iterate_one, he] at hmon
    exact hs.not_ge hmon
  · have hmon := hm.antitone_iterate_of_map_le hs.le (show 1 ≤ n by omega)
    change ((Set.image f)^[n]) D ⊆ ((Set.image f)^[1]) D at hmon
    rw [iterate_one, he] at hmon
    exact hs.not_ge hmon

/-- A real disk shift cannot send a crosscut to one with disjoint open
trace and carry it back after a positive number of iterations. -/
theorem no_crosscut_cycle {r : ℝ} (hr : |r| < 1) (a b : Path (-1 : ℂ) 1)
    (ha : a.IsCrosscut (ball (0 : ℂ) 1)) (hb : b.IsCrosscut (ball (0 : ℂ) 1))
    (himage : diskShift r '' range a = range b) {n : ℕ} (hn : 0 < n)
    (hreturn : ((diskShift r)^[n]) '' range a = range a)
    (hd : Disjoint (range a ∩ ball (0 : ℂ) 1) (range b ∩ ball (0 : ℂ) 1)) : False := by
  obtain ⟨α, β, hiα, hiβ, hcov, hend, _, _, _, _⟩ :=
    ha.exists_filledHull_union_filledHull_eq_closedBall
  have hα : range α ⊆ sphere (0 : ℂ) 1 := by rw [← hcov]; exact subset_union_left
  have hβ : range β ⊆ sphere (0 : ℂ) 1 := by rw [← hcov]; exact subset_union_right
  let f := diskShift r
  have hf := diskShift_bijOn hr
  have hfc := diskShift_continuousOn hr
  have hfα : f '' range α = range α := diskShift_image_boundary_arc hr α β hcov hend
  have hstep := image_hull a b α β ha hb hiα hiβ hα hβ hend
    f hfc hf.injOn hf.image_eq himage hfα
  have hαn : (f^[n]) '' range α = range α := by
    rw [Set.image_iterate_eq]
    exact iterate_fixed hfα n
  have hfn := hf.iterate n
  have hcycle := image_hull a a α β ha ha hiα hiβ hα hβ hend
    (f^[n]) (hfc.iterate hf.mapsTo n) hfn.injOn hfn.image_eq hreturn hαn
  have hs := strict_nesting a b α β ha hb hiα hiβ hα hβ hend hd
  rw [← hstep] at hs
  exact no_strict_image_cycle f _ hn hcycle hs

end Bolza.PaperSkeleton.Straightening.AnnulusCrosscutCycle
