/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientBridgePolar
public import Mathlib.Topology.Path
public import Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain
import Bolza.G4AmbientBridgeLoopCircle
import Bolza.PeakTraceLemmasPlanarReturn
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.Convex

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientBridgeNestedRims

open Set Metric TauCeti Topology
open Bolza.G4AmbientBridgePolar
open Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain (inside inside_open)
open Bolza.PeakTraceLemmasPlanarReturn (null_of_filledDisk)

private theorem jordan_image {z : ℝ × UnitAddCircle} (Q : Path z z)
    (hq : InjOn Q {t : unitInterval | (t : ℝ) < 1})
    (E : (ℝ × UnitAddCircle) ≃ₜ PuncturedPlane) :
    IsJordanCurve ((Subtype.val ∘ E) '' range Q) := by
  obtain ⟨f, hf, hr⟩ := G4AmbientBridgeLoopCircle.exists_circle_of_loop Q hq
  rw [← hr, ← range_comp]
  exact (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).isJordanCurve_range
    ((continuous_subtypeVal.comp E.continuous).comp f.continuous)
    (Subtype.val_injective.comp (E.injective.comp hf))

private theorem origin_inside {z : ℝ × UnitAddCircle} (Q : Path z z)
    (he : ¬ Q.Homotopic (Path.refl z)) (E : (ℝ × UnitAddCircle) ≃ₜ PuncturedPlane)
    (hJ : IsJordanCurve ((Subtype.val ∘ E) '' range Q)) :
    (0 : ℂ) ∈ inside ((Subtype.val ∘ E) '' range Q) := by
  let f : C(PuncturedPlane, ℝ × UnitAddCircle) := ⟨E.symm, E.symm.continuous⟩
  let L := Q.map (continuous_subtypeVal.comp E.continuous)
  let J := (Subtype.val ∘ E) '' range Q
  have hL : range L = J := by
    change range (Q.map (continuous_subtypeVal.comp E.continuous)) = _
    rw [Path.map_coe, range_comp]
  refine ⟨?_, ?_⟩
  · by_contra hz
    have hsub : filledHull J ⊆ ({0} : Set ℂ)ᶜ := by
      intro w hw h
      exact hz ((mem_singleton_iff.mp h) ▸ hw)
    apply he
    have hLsub : range L ⊆ filledHull J := by
      rw [hL]
      exact subset_filledHull
    exact null_of_filledDisk hJ hsub f L hLsub Q (fun t => by
      change E.symm (E (Q t)) = Q t
      exact E.symm_apply_apply (Q t))
  · rintro ⟨_, ⟨t, rfl⟩, ht⟩
    have h : (E (Q t)).val ∉ ({0} : Set ℂ) := (E (Q t)).property
    exact h (mem_singleton_iff.mpr ht)

private theorem outside_side {z : ℝ × UnitAddCircle} (Q : Path z z)
    (hd : Disjoint (range Q) ({0} ×ˢ (univ : Set UnitAddCircle))) :
    (∀ t, 0 < (Q t).1) ∨ (∀ t, (Q t).1 < 0) := by
  let S := range (Prod.fst ∘ Q)
  have hc : IsPreconnected S := (isConnected_range (continuous_fst.comp Q.continuous)).isPreconnected
  have hs : S ⊆ Ioi (0 : ℝ) ∪ Iio (0 : ℝ) := by
    rintro _ ⟨t, rfl⟩
    have hn : (Q t).1 ≠ 0 := fun h =>
      disjoint_left.mp hd (mem_range_self t) ⟨h, mem_univ _⟩
    rcases lt_or_gt_of_ne hn with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hdis : Disjoint (Ioi (0 : ℝ)) (Iio (0 : ℝ)) :=
    disjoint_left.mpr fun _ hx hy => (lt_asymm hx hy)
  rcases hc.subset_or_subset isOpen_Ioi isOpen_Iio hdis hs with h | h
  · exact Or.inl (fun t => h (mem_range_self t))
  · exact Or.inr (fun t => h (mem_range_self t))

private theorem round_disk_inside {J : Set ℂ} (hJ : IsJordanCurve J)
    (h₀ : 0 ∈ inside J) (hlarge : ∀ w ∈ J, 1 < ‖w‖) :
    closedBall (0 : ℂ) 1 ⊆ inside J := by
  let D := closedBall (0 : ℂ) 1
  have hf : IsClosed (filledHull J) := hJ.isClosed.isClosed_filledHull
  have hcover : D ⊆ inside J ∪ (filledHull J)ᶜ := by
    intro w hw
    by_cases h : w ∈ filledHull J
    · exact Or.inl ⟨h, fun hw' => (hlarge _ hw').not_ge (mem_closedBall_zero_iff.mp hw)⟩
    · exact Or.inr h
  have hd : Disjoint (inside J) (filledHull J)ᶜ := disjoint_compl_right.mono_left sdiff_subset
  have hc : IsPreconnected D := (convex_closedBall _ _).isPreconnected
  rcases hc.subset_or_subset (inside_open hJ) hf.isOpen_compl hd hcover with h | h
  · exact h
  · exact (h (mem_closedBall_self zero_le_one) h₀.1).elim

/-- The lifted essential loop and the cylinder core develop to nested
Jordan rims, with the core the round unit circle and the actual lift outside it. -/
theorem exists_nested_planar_rims {z : ℝ × UnitAddCircle} (Q : Path z z)
    (hq : InjOn Q {t : unitInterval | (t : ℝ) < 1})
    (he : ¬ Q.Homotopic (Path.refl z))
    (hd : Disjoint (range Q) ({0} ×ˢ (univ : Set UnitAddCircle))) :
    ∃ E : (ℝ × UnitAddCircle) ≃ₜ PuncturedPlane,
      let J := (Subtype.val ∘ E) '' range Q
      IsJordanCurve J ∧ closedBall (0 : ℂ) 1 ⊆ inside J ∧
        (Subtype.val ∘ E) '' ({0} ×ˢ (univ : Set UnitAddCircle)) = sphere (0 : ℂ) 1 := by
  have finish (E : (ℝ × UnitAddCircle) ≃ₜ PuncturedPlane)
      (hbig : ∀ t, 1 < ‖(E (Q t)).val‖)
      (hcore : (Subtype.val ∘ E) '' ({0} ×ˢ (univ : Set UnitAddCircle)) = sphere (0 : ℂ) 1) :
      IsJordanCurve ((Subtype.val ∘ E) '' range Q) ∧
        closedBall (0 : ℂ) 1 ⊆ inside ((Subtype.val ∘ E) '' range Q) ∧
        (Subtype.val ∘ E) '' ({0} ×ˢ (univ : Set UnitAddCircle)) = sphere (0 : ℂ) 1 := by
    have hJ := jordan_image Q hq E
    refine ⟨hJ, round_disk_inside hJ (origin_inside Q he E hJ) ?_, hcore⟩
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    exact hbig t
  rcases outside_side Q hd with h | h
  · exact ⟨polar, finish polar (fun t => by rw [polar_norm]; exact Real.one_lt_exp_iff.mpr (h t))
      polar_core⟩
  · let R := (Homeomorph.neg ℝ).prodCongr (Homeomorph.refl UnitAddCircle)
    let E := R.trans polar
    have hR : R '' ({0} ×ˢ (univ : Set UnitAddCircle)) = {0} ×ˢ (univ : Set UnitAddCircle) := by
      apply Subset.antisymm
      · rintro _ ⟨⟨r, θ⟩, hr, rfl⟩
        exact ⟨show -r = 0 by rw [show r = 0 from hr.1, neg_zero], mem_univ _⟩
      · rintro ⟨r, θ⟩ hr
        have hr₀ : r = 0 := hr.1
        subst r
        exact ⟨(0, θ), ⟨rfl, mem_univ _⟩, Prod.ext neg_zero rfl⟩
    refine ⟨E, finish E (fun t => ?_) ?_⟩
    · change 1 < ‖(polar (R (Q t))).val‖
      rw [polar_norm]
      exact Real.one_lt_exp_iff.mpr (neg_pos.mpr (h t))
    · let B : Set (ℝ × UnitAddCircle) := {0} ×ˢ univ
      change ((Subtype.val ∘ polar) ∘ R) '' B = _
      calc
        _ = (Subtype.val ∘ polar) '' (R '' B) :=
          (image_image (Subtype.val ∘ polar) (⇑R) B).symm
        _ = (Subtype.val ∘ polar) '' B :=
          congrArg (fun S => (Subtype.val ∘ polar) '' S) hR
        _ = _ := polar_core

end Bolza.G4AmbientBridgeNestedRims
