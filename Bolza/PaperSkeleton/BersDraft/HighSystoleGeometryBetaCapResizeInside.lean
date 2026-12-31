/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalLocalCapTransport
public import Mathlib.Analysis.Complex.Basic
import all Bolza.CutMeshPlanarNormalCapDisjointTransport
import all Bolza.CutMeshPlanarNormalChordNeighborhoods
import all Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFiniteCapRounding
import Mathlib.Tactic.Choose

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaCapResizeInside

open Set Metric Topology
open CutMeshPlanarNormalLocalCapTransport
open CutMeshPlanarNormalCapDisjointTransport (image_eq_of_fixed)
open CutMeshPlanarNormalChordNeighborhoods (common_positive_radius)
open HighSystoleGeometryBetaFiniteCapRounding (disjoint_supports)

variable {ι : Type*} [Finite ι]

private theorem exists_paste_cap_resizes
    (A B S : ι → Set ℂ) (hA : ∀ i, A i ⊆ S i) (hB : ∀ i, B i ⊆ S i)
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (F : ι → ℂ ≃ₜ ℂ) (hF : ∀ i, F i '' A i = B i)
    (hfix : ∀ i x, x ∉ S i → F i x = x) :
    ∃ H : ℂ ≃ₜ ℂ, (∀ i, H '' A i = B i) ∧ ∀ x ∉ ⋃ i, S i, H x = x := by
  classical
  letI capFintype : Fintype ι := Fintype.ofFinite ι
  have hstable (i j : ι) (hij : i ≠ j) (C : Set ℂ) (hC : C ⊆ S j) : F i '' C = C :=
    image_eq_of_fixed (F i) (fun x hx => hfix i x (fun hs => disjoint_left.mp (hdis hij) hs (hC hx)))
  have hfinite (I : Finset ι) : ∃ H : ℂ ≃ₜ ℂ,
      (∀ i, H '' A i = if i ∈ I then B i else A i) ∧ ∀ x ∉ ⋃ i, S i, H x = x := by
    induction I using Finset.induction_on with
    | empty => exact ⟨Homeomorph.refl _, fun i => by simp, fun _ _ => rfl⟩
    | @insert j I hj ih =>
      obtain ⟨H, hH, hHfix⟩ := ih
      refine ⟨H.trans (F j), fun i => ?_, fun x hx => ?_⟩
      · change (F j ∘ H) '' A i = _
        rw [image_comp, hH]
        by_cases he : i = j
        · subst i
          rw [if_neg hj, if_pos (Finset.mem_insert_self _ _), hF]
        · by_cases hi : i ∈ I
          · rw [if_pos hi, if_pos (Finset.mem_insert_of_mem hi)]
            exact hstable j i (fun hji => he hji.symm) (B i) (hB i)
          · have hn : i ∉ insert j I := fun h => (Finset.mem_insert.mp h).elim he hi
            rw [if_neg hi, if_neg hn]
            exact hstable j i (fun hji => he hji.symm) (A i) (hA i)
      · change F j (H x) = x
        rw [hHfix x hx]
        exact hfix j x (fun h => hx (mem_iUnion.mpr ⟨j, h⟩))
  obtain ⟨H, hH, hf⟩ := hfinite Finset.univ
  exact ⟨H, fun i => by simpa only [Finset.mem_univ, if_true] using hH i, hf⟩

/-- Shrink caps in a fixed open region, with the homeomorphism equal
to the identity on its exterior. -/
theorem exists_resize_caps_inside {U : Set ℂ} (ho : IsOpen U)
    (A : ι → Set ℂ) (c : ι → ℂ) (r : ι → ℝ)
    (hc : ∀ i, IsCompact (A i)) (hv : ∀ i, Convex ℝ (A i))
    (hi : ∀ i, c i ∈ interior (A i)) (hd : Pairwise fun i j => Disjoint (A i) (A j))
    (hU : ∀ i, A i ⊆ U) (hr : ∀ i, 0 < r i)
    (hsmall : ∀ i, closedBall (c i) (r i) ⊆ A i) :
    ∃ H : ℂ ≃ₜ ℂ, (∀ i, H '' A i = closedBall (c i) (r i)) ∧ ∀ x ∉ U, H x = x := by
  classical
  obtain ⟨a, ha, hd'⟩ := disjoint_supports A hc hd
  choose ρ hρ hρU using fun i => (hc i).exists_cthickening_subset_open ho (hU i)
  obtain ⟨b, hb, _, hbr⟩ := common_positive_radius ρ hρ
  let ε := min a b
  let S (i : ι) := cthickening ε (A i)
  let B (i : ι) := closedBall (c i) (r i)
  have hε : 0 < ε := lt_min ha hb
  have hS (i : ι) : A i ⊆ interior (S i) :=
    (self_subset_thickening hε _).trans
      (interior_maximal (thickening_subset_cthickening ε _) isOpen_thickening)
  have hSU (i : ι) : S i ⊆ U :=
    (cthickening_mono ((min_le_right a b).trans (hbr i).le) _).trans (hρU i)
  have hSD : Pairwise fun i j => Disjoint (S i) (S j) :=
    fun i j hij => (hd' hij).mono (cthickening_mono (min_le_left a b) _)
      (cthickening_mono (min_le_left a b) _)
  have hlocal (i : ι) : ∃ H : ℂ ≃ₜ ℂ, H '' A i = B i ∧ ∀ x ∉ S i, H x = x := by
    have hSc : IsCompact (S i) :=
      isCompact_of_isClosed_isBounded isClosed_cthickening (hc i).isBounded.cthickening
    have hbI : c i ∈ interior (B i) :=
      (interior_maximal ball_subset_closedBall isOpen_ball) (mem_ball_self (hr i))
    obtain ⟨H, hH, hf⟩ := exists_supported_cap_transport (hc i) (isCompact_closedBall _ _) hSc
      (hv i) (convex_closedBall _ _) ((hv i).cthickening ε) (hi i) hbI (hS i) ((hsmall i).trans (hS i))
    exact ⟨H, hH, fun x hx => hf x (fun h => hx (interior_subset h))⟩
  choose F hF hfix using hlocal
  obtain ⟨H, hH, hh⟩ := exists_paste_cap_resizes A B S (fun i => (hS i).trans interior_subset)
    (fun i => (hsmall i).trans ((hS i).trans interior_subset)) hSD F hF hfix
  exact ⟨H, hH, fun x hx => hh x (fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    exact hx (hSU i hi))⟩

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaCapResizeInside
