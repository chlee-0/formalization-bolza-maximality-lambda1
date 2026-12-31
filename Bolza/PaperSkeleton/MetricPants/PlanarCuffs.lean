/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.PlanarCuffsAttachedFrontier
public import Bolza.PaperSkeleton.MetricPants.PlanarCuffsHulls
public import Bolza.PaperSkeleton.MetricPants.PlanarCuffsLabels
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.PlanarCuffs

open Set Topology Model Theta TauCeti
open MetricPants.ActualCollars MetricPants.ActualEnds MetricPants.EndComparison
open MetricPants.CutArcLift MetricPants.CutCollarLift MetricPants.CutClosedCollar
open MetricPants.CollarCompressionMap MetricPants.PlanarEnds
open MetricPants.PlanarCuffsChart MetricPants.PlanarCuffsReference MetricPants.PlanarCuffsAttached
open MetricPants.PlanarCuffsAttachedFrontier MetricPants.PlanarCuffsHulls MetricPants.PlanarCuffsLabels
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b}

def cuffHull (T : ∀ q : Adjacent A b, InwardLift hz q) (R : Width) (hR : R.val < A.width)
    (e : D.side b ≃ₜ interior pantsRegion) (f : Adjacent A b ≃ Fin 3) (i : Fin 3) : Set ℂ :=
  filledHull (range (cuffParam T R hR e (f.symm i)))

/-- The supplied compression of the actual cut piece has an outer Jordan
boundary and two closed Jordan holes. The index records the signed end,
and the circumference uses the native metric on that cuff. -/
structure PlanarCuffRegions (T : ∀ q : Adjacent A b, InwardLift hz q) (R : Width)
    (hR : R.val < A.width) (e : D.side b ≃ₜ interior pantsRegion)
    (f : Adjacent A b ≃ Fin 3) : Prop where
  ends_match : ∀ q, Matches (actualEnds A b) (pullback planarEnds e) q (f q) ∧
    Matches (pullback planarEnds e) (actualEnds A b) (f q) q
  jordan : ∀ i, IsJordanCurve (range (cuffParam T R hR e (f.symm i)))
  closed_hull : ∀ i, IsClosed (cuffHull T R hR e f i)
  frontier_hull : ∀ i, frontier (cuffHull T R hR e f i) = range (cuffParam T R hR e (f.symm i))
  signed_incidence : ∀ i (p : Cut A b z), cutChart T R hR e p ∈ frontier (cuffHull T R hR e f i) ↔
    p ∈ signedBoundary hz (f.symm i)
  circumference : ∀ i (s : ℝ),
    cuffParam T R hR e (f.symm i) (s : UnitAddCircle) =
      cuffParam T R hR e (f.symm i) ((s + 1 : ℝ) : UnitAddCircle) ∧
    dist (rawPoint (T (f.symm i)) 0 s) (rawPoint (T (f.symm i)) 0 (s + 1)) =
      l.val (f.symm i).val.1
  first_hole_inside : cuffHull T R hR e f 1 ⊆ interior (cuffHull T R hR e f 0)
  second_hole_inside : cuffHull T R hR e f 2 ⊆ interior (cuffHull T R hR e f 0)
  holes_disjoint : Disjoint (cuffHull T R hR e f 1) (cuffHull T R hR e f 2)
  interior_core : interior (core A b e (halfWidth R)) =
    interior (cuffHull T R hR e f 0) \ (cuffHull T R hR e f 1 ∪ cuffHull T R hR e f 2)

private theorem iUnion_three (V : Fin 3 → Set ℂ) : (⋃ i, V i) = V 0 ∪ V 1 ∪ V 2 := by
  ext p
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi
  · rintro ((h₀ | h₁) | h₂)
    · exact ⟨0, h₀⟩
    · exact ⟨1, h₁⟩
    · exact ⟨2, h₂⟩

private theorem interior_core_of_attached_tails {K : Set ℂ} {V H : Fin 3 → Set ℂ}
    (hK : K = (⋃ i, V i)ᶜ) (h₀ : H 0 = (V 0)ᶜ)
    (h₁ : H 1 = closure (V 1)) (h₂ : H 2 = closure (V 2)) :
    interior K = interior (H 0) \ (H 1 ∪ H 2) := by
  rw [hK, h₀, h₁, h₂, iUnion_three, interior_compl, interior_compl, closure_union, closure_union]
  ext p
  simp only [mem_compl_iff, mem_union, not_or, mem_sdiff, and_assoc]

private theorem hole_inside_outer {V H : Fin 3 → Set ℂ} {i : Fin 3} (hi : i ≠ 0)
    (h₀ : H 0 = (V 0)ᶜ) (hᵢ : H i = closure (V i))
    (hdisj : Pairwise (fun i j => Disjoint (closure (V i)) (closure (V j)))) :
    H i ⊆ interior (H 0) := by
  rw [h₀, interior_compl, hᵢ]
  exact fun _ hp hq => disjoint_left.mp (hdisj hi) hp hq

/-- Identify all three Jordan regions on the actual compressed core.
Both inner closures lie strictly inside the outer hull. -/
theorem exists_planarCuffRegions (T : ∀ q : Adjacent A b, InwardLift hz q) (R : Width)
    (hR : R.val < A.width) (e : D.side b ≃ₜ interior pantsRegion) :
    ∃ f : Adjacent A b ≃ Fin 3, PlanarCuffRegions T R hR e f := by
  obtain ⟨f, hf⟩ := exists_endEquiv A b e
  let V := attachedTail e (halfWidth R) f
  let C := fun i => range (cuffParam T R hR e (f.symm i))
  let H := cuffHull T R hR e f
  have hm (i : Fin 3) : Matches (pullback planarEnds e) (actualEnds A b) i (f.symm i) := by
    have h := (hf (f.symm i)).2
    rwa [f.apply_symm_apply] at h
  have hopen (i : Fin 3) : IsOpen (V i) := isOpen_attachedTail e _ f i (hm i)
  have hfront (i : Fin 3) : frontier (V i) = C i := frontier_attachedTail T R hR e f hm i
  have hJ (i : Fin 3) : IsJordanCurve (C i) := isJordanCurve_range_cuffParam T R hR e (f.symm i)
  have hdisj := pairwise_disjoint_attachedTail e (halfWidth R) f
  have h01 : (0 : Fin 3) ≠ 1 := by decide +kernel
  have h20 : (2 : Fin 3) ≠ 0 := by decide +kernel
  have h12 : (1 : Fin 3) ≠ 2 := by decide +kernel
  have h₀ : H 0 = (V 0)ᶜ := filledHull_eq_compl_of_exterior (hJ 0) (hfront 0)
    (compact_compl_attachedTail_outer e _ f (hm 0)) (hopen 1)
    ((referenceOutside_nonempty 1).mono (show referenceOutside 1 ⊆ V 1 from subset_union_right))
    (hdisj h01)
  have hinner {i : Fin 3} (hi : i ≠ 0) : H i = closure (V i) :=
    filledHull_eq_closure_of_hole (hJ i) (hfront i) (hopen i) (attachedTail_bounded_inner e _ f hi)
  have hcl : Pairwise (fun i j => Disjoint (closure (V i)) (closure (V j))) := by
    intro i j hij
    apply disjoint_closures_of_frontiers (hopen i) (hopen j) (hdisj hij)
    rw [hfront i, hfront j]
    exact pairwise_disjoint_range_cuffParam T R hR e (fun h => hij (f.symm.injective h))
  have h₁ : H 1 = closure (V 1) := hinner h01.symm
  have h₂ : H 2 = closure (V 2) := hinner h20
  refine ⟨f, ⟨hf, hJ, fun i => (hJ i).isClosed.isClosed_filledHull,
    fun i => (hJ i).frontier_filledHull, ?_, fun i s => cuffParam_native_period T R hR e (f.symm i) s,
    hole_inside_outer h01.symm h₀ h₁ hcl, hole_inside_outer h20 h₀ h₂ hcl, ?_, ?_⟩⟩
  · intro i p
    change cutChart T R hR e p ∈ frontier (filledHull (C i)) ↔ _
    rw [(hJ i).frontier_filledHull]
    exact cutChart_mem_range_cuffParam_iff T R hR e (f.symm i) p
  · change Disjoint (H 1) (H 2)
    rw [h₁, h₂]
    exact hcl h12
  · exact interior_core_of_attached_tails (core_eq_compl_iUnion_attachedTail e _ f) h₀ h₁ h₂

end Bolza.PaperSkeleton.MetricPants.PlanarCuffs
