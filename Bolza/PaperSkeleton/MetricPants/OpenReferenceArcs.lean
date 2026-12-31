/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.PlanarReferenceArcs
public import Bolza.PaperSkeleton.MetricPants.CutCollarTails

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.OpenReferenceArcs

open Set Topology Model Theta
open MetricPants.ActualCollars MetricPants.ActualEnds MetricPants.EndComparison
open MetricPants.CutArcLift MetricPants.CutSideHomeomorph MetricPants.LiftedSides
open MetricPants.CutCollarLift MetricPants.CutClosedCollar MetricPants.CutCollarTails
open MetricPants.PlanarEnds MetricPants.PlanarReferenceArcs
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}

/-- The three disjoint open arcs of the reference pant approach the
prescribed signed collars in the actual cut. No extension of the
open-side homeomorphism to boundary circles is required. -/
theorem exists_open_reference_arcs (A : Collars D) (b : Bool) (z : ℍ)
    (hz : X.val.projection z ∈ D.side b) {R : ℝ} (hR : R < A.width) :
    ∃ (q : Fin 3 ≃ Adjacent A b) (T : ∀ i, InwardLift hz (q i))
      (γ : Fin 3 → C(OpenUnit, cutInterior X.val (piece X.val (D.side b) z))),
      (∀ i, Function.Injective (γ i)) ∧
      (Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) ∧
      ∀ (δ : Width), δ.val ≤ R → ∀ i : Fin 3,
        (∃ ε > 0, ∀ t : OpenUnit, t.val < ε →
          ∃ u : Icc (0 : ℝ) R × UnitAddCircle,
            0 < u.1.val ∧ u.1.val < δ.val ∧ closedCollar (T i) hR u = (γ i t).val) ∧
        (∃ ε > 0, ∀ t : OpenUnit, 1 - ε < t.val →
          ∃ u : Icc (0 : ℝ) R × UnitAddCircle,
            0 < u.1.val ∧ u.1.val < δ.val ∧ closedCollar (T (i + 1)) hR u = (γ i t).val) := by
  obtain ⟨e⟩ := D.pants b
  obtain ⟨q, hq⟩ := ends_equiv (pullback planarEnds e) (actualEnds A b)
  let T (i : Fin 3) := Classical.choice (inwardLift_exists hz (q i))
  let S := sideHomeomorph X.val hz (D.openSide b) (D.connectedSide b)
  let γ (i : Fin 3) : C(OpenUnit, cutInterior X.val (piece X.val (D.side b) z)) :=
    ⟨fun t => S.symm (e.symm (planarArc i t)),
      S.symm.continuous.comp (e.symm.continuous.comp (planarArc i).continuous)⟩
  refine ⟨q, T, γ, fun i => S.symm.injective.comp (e.symm.injective.comp (planarArc_injective i)), ?_, ?_⟩
  · intro i j hij
    apply disjoint_left.mpr
    rintro p ⟨s, hs⟩ ⟨t, ht⟩
    have he : planarArc i s = planarArc j t := e.symm.injective (S.symm.injective (hs.trans ht.symm))
    exact disjoint_left.mp (planarArc_pairwise_disjoint hij) (mem_range_self s) ⟨t, he.symm⟩
  · intro δ hδ i
    obtain ⟨r, hr⟩ := (hq i).1 δ
    obtain ⟨r', hr'⟩ := (hq (i + 1)).1 δ
    have ht (t : OpenUnit) : S (γ i t) = e.symm (planarArc i t) := S.apply_symm_apply _
    obtain ⟨ε, hε, hs⟩ := planarArc_near_start i r
    obtain ⟨ε', hε', hf⟩ := planarArc_near_end i r'
    refine ⟨⟨ε, hε, fun t ht₀ => ?_⟩, ⟨ε', hε', fun t ht₁ => ?_⟩⟩
    · apply actualTail_into_closedCollar (T i) hR δ hδ (γ i t)
      change S (γ i t) ∈ actualTail A b δ (q i)
      rw [ht]
      apply hr
      change e (e.symm (planarArc i t)) ∈ planarTail r i
      rw [e.apply_symm_apply]
      exact hs t ht₀
    · apply actualTail_into_closedCollar (T (i + 1)) hR δ hδ (γ i t)
      change S (γ i t) ∈ actualTail A b δ (q (i + 1))
      rw [ht]
      apply hr'
      change e (e.symm (planarArc i t)) ∈ planarTail r' (i + 1)
      rw [e.apply_symm_apply]
      exact hf t ht₁

end Bolza.PaperSkeleton.MetricPants.OpenReferenceArcs
