/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSimplexSides
public import Bolza.ThinPartFermi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsTriangleCoordinates

open Set Topology Convexity Function
open ThinPartFermi (Plane)
open CutMeshCellRealization

def triangle : Set Plane := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

def strictTriangle : Set Plane := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}

private theorem total_three (x : FaceDomain) :
    x.weights 0 + x.weights 1 + x.weights 2 = 1 := by
  simpa only [Fin.sum_univ_three] using x.total_of_fintype

private def coords (x : FaceDomain) : triangle :=
  ⟨(x.weights 1, x.weights 2), x.weights_nonneg 1, x.weights_nonneg 2, by
    change x.weights 1 + x.weights 2 ≤ 1
    linarith only [total_three x, x.weights_nonneg 0]⟩

private theorem coords_injective : Injective coords := by
  intro x y h
  have h1 : x.weights 1 = y.weights 1 := congrArg (fun t : triangle => t.val.1) h
  have h2 : x.weights 2 = y.weights 2 := congrArg (fun t : triangle => t.val.2) h
  apply StdSimplex.ext
  ext i
  fin_cases i
  · change x.weights 0 = y.weights 0
    linarith only [total_three x, total_three y, h1, h2]
  · exact h1
  · exact h2

private theorem coords_surjective : Surjective coords := by
  intro p
  let w : Fin 3 → ℝ := ![1 - (p.val.1 + p.val.2), p.val.1, p.val.2]
  have hp : 0 ≤ p.val.1 ∧ 0 ≤ p.val.2 ∧ p.val.1 + p.val.2 ≤ 1 := p.property
  have hw : w ∈ range (fun t : FaceDomain => (t.weights : Fin 3 → ℝ)) := by
    rw [StdSimplex.range_toFun_comp_weights]
    refine ⟨mem_iInter.mpr ?_, ?_⟩
    · intro i
      change 0 ≤ w i
      fin_cases i
      · change 0 ≤ 1 - (p.val.1 + p.val.2)
        exact sub_nonneg.mpr hp.2.2
      · exact hp.1
      · exact hp.2.1
    · change ∑ i, w i = 1
      rw [Fin.sum_univ_three]
      change 1 - (p.val.1 + p.val.2) + p.val.1 + p.val.2 = 1
      linarith
  obtain ⟨x, hx⟩ := hw
  exact ⟨x, Subtype.ext (Prod.ext (congr_fun hx 1) (congr_fun hx 2))⟩

/-- Barycentric coordinates in the closed planar reference triangle. -/
@[no_expose] def triangleChart : FaceDomain ≃ₜ triangle := by
  have hc : Continuous coords :=
    ((StdSimplex.continuous_weights_apply (R := ℝ) (1 : Fin 3)).prodMk
      (StdSimplex.continuous_weights_apply (R := ℝ) (2 : Fin 3))).subtype_mk _
  exact (Equiv.ofBijective coords ⟨coords_injective, coords_surjective⟩).toHomeomorphOfContinuousClosed
    hc hc.isClosedMap

theorem triangleChart_val (x : FaceDomain) :
    (triangleChart x).val = (x.weights 1, x.weights 2) := by rfl

theorem triangleChart_positive (x : FaceDomain) :
    x ∈ positiveWeights ↔ (triangleChart x).val ∈ strictTriangle := by
  rw [triangleChart_val]
  change (∀ j, 0 < x.weights j) ↔
    0 < x.weights 1 ∧ 0 < x.weights 2 ∧ x.weights 1 + x.weights 2 < 1
  constructor
  · intro h
    exact ⟨h 1, h 2, by linarith only [total_three x, h 0]⟩
  · intro h j
    fin_cases j
    · change 0 < x.weights 0
      linarith only [total_three x, h.2.2]
    · exact h.1
    · exact h.2.1

private theorem triangle_subset_closure_strict : triangle ⊆ closure strictTriangle := by
  intro p hp
  let g (t : ℝ) : Plane :=
    ((1 - t) * p.1 + t / 3, (1 - t) * p.2 + t / 3)
  have hg : Continuous g := by unfold g; fun_prop
  have hp' : 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1 := hp
  have hmap : g '' Ioc (0 : ℝ) 1 ⊆ strictTriangle := by
    rintro _ ⟨t, ht, rfl⟩
    have hpos : 0 < t / 3 := by linarith [ht.1]
    have hcoef : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    change 0 < (1 - t) * p.1 + t / 3 ∧
      0 < (1 - t) * p.2 + t / 3 ∧
      ((1 - t) * p.1 + t / 3) + ((1 - t) * p.2 + t / 3) < 1
    refine ⟨add_pos_of_nonneg_of_pos (mul_nonneg hcoef hp'.1) hpos,
      add_pos_of_nonneg_of_pos (mul_nonneg hcoef hp'.2.1) hpos, ?_⟩
    have hu := mul_le_mul_of_nonneg_left hp'.2.2 hcoef
    nlinarith only [hu, ht.1]
  have h0 : (0 : ℝ) ∈ closure (Ioc (0 : ℝ) 1) := by
    rw [closure_Ioc zero_ne_one]
    exact left_mem_Icc.mpr zero_le_one
  have hg0 : g 0 = p := by simp [g]
  exact closure_mono hmap (image_closure_subset_closure_image hg ⟨0, h0, hg0⟩)

/-- The open simplex is dense, including at every corner of a closed face. -/
theorem positiveWeights_dense : Dense (positiveWeights : Set FaceDomain) := by
  let g : FaceDomain → Plane := Subtype.val ∘ triangleChart
  have hg : IsEmbedding g := IsEmbedding.subtypeVal.comp triangleChart.isEmbedding
  have him : g '' positiveWeights = strictTriangle := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (triangleChart_positive x).mp hx
    · intro hp
      have ht : p ∈ triangle := ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
      let x := triangleChart.symm ⟨p, ht⟩
      have hx : g x = p := congrArg Subtype.val (triangleChart.apply_symm_apply ⟨p, ht⟩)
      refine ⟨x, (triangleChart_positive x).mpr ?_, hx⟩
      change g x ∈ strictTriangle
      rwa [hx]
  intro x
  rw [hg.closure_eq_preimage_closure_image, him]
  exact triangle_subset_closure_strict (triangleChart x).property

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsTriangleCoordinates
