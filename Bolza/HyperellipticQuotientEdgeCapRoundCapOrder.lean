/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalReferenceCapTransport
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientEdgeCapRoundCapOrder

open Set Metric
open ThinPartFermi (Plane)
open CutMeshPlanarNormalReferenceCaps (refCap)
open CutMeshPlanarNormalReferenceCapTransport (exists_round_cap_reference_transport)
open CutMeshPlanarNormalSphereCapInversion (includeComplex)
open CutMeshPlanarNormalSphereCapNeighborhoods (exists_place_round_caps)

/-- Cap zero includes infinity. The other two caps are the closed holes. -/
def roundCap (c : Fin 3 → ℂ) (r : Fin 3 → ℝ) (i : Fin 3) : Set (OnePoint ℂ) :=
  if i = 0 then (includeComplex '' ball (c i) (r i))ᶜ
  else includeComplex '' closedBall (c i) (r i)

private def trialCenter (i : Fin 3) : ℂ := ((4 * (i.val : ℝ) : ℝ) : ℂ)

private theorem trial_distance {i j : Fin 3} (h : i ≠ j) :
    2 < dist (trialCenter i) (trialCenter j) := by
  unfold trialCenter
  rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  fin_cases i <;> fin_cases j <;> norm_num at h <;> norm_num

private theorem trial_disjoint : Pairwise (fun i j : Fin 3 =>
    Disjoint (closedBall (trialCenter i) 1) (closedBall (trialCenter j) 1)) := by
  intro i j h
  apply Set.disjoint_left.mpr
  intro w hi hj
  have hd := dist_triangle (trialCenter i) w (trialCenter j)
  rw [dist_comm (trialCenter i) w] at hd
  have hfar := trial_distance h
  linarith only [mem_closedBall.mp hi, mem_closedBall.mp hj, hd, hfar]

/-- Choose a round realization in which any specified reference cuff
is the exterior rim. The order tracks all three cuff labels. -/
theorem exists_ordered_round_caps (σ : Equiv.Perm (Fin 3)) :
    ∃ (E : OnePoint Plane ≃ₜ OnePoint ℂ) (c : Fin 3 → ℂ) (r : Fin 3 → ℝ),
      (∀ i, 0 < r i) ∧
      Pairwise (fun i j => Disjoint (roundCap c r i) (roundCap c r j)) ∧
      ∀ i, E '' refCap (σ i) = roundCap c r i := by
  obtain ⟨F, hF⟩ := exists_round_cap_reference_transport trialCenter (fun _ => 1)
    (fun _ => zero_lt_one) trial_disjoint
  have hdis : Pairwise (fun i j => Disjoint (closedBall (trialCenter (σ i)) 1)
      (closedBall (trialCenter (σ j)) 1)) := fun _ _ h => trial_disjoint (fun he => h (σ.injective he))
  obtain ⟨G, _, houter, hinner⟩ := exists_place_round_caps (trialCenter ∘ σ) (fun _ => 1)
    (fun _ => zero_lt_one) hdis (fun _ => univ) (fun _ => isOpen_univ) (fun _ => mem_univ _)
  obtain ⟨c₀, r₀, hr₀, h₀⟩ := houter
  obtain ⟨c₁, r₁, hr₁, h₁⟩ := hinner 1 (by decide +kernel)
  obtain ⟨c₂, r₂, hr₂, h₂⟩ := hinner 2 (by decide +kernel)
  let c : Fin 3 → ℂ := fun i => if i = 0 then c₀ else if i = 1 then c₁ else c₂
  let r : Fin 3 → ℝ := fun i => if i = 0 then r₀ else if i = 1 then r₁ else r₂
  have hzero : (0 : Fin 3) = 0 := rfl
  have hone : (1 : Fin 3) = 1 := rfl
  have hne₁ : (1 : Fin 3) ≠ 0 := by decide +kernel
  have hne₂ : (2 : Fin 3) ≠ 0 := by decide +kernel
  have hne₂₁ : (2 : Fin 3) ≠ 1 := by decide +kernel
  let E := F.symm.trans G
  have hG (i : Fin 3) : G '' (includeComplex '' closedBall (trialCenter (σ i)) 1) = roundCap c r i := by
    fin_cases i
    · change G '' (includeComplex '' closedBall (trialCenter (σ 0)) 1) = roundCap c r 0
      simpa only [roundCap, c, r, if_pos hzero, if_true, Function.comp_apply] using h₀
    · change G '' (includeComplex '' closedBall (trialCenter (σ 1)) 1) = roundCap c r 1
      simpa only [roundCap, c, r, if_neg hne₁, if_pos hone, if_true, Function.comp_apply] using h₁
    · change G '' (includeComplex '' closedBall (trialCenter (σ 2)) 1) = roundCap c r 2
      simpa only [roundCap, c, r, if_neg hne₂, if_neg hne₂₁, Function.comp_apply] using h₂
  refine ⟨E, c, r, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · change 0 < r 0
      simpa only [r, if_pos hzero, if_true] using hr₀
    · change 0 < r 1
      simpa only [r, if_neg hne₁, if_pos hone, if_true] using hr₁
    · change 0 < r 2
      simpa only [r, if_neg hne₂, if_neg hne₂₁] using hr₂
  · intro i j hij
    rw [← hG i, ← hG j]
    exact (disjoint_image_iff G.injective).mpr ((disjoint_image_iff OnePoint.coe_injective).mpr (hdis hij))
  · intro i
    change (G ∘ F.symm) '' refCap (σ i) = _
    rw [image_comp, ← hF (σ i), ← image_comp F.symm F,
      Homeomorph.symm_comp_self, image_id]
    exact hG i

end Bolza.HyperellipticQuotientEdgeCapRoundCapOrder
