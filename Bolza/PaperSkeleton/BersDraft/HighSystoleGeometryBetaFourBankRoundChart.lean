/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankPole
public import Bolza.CutMeshPlanarNormalSphereCapAffine
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankRoundChart

open Set Metric Topology
open R2EOctagonBelyiSide.SphereAffine
open CutMeshPlanarNormalSphereCapInversion CutMeshPlanarNormalSphereCapAffine
open HighSystoleGeometryBetaFourBankPole

/-- Place the exterior cap outside a radius-seven disk, and retain the
three disjoint round inner disks strictly inside it. -/
theorem exists_four_cap_round_chart (A : Fin 4 → Set ℂ)
    (hc : ∀ i, IsCompact (A i)) (hv : ∀ i, Convex ℝ (A i))
    (hi : ∀ i, (interior (A i)).Nonempty) (hd : Pairwise fun i j => Disjoint (A i) (A j)) :
    ∃ (F : OnePoint ℂ ≃ₜ OnePoint ℂ)
      (z : {i : Fin 4 // i ≠ 0} → ℂ) (s : {i : Fin 4 // i ≠ 0} → ℝ),
      F '' (includeComplex '' A 0) = (includeComplex '' ball 0 7)ᶜ ∧
      (∀ i, 0 < s i ∧ F '' (includeComplex '' A i.val) = includeComplex '' closedBall (z i) (s i)) ∧
      (∀ i, closedBall (z i) (s i) ⊆ ball 0 7) ∧
      Pairwise (fun i j => Disjoint (closedBall (z i) (s i)) (closedBall (z j) (s j))) := by
  classical
  obtain ⟨E, R, hR, hE, hfin⟩ := exists_exterior_and_three_inner_caps A hc hv hi hd zero_lt_one
  have hpos : 0 < R := zero_lt_one.trans_le hR
  let a : ℂ := ((7 / R : ℝ) : ℂ)
  have ha : a ≠ 0 := by
    change ((7 / R : ℝ) : ℂ) ≠ 0
    exact Complex.ofReal_ne_zero.mpr (div_pos (by norm_num) hpos).ne'
  let G := affine a 0 ha
  let F := E.trans G
  have hscale : ‖a‖ * R = 7 := by
    change ‖((7 / R : ℝ) : ℂ)‖ * R = 7
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (by norm_num) hpos),
      div_mul_cancel₀ _ hpos.ne']
  have hout : F '' (includeComplex '' A 0) = (includeComplex '' ball 0 7)ᶜ := by
    change (affine a 0 ha ∘ E) '' (includeComplex '' A 0) = _
    rw [image_comp, hE, affine_exteriorCap, hscale, mul_zero, add_zero]
  choose u r hr hEr using fun i : {i : Fin 4 // i ≠ 0} => hfin i.val i.property
  let z (i : {i : Fin 4 // i ≠ 0}) := a * u i + 0
  let s (i : {i : Fin 4 // i ≠ 0}) := ‖a‖ * r i
  have hF (i : {i : Fin 4 // i ≠ 0}) :
      F '' (includeComplex '' A i.val) = includeComplex '' closedBall (z i) (s i) := by
    change (affine a 0 ha ∘ E) '' (includeComplex '' A i.val) = _
    rw [image_comp, hEr i, affine_closedCap]
  have hinj : Function.Injective includeComplex := fun _ _ h => OnePoint.coe_eq_coe.mp h
  have himages {i j : Fin 4} (hij : i ≠ j) :
      Disjoint (F '' (includeComplex '' A i)) (F '' (includeComplex '' A j)) :=
    Set.disjoint_image_of_injective F.injective (Set.disjoint_image_of_injective hinj (hd hij))
  refine ⟨F, z, s, hout, fun i => ⟨mul_pos (norm_pos_iff.mpr ha) (hr i), hF i⟩, ?_, ?_⟩
  · intro i x hx
    have hh : Disjoint (includeComplex '' closedBall (z i) (s i))
        (includeComplex '' ball (0 : ℂ) 7)ᶜ := by
      rw [← hF i, ← hout]
      exact himages i.property
    by_contra hn
    apply disjoint_left.mp hh (mem_image_of_mem _ hx)
    rintro ⟨y, hy, he⟩
    exact hn (hinj he ▸ hy)
  · intro i j hij
    have hneq : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    have hh := himages hneq
    rw [hF i, hF j] at hh
    exact disjoint_left.mpr fun x hx hx' =>
      disjoint_left.mp hh (mem_image_of_mem _ hx) (mem_image_of_mem _ hx')

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankRoundChart
