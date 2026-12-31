/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.NativeChamberLabels

/-! Folding the closed signed-permutation chambers for the KY trial column.
The two overlap conditions are equality of entries at a tied coordinate
and vanishing of the entry at a zero coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.OctagonTrialFold

open Set
open scoped BigOperators
open ThinPartCoordinateChambers (V Label motion motion_apply motion_abs
  radiusSq radiusSq_motion sign sign_abs sort_abs)
open NativeChamberLabels (mul motion_mul)

def closedChamber : Set V := {x | (∀ i, 0 ≤ x i) ∧ Antitone x}

theorem closedChamber_isClosed : IsClosed closedChamber := by
  have hp : IsClosed (⋂ i : Fin 3, {x : V | 0 ≤ x i}) :=
    isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have ha : IsClosed (⋂ i : Fin 3, ⋂ j : Fin 3, ⋂ _ : i ≤ j, {x : V | x j ≤ x i}) :=
    isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply j) (continuous_apply i)
  convert hp.inter ha using 1
  ext x
  simp only [closedChamber, mem_setOf_eq, mem_inter_iff, mem_iInter, Antitone]

theorem normalize_exists (x : V) : ∃ g : Label, motion g x ∈ closedChamber := by
  obtain ⟨p, hp⟩ := sort_abs x
  let b : Fin 3 → Bool := fun i => decide (x (p i) < 0)
  have he : motion (p, b) x = fun i => |x (p i)| := by
    funext i
    by_cases hi : x (p i) < 0
    · simp [motion_apply, b, sign, hi, abs_of_neg hi]
    · simp [motion_apply, b, sign, hi, abs_of_nonneg (le_of_not_gt hi)]
  refine ⟨(p, b), ?_⟩
  rw [he]
  exact ⟨fun i => abs_nonneg _, hp⟩

private theorem read_abs {x : V} {g : Label} (hg : motion g x ∈ closedChamber) (i : Fin 3) :
    motion g x i = |x (g.1 i)| := by
  rw [← motion_abs, abs_of_nonneg (hg.1 i)]

/-- A weakly ordered folded point is unique even at intersections of
the equal-coordinate and zero-coordinate walls. -/
theorem normalized_unique {x : V} {g k : Label}
    (hg : motion g x ∈ closedChamber) (hk : motion k x ∈ closedChamber) :
    motion g x = motion k x := by
  have htop (a b : Label) (ha : motion a x ∈ closedChamber)
      (hb : motion b x ∈ closedChamber) :
      motion a x 0 ≤ motion b x 0 := by
    let j := b.1.symm (a.1 0)
    have he : motion b x j = motion a x 0 := by
      rw [read_abs hb, read_abs ha]
      simp [j]
    rw [← he]
    exact hb.2 (Fin.zero_le j)
  have hbottom (a b : Label) (ha : motion a x ∈ closedChamber)
      (hb : motion b x ∈ closedChamber) :
      motion a x 2 ≤ motion b x 2 := by
    let j := a.1.symm (b.1 2)
    have he : motion a x j = motion b x 2 := by
      rw [read_abs ha, read_abs hb]
      simp [j]
    rw [← he]
    exact ha.2 (by exact Fin.le_last j)
  have hsum (a : Label) (ha : motion a x ∈ closedChamber) :
      ∑ i, motion a x i = ∑ i, |x i| := by
    calc
      _ = ∑ i, |x (a.1 i)| := Finset.sum_congr rfl fun i _ => read_abs ha i
      _ = _ := Equiv.sum_comp a.1 (fun i => |x i|)
  have h0 := le_antisymm (htop g k hg hk) (htop k g hk hg)
  have h2 := le_antisymm (hbottom g k hg hk) (hbottom k g hk hg)
  have hm := (hsum g hg).trans (hsum k hk).symm
  simp only [Fin.sum_univ_three] at hm
  have h1 : motion g x 1 = motion k x 1 := by linarith only [h0, h2, hm]
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private def inverse (g : Label) : Label :=
  (g.1.symm, fun i => g.2 (g.1.symm i))

private theorem motion_inverse (g : Label) (x : V) :
    motion (inverse g) x = (motion g).symm x := rfl

/-- The necessary value agreements of a closed-chamber column. -/
structure BoundaryValues (seed : V → V) : Prop where
  zero : ∀ x ∈ closedChamber, radiusSq x = 1 → ∀ i, x i = 0 → seed x i = 0
  tied : ∀ x ∈ closedChamber, radiusSq x = 1 → ∀ i j, x i = x j → seed x i = seed x j

private theorem fixed_seed {x : V} {seed : V → V}
    (hseed : BoundaryValues seed) (hx : x ∈ closedChamber) (hunit : radiusSq x = 1)
    (g : Label) (hg : motion g x = x) : motion g (seed x) = seed x := by
  funext i
  have he : sign (g.2 i) * x (g.1 i) = x i := congrFun hg i
  have hv : x (g.1 i) = x i := by
    have h := congrArg abs he
    simpa only [abs_mul, sign_abs, one_mul, abs_of_nonneg (hx.1 i),
      abs_of_nonneg (hx.1 (g.1 i))] using h
  rw [motion_apply, hseed.tied x hx hunit (g.1 i) i hv]
  by_cases hz : x i = 0
  · rw [hseed.zero x hx hunit i hz, mul_zero]
  · rw [hv] at he
    have hs : sign (g.2 i) = 1 :=
      mul_right_cancel₀ hz (he.trans (one_mul _).symm)
    rw [hs, one_mul]

/-- Undo the signed coordinate normalization after evaluating the seed. -/
def extend (seed : V → V) (x : V) : V :=
  let g := (normalize_exists x).choose
  (motion g).symm (seed (motion g x))

/-- The extension reads the same value with any label whose image is
in the closed chamber. -/
theorem extend_of_label {seed : V → V} (hseed : BoundaryValues seed)
    {x : V} (hunit : radiusSq x = 1) (g : Label) (hg : motion g x ∈ closedChamber) :
    extend seed x = (motion g).symm (seed (motion g x)) := by
  let k := (normalize_exists x).choose
  have hk : motion k x ∈ closedChamber := (normalize_exists x).choose_spec
  have he := normalized_unique hg hk
  have hfix : motion (mul g (inverse k)) (motion k x) = motion k x := by
    rw [motion_mul, motion_inverse, ContinuousLinearEquiv.symm_apply_apply, he]
  have hf := fixed_seed hseed hk ((radiusSq_motion k x).trans hunit) _ hfix
  change (motion k).symm (seed (motion k x)) = (motion g).symm (seed (motion g x))
  apply (motion g).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, he, ← motion_inverse, ← motion_mul, hf]

/-- The extended trial column transforms by the literal signed coordinate
permutation, including on face and vertex overlaps. -/
theorem extend_motion {seed : V → V} (hseed : BoundaryValues seed)
    {x : V} (hunit : radiusSq x = 1) (g : Label) :
    extend seed (motion g x) = motion g (extend seed x) := by
  obtain ⟨k, hk⟩ := normalize_exists (motion g x)
  have hkg : motion (mul k g) x ∈ closedChamber := by rwa [motion_mul]
  apply (motion k).injective
  rw [extend_of_label hseed ((radiusSq_motion g x).trans hunit) k hk,
    ContinuousLinearEquiv.apply_symm_apply, ← motion_mul,
    extend_of_label hseed hunit (mul k g) hkg, ← motion_mul,
    ContinuousLinearEquiv.apply_symm_apply]

end Bolza.KYBall.OctagonTrialFold

#print axioms Bolza.KYBall.OctagonTrialFold.closedChamber_isClosed
#print axioms Bolza.KYBall.OctagonTrialFold.normalized_unique
#print axioms Bolza.KYBall.OctagonTrialFold.extend_of_label
#print axioms Bolza.KYBall.OctagonTrialFold.extend_motion
