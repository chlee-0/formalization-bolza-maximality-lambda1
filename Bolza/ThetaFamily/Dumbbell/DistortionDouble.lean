/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPants.PantsDescent
public import Bolza.ThetaFamily.CuffCircle
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.DistortionDouble

open Function Set _root_.Topology
open scoped unitInterval
open HyperbolicPolygons.Hexagon (RightAngledHexagon)
open HyperbolicPants.Gluing HyperbolicPants.PantsDescent
open HyperbolicPants.CuffPath HyperbolicPants.CuffGeodesic
open ThetaFamily.CuffCircle

variable {H J : RightAngledHexagon}

private theorem pieces_cover (H : RightAngledHexagon) (x : Pants H) :
    x ∈ range (left H) ∪ range (right H) := by
  rw [range_left_union_right]
  exact mem_univ _

private def doubleMap (e : Piece H ≃ₜ Piece J)
    (he : ∀ p, e p ∈ seamSet J ↔ p ∈ seamSet H) : Pants H → Pants J :=
  descend H (left J ∘ e) (right J ∘ e) (fun p hp => seam_identified J _ ((he p).mpr hp))

private theorem doubleMap_continuous (e : Piece H ≃ₜ Piece J)
    (he : ∀ p, e p ∈ seamSet J ↔ p ∈ seamSet H) : Continuous (doubleMap e he) := by
  have hquot : IsQuotientMap (Sum.elim (left H) (right H)) := by
    apply IsQuotientMap.of_surjective_continuous
    · intro x
      rcases pieces_cover H x with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact ⟨Sum.inl p, rfl⟩
      · exact ⟨Sum.inr p, rfl⟩
    · exact (left_isometry H).continuous.sumElim (right_isometry H).continuous
  apply hquot.continuous_iff.mpr
  have hc : doubleMap e he ∘ Sum.elim (left H) (right H) =
      Sum.elim (left J ∘ e) (right J ∘ e) := by
    funext x
    cases x <;> rfl
  rw [hc]
  exact ((left_isometry J).continuous.comp e.continuous).sumElim
    ((right_isometry J).continuous.comp e.continuous)

private theorem symm_seam (e : Piece H ≃ₜ Piece J)
    (he : ∀ p, e p ∈ seamSet J ↔ p ∈ seamSet H) (p : Piece J) :
    e.symm p ∈ seamSet H ↔ p ∈ seamSet J := by
  simpa only [e.apply_symm_apply] using (he (e.symm p)).symm

private theorem doubleMap_left_inv (e : Piece H ≃ₜ Piece J)
    (he : ∀ p, e p ∈ seamSet J ↔ p ∈ seamSet H) (x : Pants H) :
    doubleMap e.symm (symm_seam e he) (doubleMap e he x) = x := by
  rcases pieces_cover H x with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · change left H (e.symm (e p)) = left H p
    rw [e.symm_apply_apply]
  · change right H (e.symm (e p)) = right H p
    rw [e.symm_apply_apply]

/-- Double one comparison map along all three labelled seams. -/
@[no_expose] def doubleHomeomorph (e : Piece H ≃ₜ Piece J)
    (he : ∀ p, e p ∈ seamSet J ↔ p ∈ seamSet H) : Pants H ≃ₜ Pants J where
  toFun := doubleMap e he
  invFun := doubleMap e.symm (symm_seam e he)
  left_inv := doubleMap_left_inv e he
  right_inv := doubleMap_left_inv e.symm (symm_seam e he)
  continuous_toFun := doubleMap_continuous e he
  continuous_invFun := doubleMap_continuous e.symm (symm_seam e he)

@[simp] theorem doubleHomeomorph_left (e : Piece H ≃ₜ Piece J)
    (he : ∀ p, e p ∈ seamSet J ↔ p ∈ seamSet H) (p : Piece H) :
    doubleHomeomorph e he (left H p) = left J (e p) := by
  unfold doubleHomeomorph
  change doubleMap e he (left H p) = left J (e p)
  unfold doubleMap
  exact descend_left H _ _ _ p

@[simp] theorem doubleHomeomorph_right (e : Piece H ≃ₜ Piece J)
    (he : ∀ p, e p ∈ seamSet J ↔ p ∈ seamSet H) (p : Piece H) :
    doubleHomeomorph e he (right H p) = right J (e p) := by
  unfold doubleHomeomorph
  change doubleMap e he (right H p) = right J (e p)
  unfold doubleMap
  exact descend_right H _ _ _ p

private theorem double_across_le (e : Piece H ≃ₜ Piece J)
    (he : ∀ p, e p ∈ seamSet J ↔ p ∈ seamSet H) {K : ℝ}
    (h : ∀ p q, dist (e p) (e q) ≤ K * dist p q) (p q : Piece H) :
    dist (doubleHomeomorph e he (left H p)) (doubleHomeomorph e he (right H q)) ≤
      K * dist (left H p) (right H q) := by
  obtain ⟨z, hz⟩ := dist_across H p q
  have hseam := seam_identified J (e z.val) ((he z.val).mpr z.property)
  simp only [doubleHomeomorph_left, doubleHomeomorph_right, hz, mul_add]
  calc
    _ ≤ dist (left J (e p)) (left J (e z.val)) + dist (left J (e z.val)) (right J (e q)) :=
      dist_triangle _ _ _
    _ ≤ _ := by
      rw [(left_isometry J).dist_eq, hseam, (right_isometry J).dist_eq, dist_comm (e z.val) (e q)]
      exact add_le_add (h p z.val) (h q z.val)

theorem doubleHomeomorph_dist_le (e : Piece H ≃ₜ Piece J)
    (he : ∀ p, e p ∈ seamSet J ↔ p ∈ seamSet H) {K : ℝ}
    (h : ∀ p q, dist (e p) (e q) ≤ K * dist p q) (p q : Pants H) :
    dist (doubleHomeomorph e he p) (doubleHomeomorph e he q) ≤ K * dist p q := by
  rcases pieces_cover H p with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
    rcases pieces_cover H q with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · simpa only [doubleHomeomorph_left, (left_isometry J).dist_eq, (left_isometry H).dist_eq]
      using h x y
  · exact double_across_le e he h x y
  · rw [dist_comm (doubleHomeomorph e he (right H x)), dist_comm (right H x)]
    exact double_across_le e he h y x
  · simpa only [doubleHomeomorph_right, (right_isometry J).dist_eq, (right_isometry H).dist_eq]
      using h x y

theorem doubleHomeomorph_symm_dist_le (e : Piece H ≃ₜ Piece J)
    (he : ∀ p, e p ∈ seamSet J ↔ p ∈ seamSet H) {K : ℝ}
    (h : ∀ p q, dist (e.symm p) (e.symm q) ≤ K * dist p q) (p q : Pants J) :
    dist ((doubleHomeomorph e he).symm p) ((doubleHomeomorph e he).symm q) ≤ K * dist p q := by
  have hbound := doubleHomeomorph_dist_le e.symm (symm_seam e he) h p q
  unfold doubleHomeomorph at hbound ⊢
  exact hbound

private theorem double_cuff (e : Piece H ≃ₜ Piece J)
    (he : ∀ p, e p ∈ seamSet J ↔ p ∈ seamSet H)
    (h : ∀ i s, e (half H i s) = half J i s) (i : Fin 3) (s : unitInterval) :
    doubleHomeomorph e he (cuff H i s) = cuff J i s := by
  rcases le_total (s : ℝ) (1 / 2) with hs | hs
  · rw [cuff_apply_left H i s hs, cuff_apply_left J i s hs]
    change doubleHomeomorph e he (left H (half H i (leftParameter s hs))) =
      left J (half J i (leftParameter s hs))
    rw [doubleHomeomorph_left, h]
  · rw [cuff_apply_right H i s hs, cuff_apply_right J i s hs]
    change doubleHomeomorph e he
        (right H (half H i (unitInterval.symm (rightParameter s hs)))) =
      right J (half J i (unitInterval.symm (rightParameter s hs)))
    rw [doubleHomeomorph_right, h]

/-- The same normalized hyperbolic arclength on the two half-cuffs gives
the required arclength rescaling on the full cuff circle. -/
theorem doubleHomeomorph_cuffParam (e : Piece H ≃ₜ Piece J)
    (he : ∀ p, e p ∈ seamSet J ↔ p ∈ seamSet H)
    (h : ∀ i s, e (half H i s) = half J i s) (i : Fin 3) (r : ℝ) :
    doubleHomeomorph e he (cuffParam H i (r : AddCircle (period H i))) =
      cuffParam J i ((r * ((period H i)⁻¹ * period J i) : ℝ) : AddCircle (period J i)) := by
  rw [cuffParam_coe, cuffParam_coe]
  have hr : r * ((period H i)⁻¹ * period J i) / period J i = r / period H i := by
    field_simp [(period_pos H i).ne', (period_pos J i).ne']
  rw [hr]
  exact double_cuff e he h i ⟨Int.fract (r / period H i), unitInterval.fract_mem _⟩

end Bolza.ThetaFamily.Dumbbell.DistortionDouble
