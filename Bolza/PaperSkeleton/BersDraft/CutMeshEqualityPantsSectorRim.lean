/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalNormalizedSectorSource

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSectorRim

open Set Topology
open ThinPartFermi (Plane)
open CutMeshPlanarNormalCuffSectorCoordinates CutMeshPlanarNormalSectorSourceCoordinates
open CutMeshPlanarNormalNormalizedSectorSource

private def verticalShift (f : ℝ → ℝ) (hf : Continuous f) : Plane ≃ₜ Plane where
  toFun x := (x.1, x.2 - f x.1)
  invFun x := (x.1, x.2 + f x.1)
  left_inv x := Prod.ext rfl (sub_add_cancel _ _)
  right_inv x := Prod.ext rfl (add_sub_cancel_right _ _)
  continuous_toFun := continuous_fst.prodMk (continuous_snd.sub (hf.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.add (hf.comp continuous_fst))

private theorem cuffBody_interior (a b : unitInterval) (x : Plane) :
    x ∈ interior (cuffSectorBody a b) ↔
      x.1 ∈ Ioo (0 : ℝ) 1 ∧
        (1 - x.1) * a.val < x.2 ∧ x.2 < x.1 + (1 - x.1) * b.val := by
  let L (t : ℝ) := (1 - t) * a.val
  let U (t : ℝ) := t + (1 - t) * b.val
  have hL : Continuous L := (continuous_const.sub continuous_id).mul continuous_const
  have hU : Continuous U := continuous_id.add ((continuous_const.sub continuous_id).mul continuous_const)
  let l := Prod.snd ∘ verticalShift L hL
  let u := Prod.snd ∘ verticalShift U hU
  have hbody : cuffSectorBody a b =
      Prod.fst ⁻¹' Icc (0 : ℝ) 1 ∩ (l ⁻¹' Ici 0 ∩ u ⁻¹' Iic 0) := by
    ext z
    change (z.1 ∈ Icc (0 : ℝ) 1 ∧ L z.1 ≤ z.2 ∧ z.2 ≤ U z.1) ↔
      (z.1 ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ z.2 - L z.1 ∧ z.2 - U z.1 ≤ 0)
    rw [sub_nonneg, sub_nonpos]
  have hl : l ⁻¹' interior (Ici 0) = interior (l ⁻¹' Ici 0) :=
    (isOpenMap_snd.comp (verticalShift L hL).isOpenMap).preimage_interior_eq_interior_preimage
      (continuous_snd.comp (verticalShift L hL).continuous) _
  have hu : u ⁻¹' interior (Iic 0) = interior (u ⁻¹' Iic 0) :=
    (isOpenMap_snd.comp (verticalShift U hU).isOpenMap).preimage_interior_eq_interior_preimage
      (continuous_snd.comp (verticalShift U hU).continuous) _
  rw [hbody, interior_inter, interior_inter,
    ← isOpenMap_fst.preimage_interior_eq_interior_preimage continuous_fst, ← hl, ← hu,
    interior_Icc, interior_Ici, interior_Iic]
  change (x.1 ∈ Ioo (0 : ℝ) 1 ∧ 0 < x.2 - L x.1 ∧ x.2 - U x.1 < 0) ↔ _
  rw [sub_pos, sub_neg]

private theorem cuffParameter_interior (g : unitInterval → unitInterval) (hm : Monotone g)
    (t u : unitInterval) :
    (cuffSectorParameter g hm t u).val ∈ interior (cuffSectorBody (g 0) (g 1)) ↔
      t ∈ Ioo (0 : unitInterval) 1 ∧ u ∈ Ioo (0 : unitInterval) 1 := by
  rw [cuffBody_interior]
  change (t ∈ Ioo (0 : unitInterval) 1 ∧
      (1 - t.val) * (g 0).val < cuffSectorAngle g t u ∧
      cuffSectorAngle g t u < t.val + (1 - t.val) * (g 1).val) ↔ _
  apply and_congr_right
  intro ht
  have hmono : StrictMono (cuffSectorAngle g t) := by
    intro x y h
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (show x.val < y.val from h) ht.1)
      (mul_le_mul_of_nonneg_left (show (g x).val ≤ (g y).val from hm h.le)
        (sub_nonneg.mpr t.property.2))
  have h0 : cuffSectorAngle g t 0 = (1 - t.val) * (g 0).val := by
    change t.val * 0 + _ = _
    rw [mul_zero, zero_add]
  have h1 : cuffSectorAngle g t 1 = t.val + (1 - t.val) * (g 1).val := by
    change t.val * 1 + _ = _
    rw [mul_one]
  rw [← h0, ← h1]
  exact ⟨fun h => ⟨hmono.lt_iff_lt.mp h.1, hmono.lt_iff_lt.mp h.2⟩,
    fun h => ⟨hmono h.1, hmono h.2⟩⟩

private theorem cuffBody_closed (a b : unitInterval) : IsClosed (cuffSectorBody a b) := by
  let L : Plane → ℝ := fun x => (1 - x.1) * a.val
  let U : Plane → ℝ := fun x => x.1 + (1 - x.1) * b.val
  have hL : Continuous L := (continuous_const.sub continuous_fst).mul continuous_const
  have hU : Continuous U := continuous_fst.add ((continuous_const.sub continuous_fst).mul continuous_const)
  exact (isClosed_Icc.preimage continuous_fst).inter
    ((isClosed_le hL continuous_snd).inter (isClosed_le continuous_snd hU))

private theorem cuffParameter_frontier (g : unitInterval → unitInterval) (hm : Monotone g)
    (t u : unitInterval) :
    (cuffSectorParameter g hm t u).val ∈ frontier (cuffSectorBody (g 0) (g 1)) ↔
      ¬ (t ∈ Ioo (0 : unitInterval) 1 ∧ u ∈ Ioo (0 : unitInterval) 1) := by
  rw [(cuffBody_closed _ _).frontier_eq, mem_diff, cuffParameter_interior]
  exact and_iff_right (cuffSectorParameter g hm t u).property

private theorem filled_body_eq : sectorSourceBody false = cuffSectorBody 0 0 := by
  ext x
  change (0 ≤ x.2 ∧ x.2 ≤ x.1 ∧ x.1 ≤ 1) ↔
    (x.1 ∈ Icc (0 : ℝ) 1 ∧ (1 - x.1) * 0 ≤ x.2 ∧ x.2 ≤ x.1 + (1 - x.1) * 0)
  simp only [mul_zero, add_zero, mem_Icc]
  exact ⟨fun h => ⟨⟨h.1.trans h.2.1, h.2.2⟩, h.1, h.2.1⟩,
    fun h => ⟨h.2.1, h.2.2, h.1.2⟩⟩

/-- Exact frontier test on either normalized source sector, including an
inner edge whose whole angular interval has collapsed. -/
theorem normalizedSector_frontier_iff (g : unitInterval → unitInterval) (hm : Monotone g)
    (capped : Bool) (t u : unitInterval) :
    (normalizedSectorParameter g hm capped t u).val ∈ frontier (normalizedSectorBody g capped) ↔
      ¬ (t ∈ Ioo (0 : unitInterval) 1 ∧ u ∈ Ioo (0 : unitInterval) 1) := by
  cases capped
  · let k : unitInterval → unitInterval := fun _ => 0
    have hk : Monotone k := fun _ _ _ => le_rfl
    have hval : (sectorParameter false t u).val = (cuffSectorParameter k hk t u).val := by
      change (t.val, t.val * u.val) = (t.val, t.val * u.val + (1 - t.val) * 0)
      rw [mul_zero, add_zero]
    change (sectorParameter false t u).val ∈ frontier (sectorSourceBody false) ↔ _
    rw [hval, filled_body_eq]
    exact cuffParameter_frontier k hk t u
  · exact cuffParameter_frontier g hm t u

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSectorRim
