/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalSectorSourceCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalSectorSourceRim

open Set Metric Topology
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (Disk)
open CutMeshPlanarNormalAttachmentDiskCoordinates CutMeshPlanarNormalSectorSourceCoordinates

private def differenceShear : Plane ≃ₜ Plane where
  toFun x := (x.1 - x.2, x.2)
  invFun x := (x.1 + x.2, x.2)
  left_inv x := Prod.ext (sub_add_cancel x.1 x.2) rfl
  right_inv x := Prod.ext (add_sub_cancel_right x.1 x.2) rfl
  continuous_toFun := (continuous_fst.sub continuous_snd).prodMk continuous_snd
  continuous_invFun := (continuous_fst.add continuous_snd).prodMk continuous_snd

private theorem filled_body_eq_preimages :
    sectorSourceBody false =
      Prod.snd ⁻¹' Ici (0 : ℝ) ∩
        ((fun x : Plane => x.1 - x.2) ⁻¹' Ici (0 : ℝ) ∩ Prod.fst ⁻¹' Iic (1 : ℝ)) := by
  ext x
  change (0 ≤ x.2 ∧ x.2 ≤ x.1 ∧ x.1 ≤ 1) ↔ (0 ≤ x.2 ∧ 0 ≤ x.1 - x.2 ∧ x.1 ≤ 1)
  rw [sub_nonneg]

theorem isCompact_sectorSourceBody (capped : Bool) : IsCompact (sectorSourceBody capped) := by
  let square : Set Plane := Icc 0 1 ×ˢ Icc 0 1
  have hsq : IsCompact square := isCompact_Icc.prod isCompact_Icc
  cases capped
  · apply hsq.of_isClosed_subset
    · rw [filled_body_eq_preimages]
      exact (isClosed_Ici.preimage continuous_snd).inter
        ((isClosed_Ici.preimage (continuous_fst.sub continuous_snd)).inter
          (isClosed_Iic.preimage continuous_fst))
    · intro x hx
      exact ⟨⟨hx.1.trans hx.2.1, hx.2.2⟩, ⟨hx.1, hx.2.1.trans hx.2.2⟩⟩
  · exact hsq

private theorem sectorSourceBody_convex (capped : Bool) : Convex ℝ (sectorSourceBody capped) := by
  cases capped
  · intro x hx y hy a b ha hb hab
    change 0 ≤ a * x.2 + b * y.2 ∧ a * x.2 + b * y.2 ≤ a * x.1 + b * y.1 ∧
      a * x.1 + b * y.1 ≤ 1
    exact ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha) (mul_le_mul_of_nonneg_left hy.2.1 hb),
      (add_le_add (mul_le_mul_of_nonneg_left hx.2.2 ha) (mul_le_mul_of_nonneg_left hy.2.2 hb)).trans
        (by rw [mul_one, mul_one, hab])⟩
  · exact (convex_Icc _ _).prod (convex_Icc _ _)

private theorem filled_body_interior (x : Plane) :
    x ∈ interior (sectorSourceBody false) ↔ 0 < x.2 ∧ x.2 < x.1 ∧ x.1 < 1 := by
  have hopen : IsOpenMap (fun x : Plane => x.1 - x.2) :=
    isOpenMap_fst.comp differenceShear.isOpenMap
  rw [filled_body_eq_preimages, interior_inter, interior_inter,
    ← isOpenMap_snd.preimage_interior_eq_interior_preimage continuous_snd,
    ← hopen.preimage_interior_eq_interior_preimage (continuous_fst.sub continuous_snd),
    ← isOpenMap_fst.preimage_interior_eq_interior_preimage continuous_fst]
  simp only [interior_Ici, interior_Iic, mem_inter_iff, mem_preimage, mem_Ioi, mem_Iio, sub_pos]

private theorem capped_body_interior (x : Plane) :
    x ∈ interior (sectorSourceBody true) ↔ x.1 ∈ Ioo 0 1 ∧ x.2 ∈ Ioo 0 1 := by
  change x ∈ interior (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ↔ _
  rw [interior_prod_eq, interior_Icc] <;> rfl

/-- Every source sector has a disk chart that reads its planar boundary. -/
theorem exists_sectorSource_disk (capped : Bool) :
    ∃ H : SectorSource capped ≃ₜ Disk,
      ∀ x, (H x).val ∈ sphere (0 : Plane) 1 ↔ x.val ∈ frontier (sectorSourceBody capped) := by
  have hn : (interior (sectorSourceBody capped)).Nonempty := by
    cases capped
    · refine ⟨(3 / 4, 1 / 4), (filled_body_interior _).mpr ?_⟩
      norm_num
    · refine ⟨(1 / 2, 1 / 2), (capped_body_interior _).mpr ?_⟩
      norm_num [Set.mem_Ioo]
  exact exists_convex_attachment_disk _ (isCompact_sectorSourceBody capped) (sectorSourceBody_convex capped) hn

theorem sectorOuter_mem_frontier (capped : Bool) (u : unitInterval) :
    (sectorOuter capped u).val ∈ frontier (sectorSourceBody capped) := by
  rw [(isCompact_sectorSourceBody capped).isClosed.frontier_eq]
  refine ⟨(sectorOuter capped u).property, ?_⟩
  rw [sectorOuter_val]
  cases capped
  · intro h
    exact (lt_irrefl (1 : ℝ)) ((filled_body_interior _).mp h).2.2
  · intro h
    exact (lt_irrefl (1 : ℝ)) ((capped_body_interior _).mp h).1.2

end Bolza.CutMeshPlanarNormalSectorSourceRim
