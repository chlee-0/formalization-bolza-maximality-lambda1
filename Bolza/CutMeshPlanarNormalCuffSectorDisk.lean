/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalCuffSectorCoordinates
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalCuffSectorDisk

open Set Metric Topology
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (Disk)
open CutMeshPlanarNormalAttachmentDiskCoordinates CutMeshPlanarNormalCuffSectorCoordinates

private theorem cuffSectorBody_closed (a b : unitInterval) : IsClosed (cuffSectorBody a b) := by
  change IsClosed (Prod.fst ⁻¹' unitInterval ∩
    ({x : Plane | (1 - x.1) * a.val ≤ x.2} ∩ {x : Plane | x.2 ≤ x.1 + (1 - x.1) * b.val}))
  exact (isClosed_Icc.preimage continuous_fst).inter
    ((isClosed_le ((continuous_const.sub continuous_fst).mul continuous_const) continuous_snd).inter
      (isClosed_le continuous_snd (continuous_fst.add
        ((continuous_const.sub continuous_fst).mul continuous_const))))

private theorem cuffSectorBody_compact (a b : unitInterval) : IsCompact (cuffSectorBody a b) := by
  have hs : IsCompact (unitInterval ×ˢ unitInterval) := isCompact_Icc.prod isCompact_Icc
  apply hs.of_isClosed_subset (cuffSectorBody_closed a b)
  intro x hx
  have hn : 0 ≤ 1 - x.1 := sub_nonneg.mpr hx.1.2
  have hlo : 0 ≤ x.2 := (mul_nonneg hn a.property.1).trans hx.2.1
  have hu : x.2 ≤ x.1 + (1 - x.1) * 1 :=
    hx.2.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left b.property.2 hn))
  exact ⟨hx.1, hlo, by linarith only [hu]⟩

private theorem cuffSectorBody_convex (a b : unitInterval) : Convex ℝ (cuffSectorBody a b) := by
  intro x hx y hy u v hu hv huv
  have h₀ : u * x.1 + v * y.1 ∈ unitInterval :=
    (convex_Icc (0 : ℝ) 1) hx.1 hy.1 hu hv huv
  have hl : (1 - (u * x.1 + v * y.1)) * a.val =
      u * ((1 - x.1) * a.val) + v * ((1 - y.1) * a.val) := by
    linear_combination -a.val * huv
  have hh : u * x.1 + v * y.1 + (1 - (u * x.1 + v * y.1)) * b.val =
      u * (x.1 + (1 - x.1) * b.val) + v * (y.1 + (1 - y.1) * b.val) := by
    linear_combination -b.val * huv
  change (u * x.1 + v * y.1) ∈ unitInterval ∧
    (1 - (u * x.1 + v * y.1)) * a.val ≤ u * x.2 + v * y.2 ∧
    u * x.2 + v * y.2 ≤ u * x.1 + v * y.1 + (1 - (u * x.1 + v * y.1)) * b.val
  exact ⟨h₀,
    hl.trans_le (add_le_add (mul_le_mul_of_nonneg_left hx.2.1 hu) (mul_le_mul_of_nonneg_left hy.2.1 hv)),
    (add_le_add (mul_le_mul_of_nonneg_left hx.2.2 hu) (mul_le_mul_of_nonneg_left hy.2.2 hv)).trans_eq hh.symm⟩

private theorem cuffSectorBody_interior_nonempty (a b : unitInterval) (hab : a ≤ b) :
    (interior (cuffSectorBody a b)).Nonempty := by
  let W : Set Plane := {x | 0 < x.1 ∧ x.1 < 1} ∩
    ({x | (1 - x.1) * a.val < x.2} ∩ {x | x.2 < x.1 + (1 - x.1) * b.val})
  have hW : IsOpen W :=
    ((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)).inter
      ((isOpen_lt ((continuous_const.sub continuous_fst).mul continuous_const) continuous_snd).inter
        (isOpen_lt continuous_snd (continuous_fst.add
          ((continuous_const.sub continuous_fst).mul continuous_const))))
  have hsub : W ⊆ cuffSectorBody a b := fun _ h =>
    ⟨⟨h.1.1.le, h.1.2.le⟩, h.2.1.le, h.2.2.le⟩
  let z : Plane := (1 / 2, (a.val + b.val + 1) / 4)
  have hle : a.val ≤ b.val := hab
  have hz : z ∈ W := by
    change (0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1) ∧
      ((1 - 1 / 2) * a.val < (a.val + b.val + 1) / 4 ∧
        (a.val + b.val + 1) / 4 < 1 / 2 + (1 - 1 / 2) * b.val)
    exact ⟨⟨by linarith, by linarith⟩, by linarith only [hle], by linarith only [hle]⟩
  exact ⟨z, interior_maximal hsub hW hz⟩

/-- A cuff sector is a disk even if its entire inner edge is collapsed.
The chart keeps the frontier of the resulting planar region. -/
theorem exists_cuffSector_disk (g : unitInterval → unitInterval) (hm : Monotone g) :
    ∃ H : CuffSectorSource g ≃ₜ Disk,
      ∀ x, (H x).val ∈ sphere (0 : Plane) 1 ↔ x.val ∈ frontier (cuffSectorBody (g 0) (g 1)) :=
  exists_convex_attachment_disk _ (cuffSectorBody_compact _ _) (cuffSectorBody_convex _ _)
    (cuffSectorBody_interior_nonempty _ _ (hm (show (0 : unitInterval) ≤ 1 from zero_le_one)))

/-- Both radial ends of the normalized sector are on the rim. -/
theorem cuffSectorParameter_radial_end_mem_frontier
    (g : unitInterval → unitInterval) (hm : Monotone g) (t u : unitInterval)
    (h : t = 0 ∨ t = 1) :
    (cuffSectorParameter g hm t u).val ∈ frontier (cuffSectorBody (g 0) (g 1)) := by
  rw [(cuffSectorBody_closed _ _).frontier_eq]
  refine ⟨(cuffSectorParameter g hm t u).property, ?_⟩
  intro hi
  have hsub : cuffSectorBody (g 0) (g 1) ⊆ Prod.fst ⁻¹' Icc (0 : ℝ) 1 := fun _ h => h.1
  have hin := interior_mono hsub hi
  rw [← isOpenMap_fst.preimage_interior_eq_interior_preimage continuous_fst,
    interior_Icc] at hin
  have ht : t.val ∈ Ioo (0 : ℝ) 1 := hin
  rcases h with rfl | rfl
  · exact (lt_irrefl (0 : ℝ)) ht.1
  · exact (lt_irrefl (1 : ℝ)) ht.2

/-- An original cuff slot on which the inner angular map is injective
gives an embedded arc in the cap side of the normalized sector. -/
theorem cuffSector_inner_slot_closedEmbedding
    (g : unitInterval → unitInterval) (hg : Continuous g) (hm : Monotone g)
    (u : unitInterval → unitInterval) (hu : Continuous u) (hi : Function.Injective (g ∘ u)) :
    IsClosedEmbedding (fun t => cuffSectorParameter g hm 0 (u t)) := by
  have hc : Continuous (fun t => cuffSectorParameter g hm 0 (u t)) :=
    (cuffSectorParameter_continuous g hg hm).comp (continuous_const.prodMk hu)
  apply hc.isClosedEmbedding
  intro t s he
  rcases ((cuffSectorParameter_fibre g hm 0 (u t) 0 (u s)).mp he).2 with h | h
  · exact hi h.2
  · exact (h.1 rfl).elim

end Bolza.CutMeshPlanarNormalCuffSectorDisk
