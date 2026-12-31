/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusSectorTurn
public import Bolza.G4AnnulusCuffSlotCompression
import Mathlib.Topology.Order.Compact

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusSectorCuffInterval

open Set Function Topology
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
open PaperSkeleton.BersDraft.CutMeshExistPeriodMarks
open CutMeshPlanarNormalSectorIntervals G4AnnulusSectorTurn

/-- The lift of a closed slot has a closed nondegenerate angular image
in the common turn. The inverse affine chart reads the same original
slot parameter in the selected sector. -/
theorem closed_slot_in_sector_turn {S : Set UnitAddCircle}
    (M : PeriodMarks S) (j : Fin (M.length + 1)) (e : unitInterval ≃ₜ sectorInterval M j)
    (lift : unitInterval → sectorInterval M j) (hc : Continuous lift) (hi : Injective lift) :
    ∃ a c : unitInterval, a < c ∧
      Continuous (e.symm ∘ lift) ∧ Injective (e.symm ∘ lift) ∧
      (∀ t, e ((e.symm ∘ lift) t) = lift t) ∧ range (sectorTurn M j ∘ lift) = Icc a c := by
  let f := sectorTurn M j ∘ lift
  have hf : Continuous f := (sectorTurn_continuous M j).comp hc
  have hfi : Injective f := (sectorTurn_strictMono M j).injective.comp hi
  have hne : (univ : Set unitInterval).Nonempty := ⟨0, mem_univ _⟩
  obtain ⟨l, _, hmin⟩ := isCompact_univ.exists_isMinOn hne hf.continuousOn
  obtain ⟨r, _, hmax⟩ := isCompact_univ.exists_isMaxOn hne hf.continuousOn
  have hb (t : unitInterval) : f l ≤ f t ∧ f t ≤ f r :=
    ⟨(isMinOn_iff.mp hmin) t (mem_univ _), (isMaxOn_iff.mp hmax) t (mem_univ _)⟩
  have hlt : f l < f r := by
    apply lt_of_le_of_ne (hb r).1
    intro he
    have hf' (t : unitInterval) : f t = f l := le_antisymm ((hb t).2.trans he.symm.le) (hb t).1
    exact zero_ne_one (hfi ((hf' 0).trans (hf' 1).symm))
  refine ⟨f l, f r, hlt, e.symm.continuous.comp hc, e.symm.injective.comp hi,
    fun t => e.apply_symm_apply (lift t), ?_⟩
  refine Subset.antisymm ?_ ((isPreconnected_range hf).ordConnected.out (mem_range_self l) (mem_range_self r))
  rintro _ ⟨t, rfl⟩
  exact hb t

variable {I : Type} [Fintype I] [Nonempty I]

/-- Restrict one cuff compression to a sector using its original outer
coordinates. The restriction is monotone even across the parts of the
sector that collapse, and it is injective on the named cuff slot. -/
theorem cuff_angle_synchronized_on_slot {S : Set UnitAddCircle}
    (M : PeriodMarks S) (j : Fin (M.length + 1)) (e : unitInterval ≃ₜ sectorInterval M j)
    (he : ∀ t, (e t).val = Path.segment (M.cuts j.castSucc) (M.cuts j.succ) t)
    (a c : I → unitInterval) (hac : ∀ i, a i < c i) (i : I)
    (lift : unitInterval → sectorInterval M j) (hc : Continuous lift) (hi : Injective lift)
    (hI : range (sectorTurn M j ∘ lift) = Icc (a i) (c i)) :
    let g := CutMeshPlanarNormalCuffAngularLength.cuffAngle a c hac ∘ sectorTurn M j ∘ e
    Continuous g ∧ Monotone g ∧ Injective (g ∘ e.symm ∘ lift) := by
  let g := CutMeshPlanarNormalCuffAngularLength.cuffAngle a c hac ∘ sectorTurn M j ∘ e
  have hcomp : Continuous (sectorTurn M j ∘ lift) := (sectorTurn_continuous M j).comp hc
  have hinj : Injective (sectorTurn M j ∘ lift) := (sectorTurn_strictMono M j).injective.comp hi
  have hslot := (G4AnnulusCuffSlotCompression.cuffAngle_closed_slot a c hac i
    (sectorTurn M j ∘ lift) hcomp hinj hI).1.isEmbedding.injective
  refine ⟨(CutMeshPlanarNormalCuffAngularLength.cuffAngle_continuous a c hac).comp
    ((sectorTurn_continuous M j).comp e.continuous),
    (CutMeshPlanarNormalCuffAngularLength.cuffAngle_monotone a c hac).comp
      (sectorTurn_affineChart_strictMono M j e he).monotone, ?_⟩
  intro t u h
  apply hslot
  change g (e.symm (lift t)) = g (e.symm (lift u)) at h
  change CutMeshPlanarNormalCuffAngularLength.cuffAngle a c hac (sectorTurn M j (e (e.symm (lift t)))) =
    CutMeshPlanarNormalCuffAngularLength.cuffAngle a c hac (sectorTurn M j (e (e.symm (lift u)))) at h
  simpa only [Function.comp_apply, e.apply_symm_apply] using h

end Bolza.G4AnnulusSectorCuffInterval
