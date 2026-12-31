/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesPlanarBicollar
public import Bolza.G4AmbientBridgeCylinder
import Bolza.G4TorusSidesTranslatedCylinderBand
import Bolza.G4AmbientBridgePolar
import all Bolza.G4AnnulusBanks

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesLiftedBicollar

open Set Topology Bolza.G4AmbientBridgeCylinder
open Bolza.G4AmbientBridgePolar (polar PuncturedPlane)
open Bolza.G4TorusSidesAnnulusBank Bolza.G4TorusSidesPlanarBicollar
open Bolza.G4TorusSidesTranslatedCylinderBand (exists_band_at_level)
open Bolza.G4AnnulusBanks (reverseInterval)
open Bolza.PaperSkeleton.BersDraft
open Bolza.PaperSkeleton.BersDraft.CutTopologyCuffCylinder (Radial)

/-- The two horizontal levels can be chosen beyond the extrema of
the embedded lifted trace. The two bands then sew to an open cyclic
bicollar of the actual trace. -/
theorem exists_lifted_bicollar {z : Cylinder} (Q : Path z z)
    (hq : InjOn Q {t : unitInterval | (t : ℝ) < 1})
    (he : ¬ Q.Homotopic (Path.refl z)) :
    ∃ F : Radial × UnitAddCircle → Cylinder, IsOpenEmbedding F ∧
      range (fun θ : UnitAddCircle => F (CutTopologyCuffCylinder.center, θ)) = range Q := by
  let S := range Q
  have hc := (isCompact_range Q.continuous).image (continuous_fst : Continuous (Prod.fst : Cylinder → ℝ))
  have hn : (Prod.fst '' S).Nonempty := ⟨(Q 0).1, mem_image_of_mem _ (mem_range_self 0)⟩
  obtain ⟨a, ha, hmin⟩ := hc.exists_isLeast hn
  obtain ⟨b, _, hmax⟩ := hc.exists_isGreatest hn
  let l := a - 1
  let r := b + 1
  have hS : ∀ u ∈ S, l < u.1 ∧ u.1 < r := fun u hu =>
    ⟨(sub_lt_self _ zero_lt_one).trans_le (hmin (mem_image_of_mem Prod.fst hu)),
      (hmax (mem_image_of_mem Prod.fst hu)).trans_lt (lt_add_of_pos_right _ zero_lt_one)⟩
  have hlr : l < r := (sub_lt_self _ zero_lt_one).trans
    ((hmax ha).trans_lt (lt_add_of_pos_right _ zero_lt_one))
  obtain ⟨A, C, hA, hC₀, hC₁, hFA⟩ := exists_band_at_level Q hq he l
    (fun t => (hS (Q t) (mem_range_self t)).1.ne.symm)
  obtain ⟨B, D, hB, hD₀, _, hFB⟩ := exists_band_at_level Q hq he r
    (fun t => (hS (Q t) (mem_range_self t)).2.ne)
  let C' := (reverseInterval.prodCongr (Homeomorph.refl UnitAddCircle)).trans C
  have hC'₀ : level C' 0 = {l} ×ˢ (univ : Set UnitAddCircle) := by
    rw [← hC₁]
    unfold level
    apply congrArg range
    funext θ
    change (C (unitInterval.symm 0, θ)).val = _
    rw [unitInterval.symm_zero]
  have hC'₁ : level C' 1 = range Q := by
    rw [← hC₀]
    unfold level
    apply congrArg range
    funext θ
    change (C (unitInterval.symm 1, θ)).val = _
    rw [unitInterval.symm_one]
  have hP : IsOpenEmbedding ((Subtype.val : PuncturedPlane → ℂ) ∘ polar) :=
    isClosed_singleton.isOpen_compl.isOpenEmbedding_subtypeVal.comp polar.isOpenEmbedding
  exact exists_bicollar_between_banks hP C' D hlr hS hA hB hC'₀ hC'₁ hD₀ hFA hFB

end Bolza.G4TorusSidesLiftedBicollar
