/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesCrosscutGlue

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusCrosscutCoordinates

open Set Metric TauCeti
open G4TorusSidesCrosscutRim

private theorem inverse_in_open_disk (J : Disk ≃ₜ Disk)
    (hfix : ∀ z : Disk, z.val ∈ Rim → J z = z)
    (z : Disk) (hz : z.val ∈ ball (0 : ℂ) 1) :
    (J.symm z).val ∈ ball (0 : ℂ) 1 := by
  apply mem_ball.mpr
  apply lt_of_le_of_ne (mem_closedBall.mp (J.symm z).property)
  intro he
  have hf := hfix (J.symm z) (mem_sphere.mpr he)
  have hr : z = J.symm z := (J.apply_symm_apply z).symm.trans hf
  exact (ne_of_lt (mem_ball.mp hz)) (by rw [hr]; exact he)

/-- A rim-fixed coordinate change pulls a crosscut back to a crosscut
with its given endpoints and parameter. -/
theorem exists_pullback_crosscut (J : Disk ≃ₜ Disk)
    (hfix : ∀ z : Disk, z.val ∈ Rim → J z = z)
    {a b : ℂ} (q : Path a b) (hq : q.IsCrosscut (ball (0 : ℂ) 1)) :
    ∃ (v : Path a b) (hv : v.IsCrosscut (ball (0 : ℂ) 1)),
      ∀ t : unitInterval, (J ⟨v t, cut_subset_disk hv (mem_range_self t)⟩).val = q t := by
  obtain ⟨hi, ha, hb, hinter⟩ := Path.isCrosscut_def.mp hq
  rw [frontier_ball (0 : ℂ) one_ne_zero] at ha hb
  let qD (t : unitInterval) : Disk := ⟨q t, cut_subset_disk hq (mem_range_self t)⟩
  have hqD : Continuous qD := q.continuous.subtype_mk _
  have hsrc : (qD 0).val = a := q.source
  have htgt : (qD 1).val = b := q.target
  have hf₀ := hfix (qD 0) (hsrc.symm ▸ ha)
  have hf₁ := hfix (qD 1) (htgt.symm ▸ hb)
  have hs₀ : J.symm (qD 0) = qD 0 :=
    (congrArg J.symm hf₀).symm.trans (J.symm_apply_apply (qD 0))
  have hs₁ : J.symm (qD 1) = qD 1 :=
    (congrArg J.symm hf₁).symm.trans (J.symm_apply_apply (qD 1))
  let v : Path a b :=
    ⟨⟨fun t => (J.symm (qD t)).val, continuous_subtypeVal.comp (J.symm.continuous.comp hqD)⟩,
      (congrArg (fun w : Disk => w.val) hs₀).trans hsrc,
      (congrArg (fun w : Disk => w.val) hs₁).trans htgt⟩
  have hv : v.IsCrosscut (ball (0 : ℂ) 1) := by
    apply Path.isCrosscut_def.mpr
    rw [frontier_ball (0 : ℂ) one_ne_zero]
    refine ⟨?_, ha, hb, ?_⟩
    · intro s t h
      exact hi (congrArg (fun w : Disk => w.val) (J.symm.injective (Subtype.ext h)))
    · intro t ht
      exact inverse_in_open_disk J hfix (qD t) (hinter ht)
  refine ⟨v, hv, fun t => ?_⟩
  have he : (⟨v t, cut_subset_disk hv (mem_range_self t)⟩ : Disk) = J.symm (qD t) :=
    Subtype.ext rfl
  exact congrArg (fun w : Disk => w.val) ((congrArg J he).trans (J.apply_symm_apply (qD t)))

end Bolza.G4AnnulusCrosscutCoordinates
