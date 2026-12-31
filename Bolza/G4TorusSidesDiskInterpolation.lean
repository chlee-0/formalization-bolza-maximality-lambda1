/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesCrosscutRim
import Mathlib.Analysis.Convex.Topology

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesDiskInterpolation

open Set Metric Topology
open G4TorusSidesCrosscutRim

/-- Interpolation stays in the same closed disk. -/
def diskMix (s : unitInterval) (u v : Disk) : Disk :=
  ⟨(1 - (s : ℝ)) • u.val + (s : ℝ) • v.val,
    convex_closedBall (0 : ℂ) 1 u.property v.property (sub_nonneg.mpr s.property.2)
      s.property.1 (sub_add_cancel 1 (s : ℝ))⟩

theorem diskMix_continuous :
    Continuous (fun w : unitInterval × (Disk × Disk) => diskMix w.1 w.2.1 w.2.2) := by
  have hs : Continuous (fun w : unitInterval × (Disk × Disk) => (w.1 : ℝ)) :=
    continuous_subtypeVal.comp continuous_fst
  have hu : Continuous (fun w : unitInterval × (Disk × Disk) => w.2.1.val) :=
    continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)
  have hv : Continuous (fun w : unitInterval × (Disk × Disk) => w.2.2.val) :=
    continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)
  exact (((continuous_const.sub hs).smul hu).add (hs.smul hv)).subtype_mk _

theorem diskMix_zero (u v : Disk) : diskMix 0 u v = u := by
  apply Subtype.ext
  change (1 - (0 : ℝ)) • u.val + (0 : ℝ) • v.val = u.val
  simp

theorem diskMix_one (u v : Disk) : diskMix 1 u v = v := by
  apply Subtype.ext
  change (1 - (1 : ℝ)) • u.val + (1 : ℝ) • v.val = v.val
  simp

theorem diskMix_self (s : unitInterval) (u : Disk) : diskMix s u u = u := by
  apply Subtype.ext
  change (1 - (s : ℝ)) • u.val + (s : ℝ) • u.val = u.val
  rw [← add_smul, sub_add_cancel, one_smul]

end Bolza.G4TorusSidesDiskInterpolation
