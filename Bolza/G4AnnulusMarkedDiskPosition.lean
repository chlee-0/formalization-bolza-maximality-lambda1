/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusCrosscutCoordinates
public import Bolza.G4TorusSidesNativeCrosscut
public import Bolza.G4TorusSidesSupportedHomotopy

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusMarkedDiskPosition

open Set Metric TauCeti PaperSkeleton.Model
open G4TorusSidesCrosscutRim

/-- The moving trace meets the disk in one entire crosscut. A second
crosscut contains the part of the fixed trace in that same disk. -/
structure MarkedDisk {X : Surface} (P K A : Set X.carrier) where
  chart : Disk ≃ₜ A
  start : ℂ
  finish : ℂ
  fixedStart : ℂ
  fixedFinish : ℂ
  moving : Path start finish
  fixed : Path fixedStart fixedFinish
  moving_cut : moving.IsCrosscut (ball (0 : ℂ) 1)
  fixed_cut : fixed.IsCrosscut (ball (0 : ℂ) 1)
  moving_full : P ∩ A = range (fun t : unitInterval =>
    (chart ⟨moving t, cut_subset_disk moving_cut (mem_range_self t)⟩).val)
  fixed_inside : K ∩ A ⊆ range (fun t : unitInterval =>
    (chart ⟨fixed t, cut_subset_disk fixed_cut (mem_range_self t)⟩).val)

end Bolza.G4AnnulusMarkedDiskPosition
