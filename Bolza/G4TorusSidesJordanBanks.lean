/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesReturnSpan
public import Bolza.PeakTriple.SectorDisk
import Bolza.PaperSkeleton.Straightening.CrosscutSeparation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesJordanBanks

open Set Metric Topology TauCeti
open G4TorusSidesReturnSpan
open PeakTriple.SectorDisk (MarkedDisk jordan_disk)

/-- Two embedded spans with the same two ends, and no other common
points, are the marked banks of a planar Jordan disk. -/
theorem span_union_isJordanCurve (F G : C(ℝ, ℂ))
    (hiF : Function.Injective F) (hiG : Function.Injective G)
    {s t u v : ℝ} (hst : s ≠ t) (h₀ : F s = G u) (h₁ : F t = G v)
    (hmeet : F '' uIcc s t ∩ G '' uIcc u v = {F s, F t}) :
    IsJordanCurve (F '' uIcc s t ∪ G '' uIcc u v) := by
  let p := spanPath F s t
  let q : Path (F s) (F t) := (spanPath G u v).cast h₀ h₁
  have huv : u ≠ v := fun he => hst (hiF (h₀.trans ((congrArg G he).trans h₁.symm)))
  have hq : range q = G '' uIcc u v := range_spanPath G u v
  have hp : range p = F '' uIcc s t := range_spanPath F s t
  have hiq : Function.Injective q := injective_spanPath G hiG huv
  rw [← hp, ← hq] at hmeet ⊢
  exact isJordanCurve_range_union_range_of_inter_eq_pair
    (injective_spanPath F hiF hst) hiq hmeet

/-- Read the hull of the banks as a compact region with the original
marked boundary. -/
theorem filledHull_marked_banks {J : Set ℂ} (hJ : IsJordanCurve J) :
    IsCompact (filledHull J) ∧ frontier (filledHull J) = J ∧
      Nonempty (MarkedDisk (filledHull J) J) :=
  ⟨Metric.isCompact_of_isClosed_isBounded hJ.isClosed.isClosed_filledHull
    (isBounded_filledHull.mpr hJ.isCompact.isBounded), hJ.frontier_filledHull,
    jordan_disk hJ⟩

end Bolza.G4TorusSidesJordanBanks
