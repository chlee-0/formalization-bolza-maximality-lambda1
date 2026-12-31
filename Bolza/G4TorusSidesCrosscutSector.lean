/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesCrosscutRim
public import Bolza.PeakTriple.SectorDisk

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesCrosscutSector

open Set Metric TauCeti
open G4TorusSidesCrosscutRim
open PeakTriple.SectorDisk (jordan_disk extend_rim)

variable {x y : ℂ}

/-- Use the two closed Jordan disk charts to extend the same marked rim
replacement across this side of the cut. -/
theorem exists_sector_replacement (p q a : Path x y)
    (hp : p.IsCrosscut (ball (0 : ℂ) 1)) (hq : q.IsCrosscut (ball (0 : ℂ) 1))
    (hai : Function.Injective a) (ha : range a ⊆ Rim) :
    ∃ F : filledHull (range p ∪ range a) ≃ₜ filledHull (range q ∪ range a),
      (∀ (t : unitInterval) (h : p t ∈ filledHull (range p ∪ range a)), (F ⟨p t, h⟩).val = q t) ∧
      ∀ (t : unitInterval) (h : a t ∈ filledHull (range p ∪ range a)), (F ⟨a t, h⟩).val = a t := by
  obtain ⟨P⟩ := jordan_disk (hp.isJordanCurve_range_union_range_of_subset_sphere hai ha)
  obtain ⟨Q⟩ := jordan_disk (hq.isJordanCurve_range_union_range_of_subset_sphere hai ha)
  obtain ⟨e, he, hb⟩ := exists_rim_replacement p q a hp hq hai ha
  obtain ⟨F, hF⟩ := extend_rim P Q e
  exact ⟨F, fun t _ => (hF ⟨p t, Or.inl (mem_range_self t)⟩).trans (he t),
    fun t _ => (hF ⟨a t, Or.inr (mem_range_self t)⟩).trans (hb t)⟩

end Bolza.G4TorusSidesCrosscutSector
