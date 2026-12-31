/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskRimFullHits

open Set TauCeti

/-- The window keeps the full lift between the two outer exits.
The old bank is interior to the sewn hull. The only remaining
rim hits lie in its two outgoing arms. -/
theorem two_hits_of_arm_hits (F : C(ℝ, ℂ)) {I J W : Set ℂ}
    (hJ : IsJordanCurve J) (hI : I ⊆ interior (filledHull J)) (hJW : J ⊆ W)
    {s t l r : ℝ} (hW : F ⁻¹' W ⊆ Ioo l r) (hpre : F ⁻¹' I = uIcc s t)
    {x y : ℂ} (hl : J ∩ (F '' Icc l (min s t)) ⊆ {x})
    (hr : J ∩ (F '' Icc (max s t) r) ⊆ {y}) :
    range F ∩ J ⊆ {x, y} := by
  rintro z ⟨⟨v, rfl⟩, hz⟩
  have hv : v ∈ Ioo l r := hW (show v ∈ F ⁻¹' W from hJW hz)
  have hno : v ∉ uIcc s t := by
    intro hv'
    exact (hJ.frontier_filledHull.symm.subset hz).2 (hI (hpre.symm.subset hv'))
  by_cases h : min s t ≤ v
  · have h' : max s t < v := lt_of_not_ge fun h' => hno ⟨h, h'⟩
    exact Or.inr (hr ⟨hz, ⟨v, ⟨h'.le, hv.2.le⟩, rfl⟩⟩)
  · exact Or.inl (mem_singleton_iff.mp (hl ⟨hz, ⟨v, ⟨hv.1.le, (lt_of_not_ge h).le⟩, rfl⟩⟩))

end Bolza.G4AmbientJointDiskRimFullHits
