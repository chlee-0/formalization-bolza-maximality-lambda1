/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesJordanBanks
public import Bolza.G4AmbientBridgeCylinder
import Bolza.PaperSkeleton.Straightening.CrosscutLift

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesUniversalReturn

open Set Topology TauCeti PaperSkeleton.Model PaperSkeleton.ClosedGeodesics
open PaperSkeleton.Straightening.CrosscutLift (lift_add_int)
open PaperSkeleton.MetricPants.FermiStrips (chart)
open G4AmbientBridgeCylinder
open G4TorusSidesJordanBanks
open scoped UpperHalfPlane

variable {X : Surface} {g : X.group}

/-- A cylindrical hit on the selected lifted trace is a hit on the
real-line lift before passing to the cyclic quotient. -/
theorem mem_range_of_cylinder_hit (a : AxisData X g) (G : ℝ → ℍ)
    (hG : ∀ t : ℝ, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t))
    {y : ℍ} (hy : cylinderPoint a y ∈ range (cylinderPoint a ∘ G)) :
    y ∈ range G := by
  obtain ⟨t, ht⟩ := hy
  obtain ⟨n, hn⟩ := (cylinderPoint_fibres a (G t) y).mp ht
  exact ⟨t + (n : ℝ), (lift_add_int G hG t n).trans hn.symm⟩

/-- Develop the upper half-plane as the entire plane, so the filled
hull of a Jordan return remains in the development. -/
def planeDevelopment (a : AxisData X g) : ℍ ≃ₜ ℂ :=
  (chart a).symm.trans Complex.equivRealProdCLM.toHomeomorph.symm

/-- A checked cyclic return develops to a Jordan rim in the
universal cover, with both banks marked in the development. -/
theorem exists_planar_banks_of_cyclic_return (a : AxisData X g) (G H : C(ℝ, ℍ))
    (hiG : Function.Injective G) (hiH : Function.Injective H)
    (hG : ∀ t : ℝ, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t))
    {s t : ℝ} (hst : s < t)
    (hs : cylinderPoint a (H s) ∈ range (cylinderPoint a ∘ G))
    (ht : cylinderPoint a (H t) ∈ range (cylinderPoint a ∘ G))
    (hgap : ∀ r ∈ Ioo s t, cylinderPoint a (H r) ∉ range (cylinderPoint a ∘ G)) :
    ∃ u v : ℝ, u ≠ v ∧ G u = H s ∧ G v = H t ∧
      let P := (planeDevelopment a ∘ G) '' uIcc u v
      let Q := (planeDevelopment a ∘ H) '' Icc s t
      P ∩ Q = {planeDevelopment a (G u), planeDevelopment a (G v)} ∧
        IsJordanCurve (P ∪ Q) ∧
        Nonempty (PeakTriple.SectorDisk.MarkedDisk (filledHull (P ∪ Q)) (P ∪ Q)) := by
  obtain ⟨u, hu⟩ := mem_range_of_cylinder_hit a G hG hs
  obtain ⟨v, hv⟩ := mem_range_of_cylinder_hit a G hG ht
  have huv : u ≠ v := by
    intro he
    exact hst.ne (hiH (hu.symm.trans ((congrArg G he).trans hv)))
  let e := planeDevelopment a
  let F : C(ℝ, ℂ) := ⟨e ∘ G, e.continuous.comp G.continuous⟩
  let K : C(ℝ, ℂ) := ⟨e ∘ H, e.continuous.comp H.continuous⟩
  have hpair : F '' uIcc u v ∩ K '' Icc s t = {F u, F v} := by
    ext z
    constructor
    · rintro ⟨⟨i, _, hi⟩, ⟨j, hj, hjz⟩⟩
      have he : G i = H j := e.injective (hi.trans hjz.symm)
      by_cases hjs : j = s
      · left
        exact hjz.symm.trans ((congrArg K hjs).trans (congrArg e hu).symm)
      by_cases hjt : j = t
      · right
        exact hjz.symm.trans ((congrArg K hjt).trans (congrArg e hv).symm)
      exact (hgap j ⟨lt_of_le_of_ne hj.1 (Ne.symm hjs), lt_of_le_of_ne hj.2 hjt⟩
        ⟨i, congrArg (cylinderPoint a) he⟩).elim
    · rintro (h | h)
      · have he : z = F u := h
        exact ⟨⟨u, left_mem_uIcc, he.symm⟩,
          ⟨s, ⟨le_rfl, hst.le⟩, (congrArg e hu).symm.trans he.symm⟩⟩
      · have he : z = F v := h
        exact ⟨⟨v, right_mem_uIcc, he.symm⟩,
          ⟨t, ⟨hst.le, le_rfl⟩, (congrArg e hv).symm.trans he.symm⟩⟩
  have hJ := span_union_isJordanCurve F K (e.injective.comp hiG) (e.injective.comp hiH)
    huv (congrArg e hu) (congrArg e hv) (by rwa [uIcc_of_le hst.le])
  rw [uIcc_of_le hst.le] at hJ
  exact ⟨u, v, huv, hu, hv, hpair, hJ, (filledHull_marked_banks hJ).2.2⟩

end Bolza.G4TorusSidesUniversalReturn
