/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakTriple.AnnularHull
import all Bolza.PeakTriple.AnnulusChart
import all Bolza.PeakTriple.SectorGluing

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnularRemainderPlanarSewing

open Set Topology TauCeti
open Bolza.PeakTriple.AnnularCut Bolza.PeakTriple.AnnularHull
open Bolza.PeakTriple.AnnulusChart
open Bolza.PeakTriple.ModelSector
open Bolza.PeakTriple.SectorGluing (hull rimPoint modelPoint exists_squares)

private theorem bank_forward {P : Cut} {i : Bool}
    (C : ∀ s, hull P i s ≃ₜ cylinderSector s)
    (hl : ∀ s t, (C s (rimPoint P i s 3 t)).val = (0, unitInterval.symm t))
    (hr : ∀ s t, (C s (rimPoint P i s 1 t)).val = (((1 / 2 : ℝ) : UnitAddCircle), t))
    (hi : hull P i false ∩ hull P i true = banks P)
    {z : ℂ} (h₀ : z ∈ hull P i false) (h₁ : z ∈ hull P i true) :
    (C false ⟨z, h₀⟩).val = (C true ⟨z, h₁⟩).val := by
  have hz : z ∈ banks P := by
    rw [← hi]
    exact ⟨h₀, h₁⟩
  rcases hz with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have ht (s : Bool) (hs : P.first.path t ∈ hull P i s) :
        (⟨P.first.path t, hs⟩ : hull P i s) = rimPoint P i s 3 (unitInterval.symm t) := by
      apply Subtype.ext
      change P.first.path t = P.first.path (unitInterval.symm (unitInterval.symm t))
      rw [unitInterval.symm_symm]
    rw [ht false h₀, ht true h₁, hl, hl]
  · have ht (s : Bool) (hs : P.second.path t ∈ hull P i s) :
        (⟨P.second.path t, hs⟩ : hull P i s) = rimPoint P i s 1 (unitInterval.symm t) := by
      apply Subtype.ext
      change P.second.path t = P.second.path (unitInterval.symm (unitInterval.symm t))
      rw [unitInterval.symm_symm]
    rw [ht false h₀, ht true h₁, hr, hr]

private theorem bank_backward {P : Cut} {i : Bool}
    (C : ∀ s, hull P i s ≃ₜ cylinderSector s)
    (hl : ∀ s t, (C s (rimPoint P i s 3 t)).val = (0, unitInterval.symm t))
    (hr : ∀ s t, (C s (rimPoint P i s 1 t)).val = (((1 / 2 : ℝ) : UnitAddCircle), t))
    {z : UnitAddCircle × unitInterval} (h₀ : z ∈ cylinderSector false) (h₁ : z ∈ cylinderSector true) :
    ((C false).symm ⟨z, h₀⟩).val = ((C true).symm ⟨z, h₁⟩).val := by
  rcases common_meridian z h₀ h₁ with hz | hz
  · have ht (s : Bool) (hs : z ∈ cylinderSector s) : (⟨z, hs⟩ : cylinderSector s) =
        C s (rimPoint P i s 3 (unitInterval.symm z.2)) := by
      apply Subtype.ext
      change z = (C s (rimPoint P i s 3 (unitInterval.symm z.2))).val
      rw [hl, unitInterval.symm_symm]
      exact Prod.ext hz rfl
    rw [ht false h₀, ht true h₁, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
    rfl
  · have ht (s : Bool) (hs : z ∈ cylinderSector s) : (⟨z, hs⟩ : cylinderSector s) =
        C s (rimPoint P i s 1 z.2) := by
      apply Subtype.ext
      change z = (C s (rimPoint P i s 1 z.2)).val
      rw [hr]
      exact Prod.ext hz rfl
    rw [ht false h₀, ht true h₁, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
    rfl

/-- Sew the two disk sectors directly in their planar development.
Both meridians retain the parameters of the original spanning paths. -/
theorem planar_annulus_of_cut (P : Cut) :
    Nonempty (unitInterval × UnitAddCircle ≃ₜ closedAnnulus P) := by
  obtain ⟨i, hj, hu, hi, _, _⟩ := closed_sectors P
  obtain ⟨G, hG⟩ := exists_squares P i hj
  choose H hH using sector_chart
  let C (s : Bool) := (G s).trans (H s)
  have hC (s j t) : C s (rimPoint P i s j t) = coordinate s (modelPoint j t) := by
    change H s (G s (rimPoint P i s j t)) = _
    rw [hG, hH]
  have hl (s t) : (C s (rimPoint P i s 3 t)).val = (0, unitInterval.symm t) := by
    rw [hC]
    exact Prod.ext (left_meridian s) (Subtype.ext rfl)
  have hr (s t) : (C s (rimPoint P i s 1 t)).val = (((1 / 2 : ℝ) : UnitAddCircle), t) := by
    rw [hC]
    exact Prod.ext (right_meridian s) (Subtype.ext rfl)
  have fwd : ∀ a b z (ha : z ∈ hull P i a) (hb : z ∈ hull P i b),
      (C a ⟨z, ha⟩).val = (C b ⟨z, hb⟩).val := by
    intro a b z ha hb
    cases a <;> cases b
    · rfl
    · exact bank_forward C hl hr hi ha hb
    · exact (bank_forward C hl hr hi hb ha).symm
    · rfl
  have bwd : ∀ a b z (ha : z ∈ cylinderSector a) (hb : z ∈ cylinderSector b),
      ((C a).symm ⟨z, ha⟩).val = ((C b).symm ⟨z, hb⟩).val := by
    intro a b z ha hb
    cases a <;> cases b
    · rfl
    · exact bank_backward C hl hr ha hb
    · exact (bank_backward C hl hr hb ha).symm
    · rfl
  have hc (s : Bool) : IsClosed (hull P i s) := (hj s).isClosed.isClosed_filledHull
  let E : (⋃ s, hull P i s) ≃ₜ (⋃ s, cylinderSector s) :=
    { toFun := paste C
      invFun := paste (fun s => (C s).symm)
      left_inv := paste_left_inv C fwd bwd
      right_inv := (paste_left_inv (fun s => (C s).symm) bwd fwd).rightInverse
      continuous_toFun := paste_continuous C hc fwd
      continuous_invFun := paste_continuous (fun s => (C s).symm) cylinderSector_closed bwd }
  have hu' : (⋃ s, hull P i s) = closedAnnulus P := by
    rw [← hu]
    ext z
    constructor
    · intro hz
      obtain ⟨s, hs⟩ := mem_iUnion.mp hz
      cases s
      · exact Or.inl hs
      · exact Or.inr hs
    · rintro (h | h)
      · exact mem_iUnion.mpr ⟨false, h⟩
      · exact mem_iUnion.mpr ⟨true, h⟩
  exact ⟨(Homeomorph.prodComm unitInterval UnitAddCircle).trans
    ((Homeomorph.Set.univ _).symm.trans
      ((Homeomorph.setCongr cylinderSector_cover.symm).trans
        (E.symm.trans (Homeomorph.setCongr hu'))))⟩

end Bolza.G4AnnularRemainderPlanarSewing
