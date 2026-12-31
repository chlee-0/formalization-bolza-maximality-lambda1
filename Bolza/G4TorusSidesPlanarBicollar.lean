/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesPlanarAnnularChart
public import Bolza.G4TorusSidesCollarSide
public import Bolza.G4TorusSidesCylinderOppositeBands
import all Bolza.G4TorusSidesBicollarSewing
import Bolza.G4TorusSidesSewBands
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesPlanarBicollar

open Set Topology
open PaperSkeleton.BersDraft
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder (Radial)
open G4TorusSidesPlanarAnnularChart G4TorusSidesCylinderOppositeBands
open G4TorusSidesAnnulusBank G4TorusSidesBandHeight G4TorusSidesSewBands
open G4TorusSidesBicollarSewing (insideHeight insideHeight_range insideHeight_openEmbedding)

private theorem open_midlevel_chart {Y : Type*} [TopologicalSpace Y]
    {f : Y → ℂ} {A : Set Y} (hf : IsOpenEmbedding f)
    (E : unitInterval × UnitAddCircle ≃ₜ A) :
    ∃ F : Radial × UnitAddCircle → Y, IsOpenEmbedding F ∧
      range (fun θ : UnitAddCircle => F (CutTopologyCuffCylinder.center, θ)) =
        level E (height false 1) := by
  let F : Radial × UnitAddCircle → Y := fun u => (E (insideHeight u.1, u.2)).val
  have he : IsEmbedding F := IsEmbedding.subtypeVal.comp
    (E.isEmbedding.comp (insideHeight_openEmbedding.prodMap IsOpenEmbedding.id).isEmbedding)
  have hR : range F = interior A := by
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact (mem_interior_iff_of_open_plane_chart hf E (insideHeight p.1, p.2)).mpr
        (insideHeight_range.subset (mem_range_self p.1))
    · intro hy
      let z : A := ⟨y, interior_subset hy⟩
      have hx : (E (E.symm z)).val ∈ interior A := by rwa [E.apply_symm_apply]
      have hs := (mem_interior_iff_of_open_plane_chart hf E (E.symm z)).mp hx
      obtain ⟨s, hs'⟩ := insideHeight_range.symm.subset hs
      refine ⟨(s, (E.symm z).2), ?_⟩
      change (E (insideHeight s, (E.symm z).2)).val = y
      rw [hs']
      exact congrArg Subtype.val (E.apply_symm_apply z)
  refine ⟨F, ⟨he, hR.symm ▸ isOpen_interior⟩, ?_⟩
  have hm : insideHeight CutTopologyCuffCylinder.center = height false 1 := by
    apply Subtype.ext
    change (1 / 4 : ℝ) * (0 + 2) = (1 + 0) / 2
    norm_num
  change range (fun θ : UnitAddCircle => (E (insideHeight CutTopologyCuffCylinder.center, θ)).val) = _
  rw [hm] <;> rfl

/-- Opposite compact annuli around a trace in the cyclic cylinder
give an open bicollar with that exact trace as its core. -/
theorem exists_bicollar_between_banks {A B S : Set (ℝ × UnitAddCircle)} {a b : ℝ}
    {f : ℝ × UnitAddCircle → ℂ} (hf : IsOpenEmbedding f)
    (C : unitInterval × UnitAddCircle ≃ₜ A) (D : unitInterval × UnitAddCircle ≃ₜ B)
    (hd : a < b) (hS : ∀ z ∈ S, a < z.1 ∧ z.1 < b)
    (hA : IsCompact A) (hB : IsCompact B)
    (hC₀ : level C 0 = {a} ×ˢ (univ : Set UnitAddCircle)) (hC₁ : level C 1 = S)
    (hD₀ : level D 0 = S)
    (hFA : frontier A = S ∪ ({a} ×ˢ (univ : Set UnitAddCircle)))
    (hFB : frontier B = S ∪ ({b} ×ˢ (univ : Set UnitAddCircle))) :
    ∃ F : Radial × UnitAddCircle → ℝ × UnitAddCircle, IsOpenEmbedding F ∧
      range (fun θ : UnitAddCircle => F (CutTopologyCuffCylinder.center, θ)) = S := by
  have hC : frontier A = level C 0 ∪ level C 1 := by rw [hFA, hC₀, hC₁, union_comm]
  have hs := intersection_eq_trace C hd hS hA hB hC hFA hFB
  obtain ⟨E, he, _⟩ := sew_bands C D (hs.trans hC₁.symm) (hs.trans hD₀.symm)
  obtain ⟨F, hF, hcore⟩ := open_midlevel_chart hf E
  exact ⟨F, hF, hcore.trans ((he 1).trans hC₁)⟩

end Bolza.G4TorusSidesPlanarBicollar
