/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesCollarSide
import Bolza.G4TorusSidesSewBands
import Bolza.G4TorusSidesBridgeFrontier
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesBicollarSewing

open Set Topology PaperSkeleton.Model
open PaperSkeleton.BersDraft
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder (Radial)
open G4TorusSidesAnnulusBank G4TorusSidesBandHeight
open G4TorusSidesCollarSide G4TorusSidesSewBands G4TorusSidesBridgeFrontier

private def insideHeight (s : Radial) : unitInterval :=
  ⟨(1 / 4 : ℝ) * (s.val + 2), by
    exact ⟨by linarith only [s.property.1], by linarith only [s.property.2]⟩⟩

private theorem insideHeight_range : range insideHeight = Ioo (0 : unitInterval) 1 := by
  ext t
  constructor
  · rintro ⟨s, rfl⟩
    change 0 < (1 / 4 : ℝ) * (s.val + 2) ∧ (1 / 4 : ℝ) * (s.val + 2) < 1
    exact ⟨by linarith only [s.property.1], by linarith only [s.property.2]⟩
  · intro ht
    have h₀ : 0 < t.val := ht.1
    have h₁ : t.val < 1 := ht.2
    let s : Radial := ⟨4 * t.val - 2, ⟨by linarith only [h₀], by linarith only [h₁]⟩⟩
    refine ⟨s, Subtype.ext ?_⟩
    change (1 / 4 : ℝ) * ((4 * t.val - 2) + 2) = t.val
    linarith

private theorem insideHeight_openEmbedding : IsOpenEmbedding insideHeight := by
  let H := (Homeomorph.addRight (2 : ℝ)).trans
    (Homeomorph.mulLeft₀ (1 / 4 : ℝ) (by norm_num))
  have hi : IsEmbedding ((Subtype.val : unitInterval → ℝ) ∘ insideHeight) :=
    (H.isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal).isEmbedding
  exact ⟨(IsEmbedding.subtypeVal.of_comp_iff).mp hi, insideHeight_range.symm ▸ isOpen_Ioo⟩

private theorem annulus_interior_iff {X : Surface} {A : Set X.carrier}
    (E : unitInterval × UnitAddCircle ≃ₜ A) (u : unitInterval × UnitAddCircle) :
    (E u).val ∈ interior A ↔ u.1 ∈ Ioo (0 : unitInterval) 1 := by
  have h := G4AnnulusRadial.mem_frontier_iff_on_bank (bridge_closed E) E (E u)
  rw [(bridge_closed E).frontier_eq, E.symm_apply_apply] at h
  constructor
  · intro hu
    have hn : ¬ (u.1 = 0 ∨ u.1 = 1) := fun h' => (h.mpr h').2 hu
    exact ⟨lt_of_le_of_ne (show (0 : unitInterval) ≤ u.1 from u.1.property.1)
      (fun he => hn (Or.inl he.symm)),
      lt_of_le_of_ne (show u.1 ≤ (1 : unitInterval) from u.1.property.2)
        (fun he => hn (Or.inr he))⟩
  · intro hu
    by_contra hn
    rcases h.mp ⟨(E u).property, hn⟩ with h₀ | h₁
    · exact hu.1.ne h₀.symm
    · exact hu.2.ne h₁

/-- Two closed half collars with a common circle seam give a cyclic
bicollar of that seam. Its image is the interior of the sewn annulus. -/
theorem exists_bicollar_of_half_bands {X : Surface} {A B : Set X.carrier}
    (C : unitInterval × UnitAddCircle ≃ₜ A) (D : unitInterval × UnitAddCircle ≃ₜ B)
    (hA : A ∩ B = level C 1) (hB : A ∩ B = level D 0) :
    ∃ F : Radial × UnitAddCircle → X.carrier,
      IsOpenEmbedding F ∧ range F = interior (A ∪ B) ∧ collarCore F = A ∩ B := by
  obtain ⟨E, hl, _⟩ := sew_bands C D hA hB
  let F : Radial × UnitAddCircle → X.carrier :=
    fun p => (E (insideHeight p.1, p.2)).val
  have he : IsEmbedding F := IsEmbedding.subtypeVal.comp
    (E.isEmbedding.comp (insideHeight_openEmbedding.prodMap IsOpenEmbedding.id).isEmbedding)
  have hr : range F = interior (A ∪ B) := by
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      have h : insideHeight p.1 ∈ Ioo (0 : unitInterval) 1 :=
        insideHeight_range.subset (mem_range_self p.1)
      exact (annulus_interior_iff E (insideHeight p.1, p.2)).mpr h
    · intro hy
      let z : (A ∪ B : Set X.carrier) := ⟨y, interior_subset hy⟩
      have hx : (E (E.symm z)).val ∈ interior (A ∪ B) := by
        rw [E.apply_symm_apply]
        exact hy
      have hs := (annulus_interior_iff E (E.symm z)).mp hx
      obtain ⟨s, hs'⟩ := insideHeight_range.symm.subset hs
      refine ⟨(s, (E.symm z).2), ?_⟩
      change (E (insideHeight s, (E.symm z).2)).val = y
      rw [hs']
      exact congrArg Subtype.val (E.apply_symm_apply z)
  refine ⟨F, ⟨he, hr.symm ▸ isOpen_interior⟩, hr, ?_⟩
  have hm : insideHeight CutTopologyCuffCylinder.center = height false 1 := by
    apply Subtype.ext
    change (1 / 4 : ℝ) * (0 + 2) = (1 + 0) / 2
    norm_num
  have hcore : collarCore F = level E (height false 1) := by
    change range (fun θ : UnitAddCircle => (E (insideHeight CutTopologyCuffCylinder.center, θ)).val) = _
    rw [hm] <;> rfl
  exact hcore.trans ((hl 1).trans hA.symm)

end Bolza.G4TorusSidesBicollarSewing
