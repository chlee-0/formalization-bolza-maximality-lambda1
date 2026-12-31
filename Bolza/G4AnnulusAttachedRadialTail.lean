/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusSectorSideFrontier
public import Bolza.CutMeshPlanarNormalFiniteDiskAssembly
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusAttachedRadialTail

open Set Metric
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (Disk)
open CutMeshPlanarNormalFiniteDiskAssembly CutMeshPlanarNormalFiniteDiskCharts
open G4AnnulusSectorSideFrontier

variable {J B : Type} [TopologicalSpace B] {S : J → Set Plane}
variable {baseChart : B ≃ₜ Disk} {chart : ∀ j, ↥(S j) ≃ₜ Disk}

/-- A radial side remains on the common disk rim after attachment.
Its outer end is the actual attaching point, and its inner end has
radius zero in the normalized sector. -/
theorem attached_radial_tail
    (A : DiskAttachingFamily baseChart chart) (d : FamilyAttachment A ≃ₜ Disk)
    (j : J) (g : unitInterval → unitInterval) (capped : Bool)
    (hS : S j = if capped then
      {x | x.1 ∈ unitInterval ∧ (1 - x.1) * (g 0).val ≤ x.2 ∧ x.2 ≤ x.1 + (1 - x.1) * (g 1).val}
      else {x | 0 ≤ x.2 ∧ x.2 ≤ x.1 ∧ x.1 ≤ 1})
    (houter : ∀ v, (A.patchArc j v).val = (1, v.val))
    (hpatch : ∀ x : S j, (d (familyPatchPoint A j x)).val ∈ sphere (0 : Plane) 1 ↔
      x.val ∈ frontier (S j) ∧ x ∉ A.patchArc j '' openParameters)
    (u : unitInterval) (hu : u = 0 ∨ u = 1) (param : unitInterval → S j)
    (hc : Continuous param) (hrad : ∀ t, (param t).val.1 = t.val)
    (hang : ∀ t, (param t).val.2 =
      if capped then t.val * u.val + (1 - t.val) * (g u).val else t.val * u.val) :
    let tail := familyPatchPoint A j ∘ param
    Continuous tail ∧ (∀ t, (d (tail t)).val ∈ sphere (0 : Plane) 1) ∧
      tail 1 = familyBasePoint A (A.baseArc j u) := by
  have htop : param 1 = A.patchArc j u := by
    apply Subtype.ext
    rw [houter]
    apply Prod.ext
    · exact hrad 1
    · rw [hang]
      cases capped
      · change (1 : ℝ) * u.val = u.val
        ring
      · change (1 : ℝ) * u.val + (1 - 1) * (g u).val = u.val
        ring
  have hglue : familyBasePoint A (A.baseArc j u) = familyPatchPoint A j (A.patchArc j u) :=
    Quot.sound ⟨(j, u), rfl, rfl⟩
  have hp : Continuous (familyPatchPoint A j) := continuous_quot_mk.comp
    (continuous_inr.comp (continuous_sigmaMk (σ := fun k : J => ↥(S k)) (i := j)))
  refine ⟨hp.comp hc, ?_, ?_⟩
  · intro t
    apply (hpatch (param t)).mpr
    refine ⟨normalized_radial_side_mem_frontier g capped (S j) hS (param t) t u (hrad t) hu
      (hang t), ?_⟩
    rintro ⟨v, hv, he⟩
    have h₁ : (1 : ℝ) = t.val := by
      have h := congrArg (fun x : S j => x.val.1) he
      rw [houter, hrad] at h
      exact h
    have ht : t = 1 := Subtype.ext h₁.symm
    rw [ht, htop] at he
    have huv : v = u := by
      have h := congrArg (fun x : S j => x.val.2) he
      rw [houter, houter] at h
      exact Subtype.ext h
    rcases hu with rfl | rfl
    · exact hv.1 huv
    · exact hv.2 huv
  · change familyPatchPoint A j (param 1) = _
    rw [htop]
    exact hglue.symm

end Bolza.G4AnnulusAttachedRadialTail
