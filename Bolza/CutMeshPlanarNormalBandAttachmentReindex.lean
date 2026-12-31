/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalBandAttachment
public import Bolza.CutMeshPlanarNormalFiniteDiskAssembly
public import Bolza.CutMeshPlanarNormalSewing

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalBandAttachmentReindex

open Set Topology
open PaperSkeleton.BersDraft.HyperellipticQuotientSphereTwoCells (Disk)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (attachRelation leftPoint rightPoint)
open CutMeshPlanarNormalBandAttachment CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalFiniteDiskAssembly CutMeshPlanarNormalFiniteDiskCharts
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalSewing

variable {ι : Type} {p q : ι → ℂ} {r : ι → ℝ}

abbrev HalfBandBox (r : ι → ℝ) (j : ι × Bool) := LevelInterval (r j.1) × unitInterval

/-- Move the side bit from the rectangle coordinate to the patch index. -/
def bandBoxes (r : ι → ℝ) : BandPatches r ≃ₜ (Σ j : ι × Bool, HalfBandBox r j) where
  toFun v := ⟨(v.1, v.2.1), v.2.2⟩
  invFun v := ⟨v.1.1, v.1.2, v.2⟩
  left_inv := by rintro ⟨i, b, t, u⟩; rfl
  right_inv := by rintro ⟨⟨i, b⟩, t, u⟩; rfl
  continuous_toFun := by
    apply continuous_sigma_iff.mpr
    intro i
    apply continuous_prod_of_discrete_left.mpr
    intro b
    exact continuous_sigmaMk (σ := HalfBandBox r) (i := (i, b))
  continuous_invFun := by
    apply continuous_sigma_iff.mpr
    rintro ⟨i, b⟩
    change Continuous (fun v : LevelInterval (r i) × unitInterval => (⟨i, b, v⟩ : BandPatches r))
    exact (continuous_sigmaMk (σ := fun j : ι => Bool × (LevelInterval (r j) × unitInterval))
      (i := i)).comp (continuous_const.prodMk continuous_id)

def bandRepresentatives (r : ι → ℝ) :
    (Disk ⊕ BandPatches r) ≃ₜ (Disk ⊕ (Σ j : ι × Bool, HalfBandBox r j)) where
  toFun := Sum.elim Sum.inl (Sum.inr ∘ bandBoxes r)
  invFun := Sum.elim Sum.inl (Sum.inr ∘ (bandBoxes r).symm)
  left_inv := by
    intro x
    cases x with
    | inl _ => rfl
    | inr y => exact congrArg Sum.inr ((bandBoxes r).symm_apply_apply y)
  right_inv := by
    intro x
    cases x with
    | inl _ => rfl
    | inr y => exact congrArg Sum.inr ((bandBoxes r).apply_symm_apply y)
  continuous_toFun := continuous_inl.sumElim (continuous_inr.comp (bandBoxes r).continuous)
  continuous_invFun := continuous_inl.sumElim (continuous_inr.comp (bandBoxes r).symm.continuous)

variable {D : Disk ≃ₜ PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment.Disk}
variable {E : ∀ j : ι × Bool, HalfBandBox r j ≃ₜ
  PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment.Disk}

/-- The finite disk attachment uses the same representatives as
the band source, with the original band levels reparameterized. -/
theorem exists_band_attachment_reindex
    (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
    (P : DiskAttachingFamily D E) (e : ∀ i, unitInterval ≃ₜ LevelInterval (r i))
    (ha : ∀ (j : ι × Bool) t, P.baseArc j t = bandPatchPoint F ⟨j.1, j.2, e j.1 t, 0⟩)
    (hb : ∀ (j : ι × Bool) t, P.patchArc j t = (e j.1 t, 0)) :
    ∃ H : BandAttachment F ≃ₜ FamilyAttachment P,
      (∀ x, H (leftPoint _ _ x) = familyBasePoint P x) ∧
      (∀ (v : BandPatches r), H (rightPoint _ _ v) =
        familyPatchPoint P (v.1, v.2.1) v.2.2) := by
  let G := bandRepresentatives r
  let par (v : BandSides r) : (ι × Bool) × unitInterval :=
    ((v.1, v.2.1), (e v.1).symm v.2.2)
  have hG_right (v : BandPatches r) :
      G (Sum.inr v) = (Sum.inr ⟨(v.1, v.2.1), v.2.2⟩ :
        Disk ⊕ (Σ j, HalfBandBox r j)) := by
    change (Sum.inr (bandBoxes r v) : Disk ⊕ (Σ j, HalfBandBox r j)) = _
    rfl
  have hpar : Function.Surjective par := by
    rintro ⟨⟨i, b⟩, t⟩
    refine ⟨⟨i, b, e i t⟩, ?_⟩
    change ((i, b), (e i).symm (e i t)) = ((i, b), t)
    rw [Homeomorph.symm_apply_apply]
  have hL (v : BandSides r) :
      G (Sum.inl ((bandPatchPoint F ∘ outerSide) v)) = Sum.inl (familyBaseArc P (par v)) := by
    change Sum.inl (bandPatchPoint F (outerSide v)) = Sum.inl (P.baseArc _ _)
    rw [ha]
    change Sum.inl (bandPatchPoint F (outerSide v)) =
      Sum.inl (bandPatchPoint F ⟨v.1, v.2.1, e v.1 ((e v.1).symm v.2.2), 0⟩)
    rw [Homeomorph.apply_symm_apply] <;> rfl
  have hR (v : BandSides r) :
      G (Sum.inr (outerSide v)) = Sum.inr (familyPatchArc P (par v)) := by
    obtain ⟨i, b, t⟩ := v
    rw [hG_right]
    change (Sum.inr ⟨(i, b), (t, 0)⟩ : Disk ⊕ (Σ j, HalfBandBox r j)) =
      Sum.inr ⟨(i, b), P.patchArc (i, b) ((e i).symm t)⟩
    rw [hb, Homeomorph.apply_symm_apply]
  have hrel (x y : Disk ⊕ BandPatches r) :
      attachRelation (familyBaseArc P) (familyPatchArc P) (G x) (G y) ↔
      attachRelation (bandPatchPoint F ∘ outerSide) outerSide x y := by
    constructor
    · rintro ⟨w, hx, hy⟩
      obtain ⟨v, rfl⟩ := hpar w
      exact ⟨v, G.injective (hx.trans (hL v).symm), G.injective (hy.trans (hR v).symm)⟩
    · rintro ⟨v, rfl, rfl⟩
      exact ⟨par v, hL v, hR v⟩
  refine ⟨quotientHomeomorph G hrel, fun _ => rfl, fun v => ?_⟩
  change (Quot.mk _ (G (Sum.inr v)) : FamilyAttachment P) =
    familyPatchPoint P (v.1, v.2.1) v.2.2
  rw [hG_right] <;> rfl

end Bolza.CutMeshPlanarNormalBandAttachmentReindex
