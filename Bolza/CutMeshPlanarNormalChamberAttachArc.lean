/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalBandAttachment
public import Bolza.CutMeshPlanarNormalChamberPatchPieces
public import Bolza.CutMeshPlanarNormalFrontierArcOverlap
import Mathlib.Topology.Order.DenselyOrdered

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalChamberAttachArc

open Set Metric Topology
open PaperSkeleton.BersDraft.HyperellipticQuotientSphereTwoCells (Disk)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (leftPoint rightPoint)
open CutMeshPlanarNormalBandAttachment CutMeshPlanarNormalBandPatchMap
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalBandHalfPatches CutMeshPlanarNormalLevelWindow
open CutMeshPlanarNormalChamberPatchPieces CutMeshPlanarNormalSphereDisks
open CutMeshPlanarNormalSphereCapInversion

private theorem closed_contains_arc {x y : ℂ} (a : Path x y) {S : Set ℂ} (hS : IsClosed S)
    (h : a '' Ioo (0 : unitInterval) 1 ⊆ S) : ∀ t, a t ∈ S := by
  have hcl : closure (Ioo (0 : unitInterval) 1) ⊆ a ⁻¹' S :=
    closure_minimal (fun _ ht => h (mem_image_of_mem a ht)) (hS.preimage a.continuous)
  intro t
  apply hcl
  rw [closure_Ioo (show (0 : unitInterval) ≠ 1 from
    fun he => zero_ne_one (congrArg Subtype.val he))]
  exact t.property

private theorem exists_halfBand_homeomorph {p q : ℂ} {r : ℝ}
    (F : (LevelInterval r × unitInterval) ≃ₜ ↥(closedBand p q r)) (b : Bool) :
    ∃ H : (LevelInterval r × unitInterval) ≃ₜ ↥(halfBand F b),
      ∀ x, (H x).val = (halfBandDisk F b x).val := by
  let h (x : LevelInterval r × unitInterval) : ↥(halfBand F b) :=
    ⟨(halfBandDisk F b x).val, (halfBandDisk_range F b) ▸ mem_range_self x⟩
  have hc : Continuous h := (continuous_subtypeVal.comp (halfBandDisk_continuous F b)).subtype_mk _
  have hi : Function.Injective h := by
    intro x y he
    have hv := congrArg (fun z : ↥(halfBand F b) => z.val) he
    have hh : halfBandDisk F b x = halfBandDisk F b y := Subtype.ext hv
    obtain ⟨ht, hu⟩ := (halfBandDisk_fibre F b b x y).mp hh
    exact Prod.ext ht (hu.elim And.right fun hz => hz.1.trans hz.2.symm)
  have hs : Function.Surjective h := by
    intro z
    obtain ⟨t, ht⟩ := (show z.val ∈ range (fun x => (halfBandDisk F b x).val) by
      rw [halfBandDisk_range]; exact z.property)
    exact ⟨t, Subtype.ext ht⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective h ⟨hi, hs⟩) hc, fun _ => rfl⟩

variable {ι : Type} {p q : ι → ℂ} {r : ι → ℝ}
variable (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
variable (hF : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1)

/-- Lift a closed labelled chamber arc to the source of the band
attachment, retaining every point of its parameter and its two ends. -/
theorem exists_chamber_arc_attachment (s : ι → Bool) {x y : ℂ} (a : Path x y)
    (ha : Function.Injective a) (k : Option (ι × Bool))
    (hk : a '' Ioo (0 : unitInterval) 1 ⊆ frontierPiece F s k) :
    ∃ f : unitInterval → BandAttachment F, Continuous f ∧ Function.Injective f ∧
      ∀ t, attachedBandMap F hF (f t) = includeComplex (a t) := by
  have hAll := closed_contains_arc a (frontierPiece_closed F s k) hk
  have hco : Function.Injective includeComplex := fun _ _ h => OnePoint.coe_eq_coe.mp h
  suffices ∃ f : unitInterval → BandAttachment F, Continuous f ∧
      ∀ t, attachedBandMap F hF (f t) = includeComplex (a t) by
    obtain ⟨f, hf, hfa⟩ := this
    exact ⟨f, hf, fun t u h => ha (hco ((hfa t).symm.trans
      ((congrArg (attachedBandMap F hF) h).trans (hfa u)))), hfa⟩
  rcases k with _ | ⟨i, b⟩
  · let B (t : unitInterval) : Disk := ⟨a t, sphere_subset_closedBall (hAll t)⟩
    have hc : Continuous B := a.continuous.subtype_mk _
    refine ⟨fun t => leftPoint _ _ (B t),
      continuous_quot_mk.comp (continuous_inl.comp hc), fun t => ?_⟩
    exact roundSphereBack_eq_front_on_rim (B t) (hAll t)
  · obtain ⟨H, hH⟩ := exists_halfBand_homeomorph (F i) b
    let L (t : unitInterval) : LevelInterval (r i) × unitInterval :=
      H.symm ⟨a t, (hAll t).1⟩
    have hL : Continuous L := H.symm.continuous.comp (a.continuous.subtype_mk _)
    let f (t : unitInterval) : BandAttachment F := rightPoint _ _ ⟨i, b, L t⟩
    refine ⟨f, continuous_quot_mk.comp (continuous_inr.comp
      (continuous_sigmaMk.comp (continuous_const.prodMk hL))), fun t => ?_⟩
    have he : (H (L t)).val = a t := congrArg Subtype.val (H.apply_symm_apply ⟨a t, (hAll t).1⟩)
    exact congrArg includeComplex ((hH (L t)).symm.trans he)

/-- A lifted chamber arc meeting the back disk is read there by the
single existing attached source point. -/
theorem attachedBand_back_exact (a : BandAttachment F) (y : Disk) :
    attachedBandMap F hF a = roundSphereBack y ↔ a = leftPoint _ _ y := by
  refine Quot.inductionOn a ?_
  rintro (z | x)
  · constructor
    · intro h
      have he : z = y := round_back_injective h
      exact congrArg (leftPoint _ _) he
    · intro h
      exact congrArg (attachedBandMap F hF) h
  · constructor
    · intro h
      obtain ⟨hd, he⟩ := (attachedBand_back_fibre F hF x y).mp h
      rcases x with ⟨i, b, t, u⟩
      change u = 0 at hd
      subst u
      exact (Quot.sound (r := PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment.attachRelation
        (bandPatchPoint F ∘ outerSide) (outerSide (w := r))) ⟨⟨i, b, t⟩,
        congrArg Sum.inl he, rfl⟩).symm
    · intro h
      exact congrArg (attachedBandMap F hF) h

end Bolza.CutMeshPlanarNormalChamberAttachArc
