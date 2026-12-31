/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalBandWindowMatch
public import Bolza.CutMeshPlanarNormalRimPasting
public import Bolza.CutMeshPlanarNormalActualChambers
public import Bolza.HyperbolicPants.DiskExtension

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalActualRimSync

open Set Metric Topology
open ThinPartFermi (Plane)
open PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshDualTree PaperSkeleton.BersDraft.CutMeshSideAdapter
open PaperSkeleton.BersDraft.CutMeshSideData PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment
open PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedTransport
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder PaperSkeleton.BersDraft.CutTopologyCutCore
open PaperSkeleton.BersDraft.CutTopologyCWInputs PaperSkeleton.BersDraft.CutTopologyCoreEuler
open CutMeshPlanarNormalRim CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalRimEndpoints
open CutMeshPlanarNormalMarkedCircle CutMeshPlanarNormalCircleChords CutMeshPlanarNormalChordLine
open CutMeshPlanarNormalActualChambers CutMeshPlanarNormalBandWindowMatch CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalRimPasting

private theorem extend_two_slot_families {J S T : Type*} (p q : J → S)
    (hp : Function.Injective p) (hq : Function.Injective q) (hpq : ∀ i j, p i ≠ q j)
    (l r : J → T) (fallback : T) :
    ∃ f : S → T, (∀ i, f (p i) = l i) ∧ (∀ i, f (q i) = r i) ∧
      ∀ s, s ∉ range p → s ∉ range q → f s = fallback := by
  classical
  let f (s : S) : T :=
    if h : ∃ i, p i = s then l (Classical.choose h)
    else if h : ∃ i, q i = s then r (Classical.choose h)
    else fallback
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i
    have h : ∃ j, p j = p i := ⟨i, rfl⟩
    unfold f
    rw [dif_pos h, hp (Classical.choose_spec h)]
  · intro i
    have hn : ¬ ∃ j, p j = q i := by rintro ⟨j, h⟩; exact hpq j i h
    have h : ∃ j, q j = q i := ⟨i, rfl⟩
    unfold f
    rw [dif_neg hn, dif_pos h, hq (Classical.choose_spec h)]
  · intro s hp' hq'
    change ¬ (∃ i, p i = s) at hp'
    change ¬ (∃ i, q i = s) at hq'
    unfold f
    rw [dif_neg hp', dif_neg hq']

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}
variable {C : CutCore A} {k : Fin C.count} {K : PieceCW C k}

/-- The same rim homeomorphism matches both sides of every actual forest
band to the common original window. It extends over the marked disk. -/
theorem exists_synchronized_forest_rim (T : SideMeshData C k K)
    {removed : Finset (Fin T.e)} (D : DualTree T.mesh Finset.univ removed)
    (hχ : eulerCount K.complex = -1) (hb : C.boundaryCount k = 3) :
    let J := {a : Fin T.e // a ∈ forestEdges T.mesh removed}
    ∃ (E : TreeCut T.cells removed ≃ₜ Disk)
      (hE : ∀ x : TreeCut T.cells removed, (E x).val ∈ sphere (0 : Plane) 1 ↔
        x ∈ retainedRim T.cells removed)
      (p q : J → RetainedSlot T.mesh removed) (r : J → ℝ)
      (B : ∀ i : J, BandWindowMatch T.cells E hE (p i) (q i) (r i))
      (G : Rim ≃ₜ Rim) (H : Disk ≃ₜ Disk),
      (∀ i, p i ≠ q i ∧ slotLabel (p i) = i.val ∧ slotLabel (q i) = i.val) ∧
      (∀ z : Rim, H (rimPoint z) = rimPoint (G z)) ∧
      (∀ s : RetainedSlot T.mesh removed, ∀ t : unitInterval, (t = 0 ∨ t = 1) →
        G (rimSlot T.cells E hE s (edgeInterval.symm t)) = rimSlot T.cells E hE s (edgeInterval.symm t)) ∧
      (∀ s : RetainedSlot T.mesh removed, slotLabel s ∈ T.mesh.boundaryEdges → ∀ t : unitInterval,
        G (rimSlot T.cells E hE s (edgeInterval.symm t)) = rimSlot T.cells E hE s (edgeInterval.symm t)) ∧
      (∀ (i : J) (t : LevelInterval (B i).width),
        G (rimSlot T.cells E hE (p i) (edgeInterval.symm ((B i).leftParam t))) =
          rimSlot T.cells E hE (p i) (edgeInterval.symm (windowParameter ((B i).levels t))) ∧
        G (rimSlot T.cells E hE (q i) (edgeInterval.symm ((B i).rightParam t))) =
          rimSlot T.cells E hE (q i) (edgeInterval.symm (windowParameter ((B i).levels t)))) ∧
      let m := roundPoint ∘ circleMidpoint T.cells E hE
      Pairwise fun i j => Disjoint (closedBand (m (p i)) (m (q i)) (B i).width)
        (closedBand (m (p j)) (m (q j)) (B j).width) := by
  let J := {a : Fin T.e // a ∈ forestEdges T.mesh removed}
  have hEuler : (T.v : ℤ) - (T.e : ℤ) + (T.f : ℤ) + (C.boundaryCount k : ℤ) = 2 := by
    rw [← sideEuler_eq T, hχ, hb] <;> rfl
  obtain ⟨E, hE, p, q, r, hpair, hr, hslice, hdis⟩ := exists_actual_chamber_bands T D hχ hb
  let m := roundPoint ∘ circleMidpoint T.cells E hE
  have hlabelP (i : J) : slotLabel (p i) ∈ forestEdges T.mesh removed := by
    rw [(hpair i).2.1]
    exact i.property
  let B (i : J) : BandWindowMatch T.cells E hE (p i) (q i) (r i) := Classical.choice
    (exists_band_window_match T.cells D hEuler E hE (p i) (q i) (hpair i).1
      ((hpair i).2.1.trans (hpair i).2.2.symm) (hlabelP i) (hr i)
      (fun t ht => hslice i t (abs_le.mpr ht)))
  have hp : Function.Injective p := fun i j h =>
    Subtype.ext ((hpair i).2.1.symm.trans ((congrArg slotLabel h).trans (hpair j).2.1))
  have hq : Function.Injective q := fun i j h =>
    Subtype.ext ((hpair i).2.2.symm.trans ((congrArg slotLabel h).trans (hpair j).2.2))
  have hsep (i j : J) : p i ≠ q j := by
    intro h
    have hij : i = j := Subtype.ext ((hpair i).2.1.symm.trans ((congrArg slotLabel h).trans (hpair j).2.2))
    subst j
    exact (hpair i).1 h
  let V := {g : unitInterval ≃ₜ unitInterval // g 0 = 0 ∧ g 1 = 1}
  let l (i : J) : V := ⟨(B i).leftMap, (B i).left_zero, (B i).left_one⟩
  let s (i : J) : V := ⟨(B i).rightMap, (B i).right_zero, (B i).right_one⟩
  obtain ⟨F, hl, hs, hfree⟩ := extend_two_slot_families p q hp hq hsep l s (⟨Homeomorph.refl _, rfl, rfl⟩ : V)
  let g (z : RetainedSlot T.mesh removed) : unitInterval ≃ₜ unitInterval := (F z).val
  have hleft (i : J) : g (p i) = (B i).leftMap := congrArg Subtype.val (hl i)
  have hright (i : J) : g (q i) = (B i).rightMap := congrArg Subtype.val (hs i)
  obtain ⟨G, hG⟩ := exists_rim_homeomorph_of_slot_reparametrizations T.cells D E hE g
    (fun z => (F z).property.1) (fun z => (F z).property.2)
  have hsub (i : J) : closedBand (m (p i)) (m (q i)) (B i).width ⊆ closedBand (m (p i)) (m (q i)) (r i) := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    change |chordSide (m (p i)) (m (q i)) z| ≤ r i
    have hz' : |chordSide (m (p i)) (m (q i)) z| ≤ (B i).width := hz.2
    exact hz'.trans (B i).le_width
  refine ⟨E, hE, p, q, r, B, G, HyperbolicPants.DiskExtension.extend G, hpair, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    exact Subtype.ext (HyperbolicPants.DiskExtension.extend_boundary G z)
  · intro z t ht
    rw [hG]
    rcases ht with rfl | rfl
    · rw [show g z 0 = 0 from (F z).property.1]
    · rw [show g z 1 = 1 from (F z).property.2]
  · intro z hz t
    have hpz : z ∉ range p := by
      rintro ⟨i, rfl⟩
      exact (mem_forestEdges.mp (hlabelP i)).2 hz
    have hqz : z ∉ range q := by
      rintro ⟨i, rfl⟩
      have hf : slotLabel (q i) ∈ forestEdges T.mesh removed := by
        rw [(hpair i).2.2]
        exact i.property
      exact (mem_forestEdges.mp hf).2 hz
    rw [hG, show g z = Homeomorph.refl _ from congrArg Subtype.val (hfree z hpz hqz)] <;> rfl
  · intro i t
    constructor
    · rw [hG, hleft, (B i).left_match]
    · rw [hG, hright, (B i).right_match]
  · exact fun i j hij => (hdis hij).mono (hsub i) (hsub j)

end Bolza.CutMeshPlanarNormalActualRimSync
