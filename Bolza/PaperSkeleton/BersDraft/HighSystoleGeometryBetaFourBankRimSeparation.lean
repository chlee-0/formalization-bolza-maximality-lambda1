/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankRetainedRim
import Bolza.G4AnnulusCuffSlotSeparation
import Bolza.G4AnnulusMixedSlotSeparation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankRimSeparation

open Set Metric Model Geodesics
open CutMeshDualTree CutMeshEqualityPantsEdgeInterval CutMeshEqualityPantsCircleInterval
open CutMeshIncidenceCounts TorusTwoHoledCutMeshCore
open CutMeshPlanarNormalBandWindowMatch CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalForestWindows CutMeshPlanarNormalNormalizedChamberDisk
open G4AnnulusCuffSlotSeparation G4AnnulusForestSlotCoordinates G4AnnulusForestSlotSeparation
open G4AnnulusMixedSlotSeparation G4AnnulusNormalizedRadialSide G4AnnulusSectorTurn G4AnnulusSlotIncidence
open HighSystoleGeometryBetaFourBankActualDisk HighSystoleGeometryBetaFourBankChambers
open HighSystoleGeometryBetaFourBankOriginalCuffRim HighSystoleGeometryBetaFourBankRetainedRim
open HighSystoleGeometryBetaFourBankTailCoordinates

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val} {D : Pieces c₀ α} {k : Fin D.count}
variable {T : PieceMesh D k} {removed : Finset (Fin T.e)}
variable {B : FourBankChambers T removed} {F : FourBankRectangles B}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : FourBankChamberOrders B F} {capped : FourBankChamberIndex B → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}
variable {N : NormalizedChamberDisk A g hm}

private theorem cuff_compressed_injective (mark : ∀ i, FourBankCuffRim N i) (i : BoundaryIndex T.mesh) :
    Function.Injective (g (cuffSector mark i) ∘ (mark i.1).param i.2) := by
  intro s t he
  apply ((mark i.1).closed_arc i.2).injective
  exact (radialSide_contact_same N (cuffSector mark i) 0 _ 0 _).mpr
    ⟨rfl, Or.inl ⟨rfl, Or.inr he⟩⟩

private theorem cuff_arcs_separated (mark : ∀ i, FourBankCuffRim N i)
    (hc : ∀ i l, Continuous ((mark i).param l)) (hcap : ∀ i, capped (fourBankChamberLabel B i) = true)
    (i j : BoundaryIndex T.mesh) (hne : cuffRimSlot mark i ≠ cuffRimSlot mark j)
    {x y : unitInterval} (h₀ : x ≠ 0) (h₁ : x ≠ 1) :
    radialSide N (cuffSector mark i) ((mark i.1).param i.2 x) 0 ≠
      radialSide N (cuffSector mark j) ((mark j.1).param j.2 y) 0 := by
  intro he
  have hk := radialSide_contact_sector N he
  let l := cuffSector mark i
  let w := (mark j.1).param j.2
  have hread (t : unitInterval) :
      ((orders l.1).chart (circlePoint (A.angleChart l (w t)).val)).val =
        roundSlot T.cells B.disk B.rim (cuffRimSlot mark j) (edgeInterval.symm t) := by
    change ((orders (cuffSector mark i).1).chart
      (circlePoint (A.angleChart (cuffSector mark i) (w t)).val)).val = _
    rw [hk]
    exact (mark j.1).outer_trace j.2 t
  have hsep := open_cuffSlots_separated N l (hcap i.1) (mark i.1).left (mark i.1).right
    (mark i.1).lt i.2 ((mark i.1).param i.2) w T.cells B.disk B.rim _ _ hne
    ((mark i.1).compression ((mark i.1).sector i.2)) (hc i.1 i.2) (cuff_compressed_injective mark i)
    ((mark i.1).angle_range i.2) ((mark i.1).outer_trace i.2) hread (t := y) h₀ h₁
  exact hsep (he.trans (congrArg (fun a => radialSide N a (w y) 0) hk.symm))

private theorem forest_rim_index_eq (d : ForestLabel T removed → Bool) (p q : WindowSide T removed)
    (h : p.1 = q.1) (hb : forestRimBit d p = forestRimBit d q) : p = q := by
  obtain ⟨i, b⟩ := p
  obtain ⟨j, c⟩ := q
  change i = j at h
  subst j
  have he : b = c := by
    cases b <;> cases c <;> cases hi : d i <;> simp_all [forestRimBit]
  exact congrArg (fun b => (i, b)) he

/-- Two distinct original retained slots only meet at their endpoints in
the normalized rim. This checks all forest and cuff combinations. -/
theorem four_bank_retained_arc_open_separated (tree : DualTree T.mesh Finset.univ removed)
    (mark : ∀ i, FourBankCuffRim N i) (hc : ∀ i l, Continuous ((mark i).param l))
    (hcap : ∀ i, capped (fourBankChamberLabel B i) = true) (hg : ∀ j, Continuous (g j))
    (d : ForestLabel T removed → Bool) (W : ∀ i b, ForestSlot N i b (B.window i).levels)
    (s t : CutMeshPlanarNormalBridgeRim.RetainedSlot T.mesh removed) (hne : s ≠ t)
    (x y : unitInterval) (h₀ : x ≠ 0) (h₁ : x ≠ 1) :
    fourBankRetainedArc tree mark d W s x ≠ fourBankRetainedArc tree mark d W t y := by
  let e := fourBankRetainedSlotEquiv tree mark
  have hi : e.symm s ≠ e.symm t := fun h => hne (e.symm.injective h)
  change indexedRimArc mark d W (e.symm s) x ≠ indexedRimArc mark d W (e.symm t) y
  generalize e.symm s = a at hi ⊢
  generalize e.symm t = b at hi ⊢
  have hforest (p : WindowSide T removed) :
      bankLevel B p x ≠ 0 ∧ bankLevel B p x ≠ 1 :=
    ⟨fun h => h₀ ((bankLevel B p).injective (h.trans (bankLevel_zero B p).symm)),
      fun h => h₁ ((bankLevel B p).injective (h.trans (bankLevel_one B p).symm))⟩
  rcases a with p | i <;> rcases b with q | j
  · intro he
    obtain ⟨h, hb⟩ := forestSlot_contact_of_open (W p.1 (forestRimBit d p))
      (W q.1 (forestRimBit d q)) (hforest p).1 (hforest p).2 he
    exact hi (congrArg Sum.inl (forest_rim_index_eq d p q h hb))
  · intro he
    exact (forestSlot_inner_contact (W p.1 (forestRimBit d p)) (cuffSector mark j)
      ((mark j.1).param j.2 y) he).elim (hforest p).1 (hforest p).2
  · exact open_cuffSlot_ne_forestSlot (W q.1 (forestRimBit d q)) (cuffSector mark i)
      (hcap i.1) ((mark i.1).param i.2) ((hg _).comp (hc i.1 i.2))
      (cuff_compressed_injective mark i) h₀ h₁
  · exact cuff_arcs_separated mark hc hcap i j
      (fun h => hi (e.injective (show e (Sum.inr i) = e (Sum.inr j) from h))) h₀ h₁

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankRimSeparation
