/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankPositiveForestFibre
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSectorTurnWave44
public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankClosedTurnFibre
public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankForestFibreReduction
import Mathlib.Tactic.Choose

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankZeroTurn

open Set Metric Model Geodesics
open TorusTwoHoledCutMeshCore
open CutMeshEqualityPantsDisk CutMeshEqualityPantsEdgeInterval CutMeshEqualityPantsZip
open CutMeshEqualityPantsCircleInterval CutMeshEqualityPantsSectorTurnWave44
open CutMeshEqualityPantsChamberTargets CutMeshEqualityPantsSectorTarget
open CutMeshPlanarNormalBandAttachment CutMeshPlanarNormalCuffAngularLength
open CutMeshPlanarNormalBandWindowMatch CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalFiniteDiskAssembly CutMeshPlanarNormalNormalizedChamberDisk
open CutMeshPlanarNormalSphereCapInversion
open G4AnnulusForestSlotCoordinates G4AnnulusNormalizedRadialSide G4AnnulusSlotIncidence
open HighSystoleGeometryBetaFourBankActualDisk HighSystoleGeometryBetaFourBankChambers
open HighSystoleGeometryBetaFourBankClosedTurnFibre HighSystoleGeometryBetaFourBankForestFibreReduction
open HighSystoleGeometryBetaFourBankNormalizedTreeCut HighSystoleGeometryBetaFourBankPositiveForestFibre
open HighSystoleGeometryBetaFourBankOriginalCuffRim
open HighSystoleGeometryBetaFourBankTailCoordinates (bandScore)
open PeakMarkedChart.AnnularSlit (angle angle_eq_iff)

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val} {D : Pieces c₀ α} {k : Fin D.count}
variable {T : PieceMesh D k} {removed : Finset (Fin T.e)}
variable {B : FourBankChambers T removed} {F : FourBankRectangles B}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : FourBankChamberOrders B F} {capped : FourBankChamberIndex B → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}

/-- Read the original sewn class at radius zero in the single closed
turn of a chamber. A shared outer angle gives a shared class at the
inner ends, so the readout agrees across sectors and at the slit. -/
theorem exists_four_bank_zero_turn {N : NormalizedChamberDisk A g hm}
    (hlevel : ∀ i t u, bandScore B i (F i (t, u)).val = t.val)
    (s : FourBankChamberIndex B) (J : TreeCut T.cells removed ≃ₜ N.Source)
    (d : ForestLabel T removed → Bool) (W : ∀ i b, ForestSlot N i b (B.window i).levels)
    (hslot : ∀ i b t, J (cutSide T.cells removed (fourBankHalfSlot B d i b).val (edgeInterval.symm t)) =
      (W i b).arc t) :
    ∃ H : unitInterval → ForestZip T.cells removed, H 0 = H 1 ∧
      ∀ j u, H (sectorTurn (orders s).marks j (A.angleChart ⟨s, j⟩) u) =
        Quot.mk (forestIdentification T.cells removed) (J.symm (radialSide N ⟨s, j⟩ u 0)) := by
  classical
  let θ (j : Fin ((orders s).marks.length + 1)) :=
    sectorTurn (orders s).marks j (A.angleChart ⟨s, j⟩)
  let f (j : Fin ((orders s).marks.length + 1)) (u : unitInterval) :=
    Quot.mk (forestIdentification T.cells removed) (J.symm (radialSide N ⟨s, j⟩ u 0))
  have heq (j l : Fin ((orders s).marks.length + 1)) (u v : unitInterval)
      (h : angle (θ j u) = angle (θ l v)) : f j u = f l v := by
    exact four_bank_forest_class_of_outer_angle hlevel s J d W hslot j l u v 0
      ((sectorTurn_angle (orders s).marks j (A.angleChart ⟨s, j⟩) u).symm.trans
        ((congrArg (fun a => circlePoint (orders s).marks.start + a) h).trans
          (sectorTurn_angle (orders s).marks l (A.angleChart ⟨s, l⟩) v)))
  have hcover (x : unitInterval) : ∃ j u, θ j u = x :=
    sectorTurn_cover (orders s).marks (fun j => A.angleChart ⟨s, j⟩) x
  choose sector param hparam using hcover
  let H (x : unitInterval) := f (sector x) (param x)
  refine ⟨H, ?_, ?_⟩
  · change f (sector 0) (param 0) = f (sector 1) (param 1)
    apply heq
    rw [hparam 0, hparam 1]
    exact (angle_eq_iff 0 1).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · intro j u
    change f (sector (θ j u)) (param (θ j u)) = f j u
    apply heq
    rw [hparam (θ j u)]

/-- At radius zero, the filled chamber or the common cumulative cuff
compression identifies exactly the same classes as the marked sewing
in the collision direction. The slit is read in the original circle. -/
theorem four_bank_forest_class_of_zero_contact {N : NormalizedChamberDisk A g hm}
    (hlevel : ∀ i t u, bandScore B i (F i (t, u)).val = t.val)
    (hcapped : ∀ s, capped s = true → s ∈ range (fourBankChamberLabel B))
    (mark : ∀ i, FourBankCuffRim N i)
    (cap : (ForestLabel T removed → Bool) → Set ℂ) (Q : ∀ s, ChamberTarget A g hm cap s)
    (P : N.Source → OnePoint ℂ)
    (hpatch : ∀ j x, P (familyPatchPoint N.attach j x) = includeComplex ((Q j.1).map j.2 x))
    (J : TreeCut T.cells removed ≃ₜ N.Source) (d : ForestLabel T removed → Bool)
    (W : ∀ i b, ForestSlot N i b (B.window i).levels)
    (hslot : ∀ i b t, J (cutSide T.cells removed (fourBankHalfSlot B d i b).val (edgeInterval.symm t)) =
      (W i b).arc t)
    (s : FourBankChamberIndex B) (j l : Fin ((orders s).marks.length + 1)) (u v : unitInterval)
    (he : P (radialSide N ⟨s, j⟩ u 0) = P (radialSide N ⟨s, l⟩ v 0)) :
    Quot.mk (forestIdentification T.cells removed) (J.symm (radialSide N ⟨s, j⟩ u 0)) =
      Quot.mk (forestIdentification T.cells removed) (J.symm (radialSide N ⟨s, l⟩ v 0)) := by
  obtain ⟨H, hslit, hread⟩ := exists_four_bank_zero_turn hlevel s J d W hslot
  let θ (a : Fin ((orders s).marks.length + 1)) := sectorTurn (orders s).marks a (A.angleChart ⟨s, a⟩)
  let E (a : Fin ((orders s).marks.length + 1)) := range (θ a)
  have hE (a : Fin ((orders s).marks.length + 1)) : IsClosed (E a) :=
    (isCompact_range (sectorTurn_continuous (orders s).marks a (A.angleChart ⟨s, a⟩))).isClosed
  have hcover (x : unitInterval) : x ∈ ⋃ a, E a := by
    obtain ⟨a, w, hw⟩ := sectorTurn_cover (orders s).marks (fun a => A.angleChart ⟨s, a⟩) x
    exact mem_iUnion.mpr ⟨a, w, hw⟩
  have hlocal (f : unitInterval → unitInterval)
      (h : ∀ a x y, f (θ a x) = f (θ a y) → capped s = false ∨ g ⟨s, a⟩ x = g ⟨s, a⟩ y) :
      ∀ a x y, x ∈ E a → y ∈ E a → f x = f y → H x = H y := by
    intro a x y hx hy hf
    obtain ⟨u, hu⟩ : x ∈ range (θ a) := hx
    obtain ⟨v, hv⟩ : y ∈ range (θ a) := hy
    rw [← hu, ← hv] at hf ⊢
    rw [hread a u, hread a v]
    exact congrArg (fun z : N.Source => Quot.mk (forestIdentification T.cells removed) (J.symm z))
      ((radialSide_contact_same N ⟨s, a⟩ 0 u 0 v).mpr ⟨rfl, Or.inl ⟨rfl, h a u v hf⟩⟩)
  suffices hzero : H (θ j u) = H (θ l v) from
    (hread j u).symm.trans (hzero.trans (hread l v))
  by_cases hs : capped s = true
  · obtain ⟨i, rfl⟩ := hcapped s hs
    let f := cuffAngle (mark i).left (mark i).right (mark i).lt
    have hcomp (a : Fin ((orders (fourBankChamberLabel B i)).marks.length + 1)) (w : unitInterval) :
        g ⟨fourBankChamberLabel B i, a⟩ w = f (θ a w) :=
      congrFun ((mark i).compression a) w
    simp only [radialSide, hpatch, OnePoint.coe_eq_coe] at he
    have hangle : angle (f (θ j u)) = angle (f (θ l v)) := by
      simpa [hs, hcomp] using ((Q (fourBankChamberLabel B i)).fibre j l 0 u 0 v).mp he
    exact closed_turn_class_of_equal_angle E hE hcover H hslit f
      (cuffAngle_monotone _ _ _) (cuffAngle_zero _ _ _) (cuffAngle_one _ _ _)
      (hlocal f (fun a x y h => Or.inr ((hcomp a x).trans (h.trans (hcomp a y).symm)))) hangle
  · have hf : capped s = false := by
      cases h : capped s
      · rfl
      · exact (hs h).elim
    exact closed_turn_class_of_equal_value E hE hcover H (fun _ => 0)
      (fun _ _ _ => le_rfl) (hlocal _ (fun _ _ _ _ => Or.inl hf)) (x := θ j u) (y := θ l v) rfl

/-- The pasted map on the normalized marked tree cut has precisely
the original forest fibres, on every pair of patches. -/
theorem four_bank_pasted_forest_fibre {N : NormalizedChamberDisk A g hm}
    (hlevel : ∀ i t u, bandScore B i (F i (t, u)).val = t.val)
    (hcapped : ∀ s, capped s = true → s ∈ range (fourBankChamberLabel B))
    (mark : ∀ i, FourBankCuffRim N i)
    (cap : (ForestLabel T removed → Bool) → Set ℂ) (Q : ∀ s, ChamberTarget A g hm cap s)
    (hg : ∀ j, Continuous (g j)) (P : N.Source → OnePoint ℂ)
    (hbase : ∀ x, P (familyBasePoint N.attach x) = attachedBandMap F hR x)
    (hpatch : ∀ j x, P (familyPatchPoint N.attach j x) = includeComplex ((Q j.1).map j.2 x))
    (J : TreeCut T.cells removed ≃ₜ N.Source) (d : ForestLabel T removed → Bool)
    (W : ∀ i b, ForestSlot N i b (B.window i).levels)
    (hslot : ∀ i b t, J (cutSide T.cells removed (fourBankHalfSlot B d i b).val (edgeInterval.symm t)) =
      (W i b).arc t) (x y : N.Source) :
    P x = P y ↔
      Quot.mk (forestIdentification T.cells removed) (J.symm x) =
        Quot.mk (forestIdentification T.cells removed) (J.symm y) :=
  ((four_bank_forest_fibre_iff_zero_radius hlevel hcapped mark cap Q hg P hbase hpatch J d W hslot).mpr
    (four_bank_forest_class_of_zero_contact hlevel hcapped mark cap Q P hpatch J d W hslot)) x y

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankZeroTurn
