/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutTwoBankWeights
public import Bolza.TorusSideHandleLoopWitness
public import Bolza.TorusSideHandleSlotOrientation
import Bolza.TorusSideHandleFaceCover

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutTwoBankWinding

open Set Topology
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open TorusTwoHoledCutTwoBankWeights
open TorusSideHandleFaceCover TorusSideHandleSlotOrientation TorusSideHandleFaceRamps
open TorusSideHandleCirclePasting TorusSideHandleLoopWitness TorusSideHandleRelativeMap

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] {C : Set Y} {v e f b : ℕ}
variable {K : CWComplex (univ : Set ↥C)} {M : SurfaceMesh v e f b}

/-- The nonseparating cut's relative circle map detects one embedded loop.
Both banks are sent to zero, so the map extends over the removed collar. -/
theorem exists_winding_on_two_bank_mesh (R : CellRealization K M) (hb : b = 2)
    (hχ : (v : ℤ) - e + f = -2) (hclosed : IsClosed C)
    (hfront : ∀ x ∈ frontier C, ∃ a ∈ M.boundaryEdges, ∃ t : EdgeDomain,
      (R.edgeMap a t).val = x)
    (hcover : ∀ x : C, ∃ q t, R.faceMap q t = x)
    (sense : Fin f → ℤ) (hsense : ∀ q, sense q ^ 2 = 1)
    (hpaired : ∀ a ∉ M.boundaryEdges, ∀ p q : Fin f × Fin 3,
      p ∈ edgeSlots M.faceEdge a → q ∈ edgeSlots M.faceEdge a → p ≠ q →
      faceSlotSign R sense p + faceSlotSign R sense q = 0) :
    ∃ (y : Y) (p : Path y y) (F : C(Y, UnitAddCircle)) (Q : C(unitInterval, ℝ)),
      range p ⊆ C ∧ InjOn p {t : unitInterval | (t : ℝ) < 1} ∧
      (∀ x ∉ C, F x = 0) ∧ (∀ t, (Q t : UnitAddCircle) = F (p t)) ∧ Q 1 = Q 0 + 1 := by
  subst b
  obtain ⟨O, hdir⟩ := exists_slotOrientation_of_paired_slots R sense hsense hpaired
  obtain ⟨tree, a, w, htree, ha, hunit, hzero, hbank, hw⟩ := exists_two_bank_weight M O hχ
  have hnz (q : Fin f) : sense q ≠ 0 := by
    intro hz
    have h := hsense q
    simp [hz] at h
  obtain ⟨G, hverts, hedge⟩ :=
    exists_circle_map_of_closed_weights R O sense hnz (fun q i => hdir (q, i)) w hw hcover
  have hG (x : C) (hx : x.val ∈ frontier C) : G x = 0 := by
    obtain ⟨d, hd, t, he⟩ := hfront x.val hx
    have h : R.edgeMap d t = x := Subtype.ext he
    rw [← h, hedge, hbank d hd]
    simp [edgeRamp]
  obtain ⟨F, hF, hFout⟩ := exists_extend_circle_zero hclosed G hG
  have htreeZero (d : Fin e) (hd : d ∈ tree) (t : EdgeDomain) : G (R.edgeMap d t) = 0 := by
    rw [hedge, hzero d hd]
    simp [edgeRamp]
  have hramp (t : EdgeDomain) : G (R.edgeMap a t) = edgeRamp 1 t := by
    rw [hedge, hunit]
  obtain ⟨y, P, Q, hP, hQ, hd⟩ := exists_winding_loop_of_edge_ramp R tree htree a ha
    G hverts htreeZero hramp
  let p := P.map continuous_subtypeVal
  have hp (t : unitInterval) : p t = (P t).val := rfl
  refine ⟨y.val, p, F, Q, ?_, ?_, hFout, ?_, hd⟩
  · rintro _ ⟨t, rfl⟩
    exact (P t).property
  · intro s hs t ht he
    exact hP hs ht (Subtype.val_injective (show (P s).val = (P t).val from he))
  · intro t
    rw [hp, hF, hQ]

end Bolza.TorusTwoHoledCutTwoBankWinding
