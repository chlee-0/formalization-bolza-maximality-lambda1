/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutNumberedBankContainment
public import Bolza.TorusTwoHoledCutBankCycles
import Bolza.TorusTwoHoledCutBankArcTopology

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutActualBankCycles

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshCellRealization
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutCompatibleCore TorusTwoHoledCutMarkedClipping
open TorusTwoHoledCutLabelledFan TorusTwoHoledCutCoherentFaces TorusTwoHoledCutSimplexLabels
open TorusTwoHoledCutBankCoordinates TorusTwoHoledCutAngularBankPartition
open TorusTwoHoledCutBankArcTopology TorusTwoHoledCutNumberedBankContainment TorusTwoHoledCutBankCycles
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {o : ℍ} {P : MarkedClipping c o} {d : ℕ} {C : CompatibleCore A}
variable {L : ClosedFaces C P d} {k : Fin C.core.count}

theorem exists_actual_bank_gaps (H : Coherence L) {m : ℕ} (E : Fin m ≃ SideFace L k)
    (N : Numbering (fun j => sideMap L k (E j))) (q : Fin n × Bool)
    (hq : C.core.incident q = k)
    (hvertex : ∀ p r, cornerImage (fun j => sideMap L k (E j)) p ∉
      openEdge (fun j => sideMap L k (E j)) r)
    (hss : ∀ p r, (openEdge (fun j => sideMap L k (E j)) p ∩
      openEdge (fun j => sideMap L k (E j)) r).Nonempty →
      openEdge (fun j => sideMap L k (E j)) p = openEdge (fun j => sideMap L k (E j)) r) :
    ∃ B : BankGaps N q, range B.edge = {a | (bankEdge N q a).Nonempty} := by
  classical
  let S := bankMarks N q
  let I := {a : Fin N.e // (bankEdge N q a).Nonempty}
  let U (e : I) := bankEdge N q e.val
  have hv (θ : S) : ∃ a, (vertexPoint N a).val = bankPoint A q θ.val := θ.property
  choose v hv_point using hv
  have hsat := numbered_bank_saturation H E N q
  have hc := iUnion_bankEdge H k E N q hq hvertex
  have hd := bankEdge_disjoint N q hss
  have hcover : (⋃ e : I, U e) = Sᶜ := by
    ext θ
    constructor
    · intro h
      obtain ⟨e, he⟩ := mem_iUnion.mp h
      exact hc.le (mem_iUnion.mpr ⟨e.val, he⟩)
    · intro h
      obtain ⟨a, ha⟩ := mem_iUnion.mp (hc.symm.le h)
      exact mem_iUnion.mpr ⟨⟨a, θ, ha⟩, ha⟩
  have he (e : I) : (fun t : EdgeDomain => (edgeMap N e.val t).val) '' positiveWeights =
      bankPoint A q '' U e := by
    have hi := (bankEdge_image N q e.val (hsat e.val e.property)).symm
    simpa only [image_image, Function.comp_def] using hi
  obtain ⟨B, hB⟩ := exists_bank_gaps_of_arc_partition N q S (bankMarks_finite N q)
    (bankMarks_nonempty N q hc hsat) v hv_point (fun e : I => e.val) U
    (fun e => bankEdge_isOpen N q e.val hc hd)
    (fun e => bankEdge_isPreconnected N q e.val (hsat e.val e.property))
    (fun e => e.property) (fun _ _ hn => hd (fun he => hn (Subtype.ext he))) hcover he
  refine ⟨B, hB.trans ?_⟩
  ext a
  constructor
  · rintro ⟨b, rfl⟩
    exact b.property
  · intro ha
    exact ⟨⟨a, ha⟩, rfl⟩

end Bolza.TorusTwoHoledCutActualBankCycles
