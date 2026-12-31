/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutBankStrata
public import Bolza.TorusTwoHoledCutBankCoordinates

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutAngularBankPartition

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshCellRealization
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutMarkedClipping TorusTwoHoledCutCompatibleCore
open TorusTwoHoledCutLabelledFan TorusTwoHoledCutCoherentFaces TorusTwoHoledCutBankStrata
open TorusTwoHoledCutSimplexLabels TorusTwoHoledCutBankCoordinates
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {D : Core A} {k : Fin D.count} {m : ℕ}
variable {G : Fin m → C(FaceDomain, D.piece k)}

def bankMarks (N : Numbering G) (q : Fin n × Bool) : Set UnitAddCircle :=
  bankPoint A q ⁻¹' (range fun a => (vertexPoint N a).val)

def bankEdge (N : Numbering G) (q : Fin n × Bool) (a : Fin N.e) : Set UnitAddCircle :=
  bankPoint A q ⁻¹' ((Subtype.val : D.piece k → X.carrier) '' (edgeMap N a '' positiveWeights))

theorem bankMarks_finite (N : Numbering G) (q : Fin n × Bool) : (bankMarks N q).Finite :=
  (finite_range fun a => (vertexPoint N a).val).preimage (bankPoint_injective A q).injOn

variable {o : ℍ} {P : MarkedClipping c o} {d : ℕ} {C : CompatibleCore A} {F : ClosedFaces C P d}

theorem iUnion_bankEdge (H : Coherence F) (k : Fin C.core.count) (E : Fin m ≃ SideFace F k)
    (N : Numbering (fun j => sideMap F k (E j))) (q : Fin n × Bool) (hq : C.core.incident q = k)
    (hvertex : ∀ p r, cornerImage (fun j => sideMap F k (E j)) p ∉
      openEdge (fun j => sideMap F k (E j)) r) :
    (⋃ a, bankEdge N q a) = (bankMarks N q)ᶜ := by
  ext θ
  constructor
  · intro h hm
    obtain ⟨a, ha⟩ := mem_iUnion.mp h
    obtain ⟨b, hb⟩ := hm
    obtain ⟨p, hp⟩ := (N.vertex.symm b).property
    change cornerImage (fun j => sideMap F k (E j)) p = vertexPoint N b at hp
    obtain ⟨y, hy, he⟩ := ha
    have hy' : y = vertexPoint N b := Subtype.ext (he.trans hb.symm)
    have ho : cornerImage (fun j => sideMap F k (E j)) p ∈
        openEdge (fun j => sideMap F k (E j)) (TorusTwoHoledCutSimplexLabels.representative N a) := by
      rw [hp, ← hy']
      exact hy
    exact hvertex p (TorusTwoHoledCutSimplexLabels.representative N a) ho
  · intro h
    rcases bank_covered_by_vertices_edges H E N q hq
        (show bankPoint A q θ ∈ bank A q from mem_range_self θ) with hm | he
    · exact (h hm).elim
    · obtain ⟨a, ha⟩ := mem_iUnion.mp he
      exact mem_iUnion.mpr ⟨a, ha⟩

theorem bankEdge_disjoint (N : Numbering G) (q : Fin n × Bool)
    (hss : ∀ p r, (openEdge G p ∩ openEdge G r).Nonempty → openEdge G p = openEdge G r) :
    Pairwise fun a b => Disjoint (bankEdge N q a) (bankEdge N q b) := by
  intro a b hab
  apply disjoint_left.mpr
  intro θ ha hb
  obtain ⟨x, hx, he⟩ := ha
  obtain ⟨y, hy, hf⟩ := hb
  have hxy : x = y := Subtype.ext (he.trans hf.symm)
  have hm : x ∈ openEdge G (TorusTwoHoledCutSimplexLabels.representative N b) := by
    rw [hxy]
    exact hy
  have hs := hss (TorusTwoHoledCutSimplexLabels.representative N a)
    (TorusTwoHoledCutSimplexLabels.representative N b) ⟨x, hx, hm⟩
  have hval := (representative_image N a).symm.trans (hs.trans (representative_image N b))
  exact hab (N.edge.symm.injective (Subtype.ext hval))

end Bolza.TorusTwoHoledCutAngularBankPartition
