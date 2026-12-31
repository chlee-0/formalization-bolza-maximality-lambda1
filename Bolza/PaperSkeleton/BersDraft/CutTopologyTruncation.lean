/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyCuffCylinder
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.AddCircle.Real

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyTruncation

open Set Topology Model Geodesics CutTopologyCuffCylinder

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}

def ambientChart (A : CuffCollars c) (i : Fin 3) (u : Radial × UnitAddCircle) : X.carrier :=
  (A.chart i u).val

theorem ambientChart_openEmbedding (A : CuffCollars c) (i : Fin 3) :
    IsOpenEmbedding (ambientChart A i) :=
  (A.openTube i).isOpenEmbedding_subtypeVal.comp (A.chart i).isOpenEmbedding

def removedBand (A : CuffCollars c) (i : Fin 3) : Set X.carrier :=
  ambientChart A i '' {u | |u.1.val| < 1}

theorem removedBand_open (A : CuffCollars c) (i : Fin 3) : IsOpen (removedBand A i) :=
  (ambientChart_openEmbedding A i).isOpenMap _
    (isOpen_lt (continuous_subtypeVal.comp continuous_fst).abs continuous_const)

def truncatedCore (A : CuffCollars c) : Set X.carrier := (⋃ i, removedBand A i)ᶜ

theorem truncatedCore_compact (A : CuffCollars c) : IsCompact (truncatedCore A) :=
  (isOpen_iUnion (removedBand_open A)).isClosed_compl.isCompact

def signedRadius (s : Bool) : Radial :=
  ⟨if s then 1 else -1, by cases s <;> norm_num [Radial, mem_Ioo]⟩

private theorem abs_signedRadius (s : Bool) : |(signedRadius s).val| = 1 := by
  cases s <;> norm_num [signedRadius]

private theorem signedRadius_injective : Function.Injective signedRadius := by
  intro s t h
  have he := congrArg (fun r : Radial => r.val) h
  cases s <;> cases t
  · rfl
  · norm_num [signedRadius] at he
  · norm_num [signedRadius] at he
  · rfl

def boundaryMap (A : CuffCollars c) (q : Fin 3 × Bool) (θ : UnitAddCircle) : X.carrier :=
  ambientChart A q.1 (signedRadius q.2, θ)

def boundary (A : CuffCollars c) (q : Fin 3 × Bool) : Set X.carrier := range (boundaryMap A q)

private theorem boundaryMap_mem_tube (A : CuffCollars c) (q : Fin 3 × Bool) (θ : UnitAddCircle) :
    boundaryMap A q θ ∈ A.tube q.1 := (A.chart q.1 (signedRadius q.2, θ)).property

theorem boundary_circle (A : CuffCollars c) (q : Fin 3 × Bool) :
    Nonempty (UnitAddCircle ≃ₜ boundary A q) := by
  let F : UnitAddCircle → boundary A q := fun θ => ⟨boundaryMap A q θ, mem_range_self θ⟩
  have hf : Continuous F :=
    (((ambientChart_openEmbedding A q.1).continuous).comp
      (continuous_const.prodMk continuous_id)).subtype_mk _
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨?_, ?_⟩) hf⟩
  · intro u v h
    have hboundary : boundaryMap A q u = boundaryMap A q v :=
      congrArg (fun z : boundary A q => z.val) h
    have hchart : ambientChart A q.1 (signedRadius q.2, u) =
        ambientChart A q.1 (signedRadius q.2, v) := hboundary
    have hp := (ambientChart_openEmbedding A q.1).injective hchart
    exact congrArg Prod.snd hp
  · intro z
    obtain ⟨θ, hθ⟩ := z.property
    exact ⟨θ, Subtype.ext hθ⟩

theorem boundary_subset_core (A : CuffCollars c) (q : Fin 3 × Bool) :
    boundary A q ⊆ truncatedCore A := by
  rintro _ ⟨θ, rfl⟩
  change boundaryMap A q θ ∉ ⋃ i, removedBand A i
  intro h
  obtain ⟨i, u, hu, he⟩ := mem_iUnion.mp h
  by_cases hi : i = q.1
  · subst i
    have hchart : ambientChart A q.1 u = ambientChart A q.1 (signedRadius q.2, θ) := he
    have hp := (ambientChart_openEmbedding A q.1).injective hchart
    have hρ := congrArg (fun p : Radial × UnitAddCircle => p.1.val) hp
    change |u.1.val| < 1 at hu
    rw [hρ, abs_signedRadius] at hu
    exact (lt_irrefl (1 : ℝ)) hu
  · have hx : boundaryMap A q θ ∈ A.tube i :=
      he ▸ (A.chart i u).property
    exact Set.disjoint_left.mp (A.disjointTube hi) hx (boundaryMap_mem_tube A q θ)

theorem boundary_pairwise_disjoint (A : CuffCollars c) :
    Pairwise (fun q q' => Disjoint (boundary A q) (boundary A q')) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ hne
  apply Set.disjoint_left.mpr
  rintro _ ⟨θ, rfl⟩ ⟨φ, he⟩
  by_cases hij : i = j
  · subst j
    have hchart : ambientChart A i (signedRadius t, φ) = ambientChart A i (signedRadius s, θ) := he
    have hp := (ambientChart_openEmbedding A i).injective hchart
    exact hne (Prod.ext rfl (signedRadius_injective (congrArg Prod.fst hp)).symm)
  · exact Set.disjoint_left.mp (A.disjointTube hij) (boundaryMap_mem_tube A (i, s) θ)
      (he ▸ boundaryMap_mem_tube A (j, t) φ)

end Bolza.PaperSkeleton.BersDraft.CutTopologyTruncation
