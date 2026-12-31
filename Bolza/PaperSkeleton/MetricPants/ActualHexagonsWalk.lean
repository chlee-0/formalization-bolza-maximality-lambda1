/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.ActualHexagonsClosure
public import Bolza.PaperSkeleton.MetricPants.LabelledSeamWalk

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ActualHexagonsWalk

open Set Topology Model Theta HyperbolicPants.Gluing
open MetricPants.ActualCollars MetricPants.CutCollarLift MetricPants.SeamLiftData
open MetricPants.SeamComplementCover MetricPants.SeamChamberOrbits MetricPants.ActualLiftedSeamChambers
open MetricPants.LabelledSeamWalk MetricPants.ActualHexagonsClosure
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}

structure LiftedWalk (D : PantsDecomposition X l) (b : Bool) (z : ℍ)
    (Ω : Set ℍ) (v : Fin 6 → BaseCut D b z) (e : Fin 6 → unitInterval → BaseCut D b z) where
  edge : Fin 6 → C(unitInterval, ClosedPiece D b z)
  projects_edge : ∀ j t, project D b z (edge j t) = e j t
  start_projects : ∀ j, project D b z (edge j 0) = v j
  joins : ∀ j, edge j 1 = edge (j + 1) 0
  on_frontier : ∀ j t, (edge j t).val ∈ frontier Ω
  covers : ∀ x ∈ frontier Ω, ∃ j t, (edge j t).val = x

variable {Ω : Set ℍ} {v : Fin 6 → BaseCut D b z}
variable {e : Fin 6 → unitInterval → BaseCut D b z}

def LiftedWalk.path (W : LiftedWalk D b z Ω v e) (j : Fin 6) : C(unitInterval, ℍ) :=
  ⟨fun t => (W.edge j t).val, continuous_subtypeVal.comp (W.edge j).continuous⟩

def LiftedWalk.vertex (W : LiftedWalk D b z Ω v e) (j : Fin 6) : ℍ := W.path j 0

theorem LiftedWalk.vertex_injective (W : LiftedWalk D b z Ω v e)
    (hv : Function.Injective v) : Function.Injective W.vertex := by
  intro i j h
  have he : W.edge i 0 = W.edge j 0 := Subtype.ext h
  exact hv ((W.start_projects i).symm.trans ((congrArg (project D b z) he).trans (W.start_projects j)))

theorem LiftedWalk.path_injective (W : LiftedWalk D b z Ω v e)
    (j : Fin 6) (he : Function.Injective (e j)) : Function.Injective (W.path j) := by
  intro s t h
  have hst : W.edge j s = W.edge j t := Subtype.ext h
  exact he ((W.projects_edge j s).symm.trans
    ((congrArg (project D b z) hst).trans (W.projects_edge j t)))

theorem liftWalk (S : Fin 3 → SeamLift A b z) (u : ClosedPiece D b z)
    {V : Set (BaseCut D b z)} (hp : projects D b z (chamber S u.val) = V)
    (K : ClosureSection D b z (chamber S u.val) V)
    (hec : ∀ j, Continuous (e j)) (hes : ∀ j, e j 0 = v j)
    (hee : ∀ j, e j 1 = v (j + 1))
    (hin : ∀ j t, e j t ∈ closure V \ V)
    (hout : ∀ x ∈ closure V \ V, ∃ j t, e j t = x) :
    Nonempty (LiftedWalk D b z (chamber S u.val) v e) := by
  let Ω := chamber S u.val
  have hopen : IsOpen Ω := (liftedCutDomain_open S).connectedComponentIn
  let E : Fin 6 → C(unitInterval, ClosedPiece D b z) :=
    fun j => K.lift.comp ⟨fun t => ⟨e j t, (hin j t).1⟩, (hec j).subtype_mk _⟩
  have hproj (j : Fin 6) (t : unitInterval) : project D b z (E j t) = e j t :=
    K.right_inv ⟨e j t, (hin j t).1⟩
  have hcl (j : Fin 6) (t : unitInterval) : (E j t).val ∈ closure Ω :=
    K.into_closure ⟨e j t, (hin j t).1⟩
  refine ⟨⟨E, hproj, fun j => (hproj j 0).trans (hes j), ?_, ?_, ?_⟩⟩
  · intro j
    apply K.inj (hcl j 1) (hcl (j + 1) 0)
    exact (hproj j 1).trans ((hee j).trans
      ((hes (j + 1)).symm.trans (hproj (j + 1) 0).symm))
  · intro j t
    rw [frontier, hopen.interior_eq]
    refine ⟨hcl j t, fun h => (hin j t).2 ?_⟩
    rw [← hproj j t, ← hp]
    exact ⟨E j t, h, rfl⟩
  · intro w hw
    rw [frontier, hopen.interior_eq] at hw
    have hsub : closure Ω ⊆ ClosedPiece D b z :=
      closure_minimal (chamber_subset_closedPiece S u.val) isClosed_closure
    let x : ClosedPiece D b z := ⟨w, hsub hw.1⟩
    have hx : project D b z x ∈ closure V \ V := by
      refine ⟨project_mem_closure S u.val hp x hw.1, ?_⟩
      rw [← hp]
      rintro ⟨y, hy, hyx⟩
      have heq : y = x := K.inj (subset_closure hy) hw.1 hyx
      have hy' : y.val ∈ Ω := hy
      rw [heq] at hy'
      exact hw.2 hy'
    obtain ⟨j, t, h⟩ := hout (project D b z x) hx
    exact ⟨j, t, congrArg Subtype.val (K.inj (hcl j t) hw.1 ((hproj j t).trans h))⟩

end Bolza.PaperSkeleton.MetricPants.ActualHexagonsWalk
