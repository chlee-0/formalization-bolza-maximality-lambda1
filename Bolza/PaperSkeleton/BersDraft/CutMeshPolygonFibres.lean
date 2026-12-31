/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyPolygonClosedIncidence
import Bolza.PaperSkeleton.BersDraft.CutTopologyCoreFrontier

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshPolygonFibres

open Set Topology Model Geodesics
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore CutTopologyDirichletChambers
open CutTopologyPolygonBoundary CutTopologyPolygonInteriorDomain CutTopologyPolygonClosedMap
open CutTopologyPolygonClosedIncidence CutTopologyTruncation CutTopologySignedEdgeCopies
open CutTopologyCoreFrontier Straightening.Simplicity ThinPartNativeHalfspaces
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffAxes c} {D : CuffCollars c}
variable {x z w : ℍ} {C : CutCore D}
variable {hz : z ∈ cellWithoutCuffs c x} {hw : w ∈ cellWithoutCuffs c x}

private theorem signedCuffPoint_at_angle (D : CuffCollars c) (i : Fin 3) (b : Bool)
    (u : range (c i).path) (θ : UnitAddCircle)
    (h : ambientChart D i (CutTopologyCuffCylinder.center, θ) = u.val) :
    signedCuffPoint D i b u = boundaryMap D (i, b) θ := by
  have he : D.chart i (CutTopologyCuffCylinder.center, θ) =
      ⟨u.val, cuff_subset_tube D i u.property⟩ := Subtype.ext h
  unfold signedCuffPoint
  rw [← he, Homeomorph.symm_apply_apply]

theorem signedCuffPoint_injective (D : CuffCollars c) (i : Fin 3) (b : Bool) :
    Function.Injective (signedCuffPoint D i b) := by
  intro u v he
  have htrace : range (c i).path ⊆
      range (fun θ : UnitAddCircle => ambientChart D i (CutTopologyCuffCylinder.center, θ)) :=
    (D.coreTrace i).symm.le
  obtain ⟨θ, hθ⟩ := htrace u.property
  obtain ⟨φ, hφ⟩ := htrace v.property
  rw [signedCuffPoint_at_angle D i b u θ hθ, signedCuffPoint_at_angle D i b v φ hφ] at he
  have hp : (signedRadius b, θ) = (signedRadius b, φ) :=
    (ambientChart_openEmbedding D i).injective he
  exact Subtype.ext (hθ.symm.trans ((congrArg
    (fun t => ambientChart D i (CutTopologyCuffCylinder.center, t))
    (congrArg Prod.snd hp)).trans hφ))

private theorem boundary_not_mem_interior {a : Fin 3 × Bool} {y : X.carrier}
    (hy : y ∈ boundary D a) : y ∉ interior (truncatedCore D) := by
  have h : y ∈ frontier (truncatedCore D) := by
    rw [truncatedCore_frontier]
    exact mem_iUnion.mpr ⟨a, hy⟩
  exact h.2

private theorem boundary_label_eq {a b : Fin 3 × Bool} {y : X.carrier}
    (ha : y ∈ boundary D a) (hb : y ∈ boundary D b) : a = b := by
  by_contra hab
  exact Set.disjoint_left.mp (boundary_pairwise_disjoint D hab) ha hb

/-- A point of the closed map is either the compressed off-cuff point or
the signed copy of its projected cuff point. -/
theorem closedMap_interior_or_signed (F : ClosedMap (A := A) C hz)
    (hz' : coordinates z ∈ interior (weakRegion A x z)) (p : weakRegion A x z) :
    (polygonProjection p ∈ cuffComplement c ∧ F.map p ∈ interior (truncatedCore D)) ∨
      ∃ a : Fin 3 × Bool, ∃ hu : polygonProjection p ∈ range (c a.1).path,
        F.map p = signedCuffPoint D a.1 a.2 ⟨polygonProjection p, hu⟩ := by
  by_cases hp : polygonProjection p ∈ cuffComplement c
  · refine Or.inl ⟨hp, ?_⟩
    rw [F.offCuff p hp]
    exact (C.compression ⟨polygonProjection p, hp⟩).property
  · have hc : polygonProjection p ∈ ⋃ i, range (c i).path := by
      by_contra h
      exact hp h
    obtain ⟨i, hi⟩ := mem_iUnion.mp hc
    obtain ⟨P, hP, hpP⟩ := exists_signedPatch D hz hz' p i (cuff_subset_tube D i hi)
    have hiP : polygonProjection p ∈ range (c P.cuff).path := hP.symm ▸ hi
    exact Or.inr ⟨(P.cuff, P.sign), hiP, closedMap_at_cuff F P ⟨p, hpP⟩ hiP⟩

private theorem signed_mem_boundary {a : Fin 3 × Bool} {u : range (c a.1).path} :
    signedCuffPoint D a.1 a.2 u ∈ boundary D a := by
  rcases a with ⟨i, b⟩
  exact mem_range_self _

/-- On the cut, polygon points identify exactly under the deck relation
with the signed cuff labels retained. -/
theorem closedMap_eq_iff_deck_and_boundary (F : ClosedMap (A := A) C hz)
    (G : ClosedMap (A := A) C hw) (hz' : coordinates z ∈ interior (weakRegion A x z))
    (hw' : coordinates w ∈ interior (weakRegion A x w))
    (p : weakRegion A x z) (q : weakRegion A x w) :
    F.map p = G.map q ↔
      (∃ g : X.group, (g : ℍ ≃ᵢ ℍ) (polygonLift p) = polygonLift q) ∧
      (∀ a : Fin 3 × Bool, F.map p ∈ boundary D a ↔ G.map q ∈ boundary D a) := by
  have hdeck : polygonProjection p = polygonProjection q ↔
      ∃ g : X.group, (g : ℍ ≃ᵢ ℍ) (polygonLift p) = polygonLift q :=
    projection_eq_iff_deck X (polygonLift p) (polygonLift q)
  rcases closedMap_interior_or_signed F hz' p with ⟨hp, hpI⟩ | ⟨a, hp, he₁⟩
  · rcases closedMap_interior_or_signed G hw' q with ⟨hq, _⟩ | ⟨b, hq, he₂⟩
    · exact ⟨fun he => ⟨hdeck.mp ((closedMap_eq_iff_offCuff F G p q hp hq).mp he),
          fun _ => by rw [he]⟩,
        fun h => (closedMap_eq_iff_offCuff F G p q hp hq).mpr (hdeck.mpr h.1)⟩
    · have hb : G.map q ∈ boundary D b := by
        rw [he₂]
        exact signed_mem_boundary
      exact ⟨fun he => ((boundary_not_mem_interior hb) (he ▸ hpI)).elim,
        fun h => ((boundary_not_mem_interior ((h.2 b).mpr hb)) hpI).elim⟩
  · have ha : F.map p ∈ boundary D a := by
      rw [he₁]
      exact signed_mem_boundary
    rcases closedMap_interior_or_signed G hw' q with ⟨hq, hqI⟩ | ⟨b, hq, he₂⟩
    · exact ⟨fun he => ((boundary_not_mem_interior ha) (he.symm ▸ hqI)).elim,
        fun h => ((boundary_not_mem_interior ((h.2 a).mp ha)) hqI).elim⟩
    · have hb : G.map q ∈ boundary D b := by
        rw [he₂]
        exact signed_mem_boundary
      constructor
      · intro he
        have hab := boundary_label_eq ha (he.symm ▸ hb)
        subst b
        have hs := he₁.symm.trans (he.trans he₂)
        have heq := signedCuffPoint_injective D a.1 a.2 hs
        exact ⟨hdeck.mp (congrArg Subtype.val heq), fun _ => by rw [he]⟩
      · intro h
        have hab := boundary_label_eq ((h.2 a).mp ha) hb
        subst b
        exact he₁.trans ((congrArg (signedCuffPoint D a.1 a.2)
          (Subtype.ext (hdeck.mpr h.1))).trans he₂.symm)

end Bolza.PaperSkeleton.BersDraft.CutMeshPolygonFibres
