/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.SeamChamberOrbits

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ActualHexagonsClosure

open Set Topology Model Theta
open MetricPants.ActualCollars MetricPants.LiftedSides MetricPants.CutPieceCover
open MetricPants.SeamLiftData MetricPants.ActualLiftedSeamChambers
open MetricPants.SeamComplementCover MetricPants.SeamChamberOrbits
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}

abbrev ClosedPiece (D : PantsDecomposition X l) (b : Bool) (z : ℍ) :=
  closure (piece X.val (D.side b) z)

abbrev project (D : PantsDecomposition X l) (b : Bool) (z : ℍ) :
    ClosedPiece D b z → BaseCut D b z :=
  cutProject X.val (piece X.val (D.side b) z)

/-- The inverse of the projection on a closed lifted chamber. -/
structure ClosureSection (D : PantsDecomposition X l) (b : Bool) (z : ℍ)
    (Ω : Set ℍ) (V : Set (BaseCut D b z)) where
  lift : C(closure V, ClosedPiece D b z)
  right_inv : ∀ x, project D b z (lift x) = x.val
  into_closure : ∀ x, (lift x).val ∈ closure Ω
  inj : InjOn (project D b z) (Subtype.val ⁻¹' closure Ω)

theorem chamber_subset_closedPiece (S : Fin 3 → SeamLift A b z) (w : ℍ) :
    chamber S w ⊆ ClosedPiece D b z :=
  fun _ h => subset_closure (connectedComponentIn_subset _ _ h).1

theorem closureSection (S : Fin 3 → SeamLift A b z) (u : ClosedPiece D b z)
    (hu : u.val ∈ liftedCutDomain S) {V : Set (BaseCut D b z)}
    (hp : projects D b z (chamber S u.val) = V)
    [SimplyConnectedSpace (closure V)] [LocallyPathConnectedSpace (closure V)]
    (hi : InjOn (project D b z) (Subtype.val ⁻¹' closure (chamber S u.val))) :
    Nonempty (ClosureSection D b z (chamber S u.val) V) := by
  let Ω := chamber S u.val
  let p := project D b z
  let cov := cutProject_covering X.val (piece X.val (D.side b) z)
  let g : C(Ω, ClosedPiece D b z) :=
    ⟨fun w => ⟨w.val, chamber_subset_closedPiece S u.val w.property⟩,
      continuous_subtypeVal.subtype_mk _⟩
  let r : C(Ω, closure V) :=
    ⟨fun w => ⟨p (g w), subset_closure (hp ▸
      (show p (g w) ∈ projects D b z Ω from ⟨g w, w.property, rfl⟩))⟩,
      ((cutProject_continuous X.val _).comp g.continuous).subtype_mk _⟩
  let u₀ : Ω := ⟨u.val, mem_connectedComponentIn hu⟩
  let incl : C(closure V, BaseCut D b z) := ⟨Subtype.val, continuous_subtypeVal⟩
  letI chamberPreconnected : PreconnectedSpace Ω :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
  obtain ⟨F, ⟨hF₀, hFp⟩, _⟩ := cov.existsUnique_continuousMap_lifts incl (r u₀) u rfl
  have hsection (x : closure V) : p (F x) = x.val := congrFun hFp x
  have hFg : F ∘ r = g := by
    refine cov.eq_of_comp_eq (F.continuous.comp r.continuous) g.continuous ?_ u₀ hF₀
    funext w
    exact hsection (r w)
  refine ⟨⟨F, hsection, ?_, hi⟩⟩
  have hdense : Dense (range r) := by
    intro v
    rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image (range r)]
    have he : Subtype.val '' range r = projects D b z Ω := by
      ext x
      constructor
      · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
        exact ⟨g w, w.property, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨r ⟨w.val, hw⟩, mem_range_self _, rfl⟩
    change v.val ∈ closure (Subtype.val '' range r)
    have hrange : Subtype.val '' range r = V := he.trans hp
    rw [hrange]
    exact v.property
  have hclosed : IsClosed ((fun x : closure V => (F x).val) ⁻¹' closure Ω) :=
    isClosed_closure.preimage (continuous_subtypeVal.comp F.continuous)
  intro x
  refine closure_minimal ?_ hclosed (hdense x)
  rintro _ ⟨w, rfl⟩
  have hw : (F (r w)).val = w.val := congrArg Subtype.val (congrFun hFg w)
  change (F (r w)).val ∈ closure Ω
  rw [hw]
  exact subset_closure w.property

theorem project_mem_closure (S : Fin 3 → SeamLift A b z) (w : ℍ)
    {V : Set (BaseCut D b z)} (hp : projects D b z (chamber S w) = V)
    (x : ClosedPiece D b z) (hx : x.val ∈ closure (chamber S w)) :
    project D b z x ∈ closure V := by
  let K : Set (ClosedPiece D b z) := Subtype.val ⁻¹' chamber S w
  have hK : Subtype.val '' K = chamber S w :=
    image_preimage_eq_of_subset (fun y hy => ⟨⟨y, chamber_subset_closedPiece S w hy⟩, rfl⟩)
  have hxc : x ∈ closure K := by
    rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, hK]
    exact hx
  have hc := cutProject_continuous X.val (piece X.val (D.side b) z)
  have hx' : project D b z x ∈ closure (projects D b z (chamber S w)) :=
    image_closure_subset_closure_image hc ⟨x, hxc, rfl⟩
  exact hp ▸ hx'

end Bolza.PaperSkeleton.MetricPants.ActualHexagonsClosure
