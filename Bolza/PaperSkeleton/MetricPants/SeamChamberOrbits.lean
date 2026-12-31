/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.SeamComplementCover

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.SeamChamberOrbits

open Set Topology Model Theta
open MetricPants.ActualCollars MetricPants.LiftedSides MetricPants.CutPieceCover
open MetricPants.SeamLiftData MetricPants.SeamLiftTranslate MetricPants.ActualLiftedSeamChambers
open MetricPants.SeamComplementCover
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}

abbrev chamber (S : Fin 3 → SeamLift A b z) (w : ℍ) :=
  connectedComponentIn (liftedCutDomain S) w

def projects (D : PantsDecomposition X l) (b : Bool) (z : ℍ) (U : Set ℍ) :
    Set (BaseCut D b z) :=
  cutProject X.val (piece X.val (D.side b) z) '' (Subtype.val ⁻¹' U)

private theorem translate_domain (S : Fin 3 → SeamLift A b z) (k : PieceStabilizer D b z) :
    (k.val : ℍ ≃ᵢ ℍ) '' liftedCutDomain S = liftedCutDomain S := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩
    exact translate_mem_liftedCutDomain S k hw
  · intro w hw
    refine ⟨(k.val : ℍ ≃ᵢ ℍ).symm w, ?_, (k.val : ℍ ≃ᵢ ℍ).apply_symm_apply w⟩
    exact translate_mem_liftedCutDomain S k⁻¹ hw

theorem translate_chamber (S : Fin 3 → SeamLift A b z) (k : PieceStabilizer D b z)
    {w : ℍ} (hw : w ∈ liftedCutDomain S) :
    (k.val : ℍ ≃ᵢ ℍ) '' chamber S w = chamber S ((k.val : ℍ ≃ᵢ ℍ) w) := by
  let e : ℍ ≃ᵢ ℍ := k.val
  let E := liftedCutDomain S
  have he : e '' E = E := translate_domain S k
  have hpre : e.symm '' E ⊆ E := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨u, hu, heq⟩ := he.symm ▸ hx
    rw [← heq, e.symm_apply_apply]
    exact hu
  refine Subset.antisymm ?_ ?_
  · have hconnected : IsPreconnected (e '' chamber S w) :=
      isPreconnected_connectedComponentIn.image e e.continuous.continuousOn
    refine hconnected.subset_connectedComponentIn (mem_image_of_mem _ (mem_connectedComponentIn hw)) ?_
    exact (image_mono (connectedComponentIn_subset E w)).trans he.subset
  · have H : e.symm '' chamber S (e w) ⊆ chamber S w := by
      have hconnected : IsPreconnected (e.symm '' chamber S (e w)) :=
        isPreconnected_connectedComponentIn.image e.symm e.symm.continuous.continuousOn
      refine hconnected.subset_connectedComponentIn
        ⟨e w, mem_connectedComponentIn (translate_mem_liftedCutDomain S k hw), e.symm_apply_apply w⟩ ?_
      exact (image_mono (connectedComponentIn_subset E (e w))).trans hpre
    intro x hx
    exact ⟨e.symm x, H (mem_image_of_mem _ hx), e.apply_symm_apply x⟩

private theorem projects_open {U : Set ℍ} (hU : IsOpen U) : IsOpen (projects D b z U) :=
  (cutProject_covering X.val _).isOpenMap _ (hU.preimage continuous_subtypeVal)

private theorem chamber_open (S : Fin 3 → SeamLift A b z) (w : ℍ) : IsOpen (chamber S w) :=
  (liftedCutDomain_open S).connectedComponentIn

private theorem projects_preconnected {U : Set ℍ} (hU : IsPreconnected U)
    (hsub : U ⊆ closure (piece X.val (D.side b) z)) : IsPreconnected (projects D b z U) := by
  -- Use the subtype with its induced topology to regard the projection as defined on U.
  let f : U → BaseCut D b z := fun x => cutProject X.val _ ⟨x.val, hsub x.property⟩
  haveI : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hU
  have hf : Continuous f :=
    (cutProject_continuous X.val _).comp (continuous_subtypeVal.subtype_mk _)
  have he : range f = projects D b z U := by
    ext p
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨⟨u.val, hsub u.property⟩, u.property, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨u.val, hu⟩, rfl⟩
  rw [← he]
  exact isPreconnected_range hf

private theorem projects_translate (U : Set ℍ) (k : PieceStabilizer D b z) :
    projects D b z ((k.val : ℍ ≃ᵢ ℍ) '' U) = projects D b z U := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨w, hw, he⟩ := hx
    have hmem : w ∈ closure (piece X.val (D.side b) z) := by
      have h := mem_image_of_mem ((k⁻¹).val : ℍ ≃ᵢ ℍ) x.property
      rw [closure_translate] at h
      change (k.val : ℍ ≃ᵢ ℍ).symm x.val ∈ closure (piece X.val (D.side b) z) at h
      rwa [← he, IsometryEquiv.symm_apply_apply] at h
    exact ⟨⟨w, hmem⟩, hw, (cutProject_eq_iff X.val _ _ x).mpr ⟨k, he⟩⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨moveClosed X.val _ k x, ⟨x.val, hx, rfl⟩, cutProject_moveClosed X.val _ k x⟩

/-- Equality of projected chambers is exactly equivalence under the
piece stabilizer. A single common projected point suffices. -/
theorem chamber_orbit_of_projected_intersection (S : Fin 3 → SeamLift A b z)
    {v w : ℍ} (hv : v ∈ liftedCutDomain S)
    (h : (projects D b z (chamber S v) ∩ projects D b z (chamber S w)).Nonempty) :
    ∃ k : PieceStabilizer D b z, (k.val : ℍ ≃ᵢ ℍ) '' chamber S v = chamber S w := by
  obtain ⟨_, ⟨x, hx, hxp⟩, ⟨y, hy, hyp⟩⟩ := h
  obtain ⟨k, hk⟩ := (cutProject_eq_iff X.val _ x y).mp (hxp.trans hyp.symm)
  have hxy : y.val ∈ (k.val : ℍ ≃ᵢ ℍ) '' chamber S v := ⟨x.val, hx, hk⟩
  have ht := translate_chamber S k hv
  have hy' : y.val ∈ chamber S ((k.val : ℍ ≃ᵢ ℍ) v) := ht ▸ hxy
  have hfirst : chamber S ((k.val : ℍ ≃ᵢ ℍ) v) = chamber S y.val := connectedComponentIn_eq hy'
  have hsecond : chamber S w = chamber S y.val := connectedComponentIn_eq hy
  exact ⟨k, ht.trans (hfirst.trans hsecond.symm)⟩

private theorem projection_chamber_subset (S : Fin 3 → SeamLift A b z) (w : ℍ) :
    projects D b z (chamber S w) ⊆ seamComplement S := by
  rintro _ ⟨u, hu, rfl⟩
  exact (cutProject_mem_seamComplement_iff S u).mpr (connectedComponentIn_subset _ _ hu)

/-- A lifted chamber maps onto the whole component of the actual cut
quotient complement. Thus complementary components downstairs count the
deck orbits upstairs. -/
theorem projected_chamber_eq_component (S : Fin 3 → SeamLift A b z)
    (u : closure (piece X.val (D.side b) z)) (hu : u.val ∈ liftedCutDomain S) :
    projects D b z (chamber S u.val) =
      connectedComponentIn (seamComplement S) (cutProject X.val _ u) := by
  let P := projects D b z (chamber S u.val)
  have hp : cutProject X.val _ u ∈ P := ⟨u, mem_connectedComponentIn hu, rfl⟩
  have hsub : chamber S u.val ⊆ closure (piece X.val (D.side b) z) :=
    fun _ h => subset_closure (connectedComponentIn_subset _ _ h).1
  have hP : IsPreconnected P := projects_preconnected isPreconnected_connectedComponentIn hsub
  refine Subset.antisymm
    (hP.subset_connectedComponentIn hp (projection_chamber_subset S u.val)) ?_
  let V := ⋃ w : {w : ℍ // w ∈ liftedCutDomain S ∧ projects D b z (chamber S w) ≠ P},
    projects D b z (chamber S w.val)
  have hopen : IsOpen V := isOpen_iUnion fun w => projects_open (chamber_open S w.val)
  have hd : Disjoint P V := by
    refine disjoint_left.mpr ?_
    intro p hp' hpV
    obtain ⟨w, hw⟩ := mem_iUnion.mp hpV
    obtain ⟨k, hk⟩ := chamber_orbit_of_projected_intersection S hu ⟨p, hp', hw⟩
    exact w.property.2 ((congrArg (projects D b z) hk).symm.trans (projects_translate _ k))
  have hcover : seamComplement S ⊆ P ∪ V := by
    intro p h
    obtain ⟨w, rfl⟩ := cutProject_surjective X.val (piece X.val (D.side b) z) p
    have hw := (cutProject_mem_seamComplement_iff S w).mp h
    have hwp : cutProject X.val _ w ∈ projects D b z (chamber S w.val) :=
      ⟨w, mem_connectedComponentIn hw, rfl⟩
    by_cases he : projects D b z (chamber S w.val) = P
    · exact Or.inl (he ▸ hwp)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨w.val, hw, he⟩, hwp⟩)
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (projects_open (chamber_open S u.val)) hopen hd ((connectedComponentIn_subset _ _).trans hcover)
    ⟨_, mem_connectedComponentIn ((cutProject_mem_seamComplement_iff S u).mpr hu), hp⟩

end Bolza.PaperSkeleton.MetricPants.SeamChamberOrbits
