/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.BoundaryOrbits
public import Bolza.ThinPartAmbientLocalTests
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.CutPieceCover

open Set Topology Model Theta ClosedGeodesicsLoops
open MetricPants.LiftedSides MetricPants.ActualCollars MetricPants.BoundaryOrbits
open ThinPartEmbeddedCollar ThinPartAmbientCharts
open scoped UpperHalfPlane

abbrev deckSubgroup (X : Surface) (C : Set ℍ) : Subgroup (ℍ ≃ᵢ ℍ) :=
  (stabilizer X C).map X.group.subtype

set_option profiler true in
set_option trace.profiler true in
set_option trace.profiler.threshold 500 in
private theorem localDisjoint_subgroup (X : Surface) (C : Set ℍ) :
    LocalDisjoint (deckSubgroup X C) := by
  intro z
  obtain ⟨U, hU, hd⟩ := X.disjoint z
  refine ⟨U, hU, ?_⟩
  rintro ⟨g, hg⟩ hgU
  obtain ⟨k, hk, hkg⟩ := hg
  change (k : ℍ ≃ᵢ ℍ) = g at hkg
  have hkU : ((k : ℍ ≃ᵢ ℍ) '' U ∩ U).Nonempty := by
    rw [hkg]
    exact hgU
  have hk1 : k = 1 := hd k hkU
  exact Subtype.ext (hkg.symm.trans (congrArg X.group.subtype hk1))

theorem closure_translate (X : Surface) (C : Set ℍ) (k : stabilizer X C) :
    (k.val : ℍ ≃ᵢ ℍ) '' closure C = closure C := by
  have h := (k.val : ℍ ≃ᵢ ℍ).toHomeomorph.image_closure C
  rw [IsometryEquiv.coe_toHomeomorph, (mem_stabilizer k.val C).mp k.property] at h
  exact h

theorem frontier_translate (X : Surface) (C : Set ℍ) (k : stabilizer X C) :
    (k.val : ℍ ≃ᵢ ℍ) '' frontier C = frontier C := by
  have h := (k.val : ℍ ≃ᵢ ℍ).toHomeomorph.image_frontier C
  rw [IsometryEquiv.coe_toHomeomorph, (mem_stabilizer k.val C).mp k.property] at h
  exact h

abbrev CutPiece (X : Surface) (C : Set ℍ) :=
  ↥(ambientProjection (deckSubgroup X C) '' closure C)

def cutProject (X : Surface) (C : Set ℍ) (x : closure C) : CutPiece X C :=
  ⟨ambientProjection (deckSubgroup X C) x.val, mem_image_of_mem _ x.property⟩

theorem cutProject_continuous (X : Surface) (C : Set ℍ) : Continuous (cutProject X C) :=
  ((ambientProjection_continuous (deckSubgroup X C)).comp continuous_subtypeVal).subtype_mk _

theorem cutProject_surjective (X : Surface) (C : Set ℍ) : Function.Surjective (cutProject X C) := by
  rintro ⟨p, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

theorem cutPiece_t2 (X : Surface) (C : Set ℍ) : T2Space (CutPiece X C) := by
  letI ambientHausdorff := ThinPartAmbientLocalTests.ambient_t2 _ (localDisjoint_subgroup X C)
  infer_instance

set_option profiler true in
set_option trace.profiler true in
set_option trace.profiler.threshold 500 in
theorem cutProject_eq_iff (X : Surface) (C : Set ℍ) (x y : closure C) :
    cutProject X C x = cutProject X C y ↔ ∃ k : stabilizer X C, (k.val : ℍ ≃ᵢ ℍ) x.val = y.val := by
  let Γ := deckSubgroup X C
  have eq_iff : cutProject X C x = cutProject X C y ↔
      ambientProjection Γ x.val = ambientProjection Γ y.val := Subtype.ext_iff
  rw [eq_iff, ambientProjection_eq_iff]
  constructor
  · rintro ⟨⟨g, hg⟩, he⟩
    obtain ⟨k, hk, hkg⟩ := hg
    change (k : ℍ ≃ᵢ ℍ) = g at hkg
    refine ⟨⟨k, hk⟩, ?_⟩
    change (k : ℍ ≃ᵢ ℍ) x.val = y.val
    rw [hkg]
    exact he
  · rintro ⟨k, he⟩
    exact ⟨⟨(k.val : ℍ ≃ᵢ ℍ), ⟨k.val, k.property, rfl⟩⟩, he⟩

private theorem closure_saturated (X : Surface) (C : Set ℍ) :
    ambientProjection (deckSubgroup X C) ⁻¹' (ambientProjection (deckSubgroup X C) '' closure C) =
      closure C := by
  let Γ := deckSubgroup X C
  refine Subset.antisymm ?_ (fun x hx => mem_image_of_mem (ambientProjection Γ) hx)
  rintro x ⟨y, hy, hxy⟩
  obtain ⟨⟨g, hg⟩, he⟩ := (ambientProjection_eq_iff Γ y x).mp hxy
  obtain ⟨k, hk, hkg⟩ := hg
  change (k : ℍ ≃ᵢ ℍ) = g at hkg
  have h : x ∈ (k : ℍ ≃ᵢ ℍ) '' closure C := ⟨y, hy, by rw [hkg]; exact he⟩
  rwa [closure_translate X C ⟨k, hk⟩] at h

set_option profiler true in
set_option trace.profiler true in
set_option trace.profiler.threshold 500 in
/-- The actual closed cut is the quotient of the closed lift by its piece
stabilizer. The projection is a covering even at the boundary. -/
theorem cutProject_covering (X : Surface) (C : Set ℍ) : IsCoveringMap (cutProject X C) := by
  let Γ := deckSubgroup X C
  let S := ambientProjection Γ '' closure C
  let e : closure C ≃ₜ (ambientProjection Γ ⁻¹' S) := Homeomorph.setCongr (closure_saturated X C).symm
  have h : IsCoveringMap (S.restrictPreimage (ambientProjection Γ)) :=
    (ThinPartAmbientCharts.projection_covering Γ (localDisjoint_subgroup X C)).restrictPreimage S
  exact h.comp_homeomorph e

theorem cutProject_quotient (X : Surface) (C : Set ℍ) : IsQuotientMap (cutProject X C) :=
  (cutProject_covering X C).isQuotientMap (cutProject_surjective X C)

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}

set_option profiler true in
set_option trace.profiler true in
set_option trace.profiler.threshold 500 in
/-- A piece motion sends a frontier lift to another representative of the
same signed cuff orbit. -/
def translateAxis (U : BoundaryLift A b z) (k : stabilizer X.val (piece X.val (D.side b) z)) :
    BoundaryLift A b z where
  label := U.label
  axis := (k.val : ℍ ≃ᵢ ℍ) '' U.axis
  lifted := by
    obtain ⟨j, hj⟩ := U.lifted
    refine ⟨k.val * j, ?_⟩
    rw [← hj, liftedAxis, liftedAxis, image_image] <;> rfl
  incident := by
    rintro _ ⟨w, hw, rfl⟩
    have hin := mem_image_of_mem (k.val : ℍ ≃ᵢ ℍ) (U.incident hw)
    rw [frontier_translate X.val _ k] at hin
    exact hin

theorem translateAxis_class (U : BoundaryLift A b z) (k : stabilizer X.val (piece X.val (D.side b) z)) :
    (Quotient.mk (orbitSetoid A b z) (translateAxis U k)) = Quotient.mk _ U := by
  have h : (orbitSetoid A b z).r U (translateAxis U k) := ⟨rfl, k, rfl⟩
  exact (Quotient.sound h).symm

end Bolza.PaperSkeleton.MetricPants.CutPieceCover
