/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorAmbientRim
public import Bolza.HyperellipticQuotientG9SeparatorEmbeddedSquareRim
public import Bolza.HyperellipticQuotientG9SeparatorSewnTorus
public import Bolza.HyperellipticQuotientG9SeparatorBandInterior
public import Bolza.PaperSkeleton.ClosedGeodesicsHomotopy

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorProjectedBoundary

open Set Topology Bolza.PaperSkeleton.Model Bolza.PaperSkeleton.ClosedGeodesicsHomotopy
open HyperellipticQuotientG9SeparatorCrossingPair HyperellipticQuotientG9SeparatorMarkedOverlap
open HyperellipticQuotientG9SeparatorTorusPieces HyperellipticQuotientG9SeparatorSewnTorus
open HyperellipticQuotientG9SeparatorSquareWord HyperellipticQuotientG9SeparatorEmbeddedSquareRim
open HyperellipticQuotientG9SeparatorAmbientRim HyperellipticQuotientG9SeparatorBandInterior
open Bolza.PeakMarkedChart.HandleQuotient (region)

variable {X : Surface} {A : Set X.carrier}

/-- The inclusion of the sewn model in the actual surface. -/
def projectModel (E : A ≃ₜ squareTorus) : C(squareTorus, X.carrier) :=
  ⟨fun p => (E.symm p).val, continuous_subtypeVal.comp E.symm.continuous⟩

/-- Transport a model path with its endpoints through the sewn homeomorphism. -/
def projectPath (E : A ≃ₜ squareTorus) {x y : squareTorus} (p : Path x y) :
    Path (projectModel E x) (projectModel E y) := p.map (projectModel E).continuous

/-- The projected frontier is an embedded period in the ambient surface. -/
theorem projected_frontier (E : A ≃ₜ squareTorus) (hA : IsClosed A) :
    range (projectPath E (rectangleLoop 0)) = frontier A ∧
      InjOn (projectPath E (rectangleLoop 0)) {t | (t : ℝ) < 1} := by
  refine ⟨transported_rim_range E hA, ?_⟩
  intro s hs t ht h
  apply rectangleLoop_half_open hs ht
  exact E.symm.injective (Subtype.ext h)

/-- In the actual surface, the embedded rim is freely homotopic
to the commutator of the projected coordinate generators. -/
theorem projected_commutator (E : A ≃ₜ squareTorus) :
    FreeHomotopic X (projectPath E (rectangleLoop 0))
      ((((projectPath E horizontal).trans (projectPath E vertical)).trans
        (projectPath E horizontal).symm).trans (projectPath E vertical).symm) := by
  let w := ((horizontal.trans vertical).trans horizontal.symm).trans vertical.symm
  have hw : projectPath E w =
      ((((projectPath E horizontal).trans (projectPath E vertical)).trans
        (projectPath E horizontal).symm).trans (projectPath E vertical).symm) := by
    simp only [w, projectPath, Path.map_trans, Path.map_symm]
  rw [← hw]
  obtain ⟨H⟩ := rectangle_commutator
  exact ⟨{ toFun := fun p => projectModel E (H p)
           continuous_toFun := (projectModel E).continuous.comp H.continuous
           map_zero_left := fun t => congrArg (projectModel E) (H.apply_zero t)
           map_one_left := fun t => congrArg (projectModel E) (H.apply_one t)
           prop' := fun s => congrArg (projectModel E) (H.prop' s) }⟩

/-- The two bands produce an actual embedded commutator frontier in
every open neighborhood of the crossing curves. -/
theorem exists_projected_commutator_frontier {Y : GenusTwo} (P : CrossingPair Y)
    (U : Set Y.val.carrier) (hU : IsOpen U) (hP : P.trace ⊆ U) :
    ∃ (M : MarkedOverlap P U) (E : region M ≃ₜ squareTorus),
      region M ⊆ U ∧ IsCompact (region M) ∧ closure (interior (region M)) = region M ∧
      P.trace ⊆ interior (region M) ∧
      range (projectPath E (rectangleLoop 0)) = frontier (region M) ∧
      InjOn (projectPath E (rectangleLoop 0)) {t | (t : ℝ) < 1} ∧
      FreeHomotopic Y.val (projectPath E (rectangleLoop 0))
        ((((projectPath E horizontal).trans (projectPath E vertical)).trans
          (projectPath E horizontal).symm).trans (projectPath E vertical).symm) := by
  obtain ⟨M, hM, ⟨E⟩⟩ := exists_square_torus_inside P U hU hP
  obtain ⟨hc, hd, hp⟩ := region_regular M
  obtain ⟨hf, he⟩ := projected_frontier E hc.isClosed
  exact ⟨M, E, hM, hc, hd, hp, hf, he, projected_commutator E⟩

end Bolza.HyperellipticQuotientG9SeparatorProjectedBoundary
