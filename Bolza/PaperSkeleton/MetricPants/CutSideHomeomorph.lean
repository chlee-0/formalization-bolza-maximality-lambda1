/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.CutArcLift

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.CutSideHomeomorph

open Set Topology Model ClosedGeodesicsLoops Straightening.Simplicity
open MetricPants.LiftedSides MetricPants.CutPieceCover MetricPants.CutArcLift
open ThinPartEmbeddedCollar
open scoped UpperHalfPlane

/-- Forget the choice of boundary copy by projecting the closed lift to the
supplied surface. Over the open side the choice is unique. -/
def forgetCut (X : Surface) (C : Set ℍ) : CutPiece X C → X.carrier :=
  fun u => Quotient.lift X.projection (fun v w he => by
    obtain ⟨⟨g, ⟨k, _, hkg⟩⟩, hg⟩ := he
    change (k : ℍ ≃ᵢ ℍ) = g at hkg
    change g v = w at hg
    rw [← hg, ← hkg]
    exact (projection_invariant X k v).symm) u.val

theorem forgetCut_proj (X : Surface) (C : Set ℍ) (u : closure C) :
    forgetCut X C (cutProject X C u) = X.projection u.val := rfl

theorem forgetCut_continuous (X : Surface) (C : Set ℍ) : Continuous (forgetCut X C) := by
  apply (cutProject_quotient X C).continuous_iff.mpr
  exact (projection_continuous X).comp continuous_subtypeVal

variable (X : Surface) {S : Set X.carrier} {z : ℍ}

def sideView (u : cutInterior X (piece X S z)) : S :=
  ⟨forgetCut X (piece X S z) u.val, by
    obtain ⟨v, hv⟩ := cutProject_surjective X (piece X S z) u.val
    have hmem := (projects_into_interior_iff X (piece X S z) v).mp (hv.symm ▸ u.property)
    rw [← hv, forgetCut_proj]
    exact piece_mem_projects hmem⟩

theorem sideView_injective : Function.Injective (sideView X (S := S) (z := z)) := by
  intro u v he
  let C := piece X S z
  obtain ⟨x, hx⟩ := cutProject_surjective X C u.val
  obtain ⟨y, hy⟩ := cutProject_surjective X C v.val
  have hxC := (projects_into_interior_iff X C x).mp (hx.symm ▸ u.property)
  have hyC := (projects_into_interior_iff X C y).mp (hy.symm ▸ v.property)
  have hp : forgetCut X C u.val = forgetCut X C v.val := congrArg Subtype.val he
  rw [← hx, ← hy, forgetCut_proj, forgetCut_proj] at hp
  obtain ⟨k, hk⟩ := (projection_eq_iff_deck X x.val y.val).mp hp
  have heq : cutProject X C x = cutProject X C y :=
    (cutProject_eq_iff X C x y).mpr ⟨⟨k, fiber_motion_mem k hxC hyC hk⟩, hk⟩
  exact Subtype.ext (hx.symm.trans (heq.trans hy))

theorem sideView_surjective (hz : X.projection z ∈ S) (hS : IsOpen S) (hc : IsConnected S) :
    Function.Surjective (sideView X (S := S) (z := z)) := by
  intro u
  have hu : u.val ∈ X.projection '' piece X S z :=
    (piece_projects hz hS hc).symm ▸ u.property
  obtain ⟨x, hx, he⟩ := hu
  let v : closure (piece X S z) := ⟨x, subset_closure hx⟩
  exact ⟨⟨cutProject X _ v, (projects_into_interior_iff X _ v).mpr hx⟩, Subtype.ext he⟩

private theorem sideView_bijective (hz : X.projection z ∈ S) (hS : IsOpen S) (hc : IsConnected S) :
    Function.Bijective (sideView X (S := S) (z := z)) :=
  ⟨sideView_injective X, sideView_surjective X hz hS hc⟩

private theorem sideView_open (hS : IsOpen S) :
    IsOpenMap (sideView X (S := S) (z := z)) := by
  let C := piece X S z
  let q : C → cutInterior X C := fun u =>
    let v : closure C := ⟨u.val, subset_closure u.property⟩
    ⟨cutProject X C v, (projects_into_interior_iff X C v).mpr u.property⟩
  have hq : Continuous q :=
    ((cutProject_continuous X C).comp (continuous_subtypeVal.subtype_mk _)).subtype_mk _
  have hs : Function.Surjective q := by
    intro x
    obtain ⟨v, hv⟩ := cutProject_surjective X C x.val
    have hm := (projects_into_interior_iff X C v).mp (hv.symm ▸ x.property)
    exact ⟨⟨v.val, hm⟩, Subtype.ext hv⟩
  intro U hU
  have hmap : IsOpenMap (fun p : C => (⟨X.projection p.val, piece_mem_projects p.property⟩ : S)) :=
    ((projection_open X).comp (piece_open hS).isOpenMap_subtypeVal).subtype_mk _
  have he : sideView X '' U = (fun p : C => (⟨X.projection p.val, piece_mem_projects p.property⟩ : S)) '' (q ⁻¹' U) := by
    ext p
    constructor
    · rintro ⟨x, hx, hxp⟩
      obtain ⟨v, rfl⟩ := hs x
      exact ⟨v, hx, hxp⟩
    · rintro ⟨v, hv, hvp⟩
      exact ⟨q v, hv, hvp⟩
  rw [he]
  exact hmap _ (hU.preimage hq)

/-- The interior of the signed cut is homeomorphic to the supplied open side. -/
@[no_expose]
def sideHomeomorph (hz : X.projection z ∈ S) (hS : IsOpen S) (hc : IsConnected S) :
    (cutInterior X (piece X S z)) ≃ₜ S :=
  (Equiv.ofBijective (sideView X) (sideView_bijective X hz hS hc))
    |>.toHomeomorphOfContinuousOpen
      (((forgetCut_continuous X (piece X S z)).comp continuous_subtypeVal).subtype_mk _)
      (sideView_open X hS)

theorem sideHomeomorph_apply (hz : X.projection z ∈ S) (hS : IsOpen S) (hc : IsConnected S)
    (u : cutInterior X (piece X S z)) :
    ((sideHomeomorph X hz hS hc u : S) : X.carrier) = forgetCut X (piece X S z) u.val := by
  rw [sideHomeomorph] <;> rfl

end Bolza.PaperSkeleton.MetricPants.CutSideHomeomorph
