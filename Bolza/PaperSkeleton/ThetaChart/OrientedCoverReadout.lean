/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.HolomorphicCoverAction
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientMetric
import Bolza.PaperSkeleton.Straightening.Simplicity

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ThetaChart.OrientedCoverReadout

open Model ThinPartUniformizingAction
open BersDraft.Hyperelliptic (intrinsicEDist)
open BersDraft.HyperellipticQuotientMetric (intrinsicEDist_projection)
open Straightening.Simplicity (projection_eq_iff_deck)
open scoped UpperHalfPlane MatrixGroups Manifold ContDiff

/-- The physical distance is the infimum of distances to the fiber of the
second point, with the first lift fixed. -/
theorem edist_projection_eq_iInf_fiber (X : Surface) (z w : ℍ) :
    intrinsicEDist X (X.projection z) (X.projection w) =
      ⨅ v : {v : ℍ // X.projection w = X.projection v}, edist z v.val := by
  rw [intrinsicEDist_projection]
  apply le_antisymm
  · refine le_iInf fun v => ?_
    obtain ⟨g, hg⟩ := (projection_eq_iff_deck X w v.val).mp v.property
    simpa only [hg] using iInf_le (fun g : X.group => edist z ((g : ℍ ≃ᵢ ℍ) w)) g
  · refine le_iInf fun g => ?_
    have hg := (projection_eq_iff_deck X w ((g : ℍ ≃ᵢ ℍ) w)).mpr ⟨g, rfl⟩
    exact iInf_le (fun v : {v : ℍ // X.projection w = X.projection v} => edist z v.val) ⟨_, hg⟩

/-- A positive Möbius change of cover coordinates that carries fibers in
both directions descends to an oriented isometry of the given surfaces. -/
theorem orientedIsometric_of_fibers (X Y : Surface) (a : SL(2, ℝ))
    (hFiber : ∀ z w : ℍ, X.projection z = X.projection w ↔
      Y.projection (nativeSL2 a z) = Y.projection (nativeSL2 a w)) :
    OrientedIsometric X Y := by
  let A := nativeSL2 a
  let lift := fun x : X.carrier => (projection_surjective X x).choose
  have hlift (x : X.carrier) : X.projection (lift x) = x :=
    (projection_surjective X x).choose_spec
  let f := fun x : X.carrier => Y.projection (A (lift x))
  have hf (z : ℍ) : f (X.projection z) = Y.projection (A z) :=
    (hFiber (lift (X.projection z)) z).mp (hlift _)
  have hinj : Function.Injective f := by
    intro x y h
    have hxy := (hFiber (lift x) (lift y)).mpr h
    exact (hlift x).symm.trans (hxy.trans (hlift y))
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨z, rfl⟩ := projection_surjective Y y
    refine ⟨X.projection (A.symm z), ?_⟩
    rw [hf, A.apply_symm_apply]
  let e := Equiv.ofBijective f ⟨hinj, hsurj⟩
  refine ⟨@IsometryEquiv.mk X.carrier Y.carrier
    (intrinsicPseudoMetric X) (intrinsicPseudoMetric Y) e ?_, a, hf⟩
  intro x y
  obtain ⟨z, rfl⟩ := projection_surjective X x
  obtain ⟨w, rfl⟩ := projection_surjective X y
  change intrinsicEDist Y (f (X.projection z)) (f (X.projection w)) =
    intrinsicEDist X (X.projection z) (X.projection w)
  rw [hf, hf, edist_projection_eq_iInf_fiber, edist_projection_eq_iInf_fiber]
  let fiberMap : {v : ℍ // X.projection w = X.projection v} ≃
      {v : ℍ // Y.projection (A w) = Y.projection v} :=
    { toFun := fun v => ⟨A v.val, (hFiber w v.val).mp v.property⟩
      invFun := fun v => ⟨A.symm v.val, (hFiber w (A.symm v.val)).mpr
        (by rw [A.apply_symm_apply]; exact v.property)⟩
      left_inv := fun v => Subtype.ext (A.symm_apply_apply v.val)
      right_inv := fun v => Subtype.ext (A.apply_symm_apply v.val) }
  symm
  exact Equiv.iInf_congr fiberMap (fun v => A.edist_eq z v.val)

private theorem oriented_symm {X Y : Surface}
    (h : OrientedIsometric X Y) : OrientedIsometric Y X := by
  obtain ⟨f, a, ha⟩ := h
  refine ⟨@IsometryEquiv.symm _ _ (intrinsicPseudoMetric X) (intrinsicPseudoMetric Y) f,
    a⁻¹, ?_⟩
  intro z
  let e := @IsometryEquiv.toEquiv _ _ (intrinsicPseudoMetric X) (intrinsicPseudoMetric Y) f
  change e.symm (Y.projection z) = X.projection (nativeSL2 a⁻¹ z)
  apply e.injective
  rw [e.apply_symm_apply]
  rw [ha, nativeSL2.map_inv, IsometryEquiv.apply_inv_self]

private theorem oriented_trans {X Y Z : Surface}
    (h : OrientedIsometric X Y) (k : OrientedIsometric Y Z) : OrientedIsometric X Z := by
  obtain ⟨f, a, ha⟩ := h
  obtain ⟨g, b, hb⟩ := k
  refine ⟨@IsometryEquiv.trans _ _ _ (intrinsicPseudoMetric X)
    (intrinsicPseudoMetric Y) (intrinsicPseudoMetric Z) f g, b * a, ?_⟩
  intro z
  let e := @IsometryEquiv.toEquiv _ _ (intrinsicPseudoMetric X) (intrinsicPseudoMetric Y) f
  let e' := @IsometryEquiv.toEquiv _ _ (intrinsicPseudoMetric Y) (intrinsicPseudoMetric Z) g
  change (e.trans e') (X.projection z) =
    Z.projection (nativeSL2 (b * a) z)
  rw [Equiv.trans_apply, ha, hb, nativeSL2.map_mul, IsometryEquiv.mul_apply]

/-- A cover-coordinate change as above preserves the actual oriented moduli
class of the packed genus-two surface. -/
theorem moduliPoint_eq_of_fibers (X Y : GenusTwo) (a : SL(2, ℝ))
    (hFiber : ∀ z w : ℍ, X.val.projection z = X.val.projection w ↔
      Y.val.projection (nativeSL2 a z) = Y.val.projection (nativeSL2 a w)) :
    moduliPoint X = moduliPoint Y := by
  have h := orientedIsometric_of_fibers X.val Y.val a hFiber
  apply Subtype.ext
  ext Z
  change OrientedIsometric X.val Z.val ↔ OrientedIsometric Y.val Z.val
  exact ⟨oriented_trans (oriented_symm h), oriented_trans h⟩

/-- A biholomorphic change of upper-half-plane coordinates that matches the
projection fibers preserves the oriented moduli point. -/
theorem moduliPoint_eq_of_biholomorphic_fibers (X Y : GenusTwo)
    (A : Diffeomorph 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ℍ ℍ ω)
    (hFiber : ∀ z w : ℍ, X.val.projection z = X.val.projection w ↔
      Y.val.projection (A z) = Y.val.projection (A w)) :
    moduliPoint X = moduliPoint Y := by
  obtain ⟨a, ha⟩ := HolomorphicCoverAction.exists_nativeSL2 A
  refine moduliPoint_eq_of_fibers X Y a (fun z w => ?_)
  simpa only [ha z, ha w] using hFiber z w

set_option pp.fullNames true in
#print axioms moduliPoint_eq_of_biholomorphic_fibers

set_option pp.fullNames true in
#print axioms edist_projection_eq_iInf_fiber
set_option pp.fullNames true in
#print axioms orientedIsometric_of_fibers
set_option pp.fullNames true in
#print axioms moduliPoint_eq_of_fibers

end Bolza.PaperSkeleton.ThetaChart.OrientedCoverReadout
