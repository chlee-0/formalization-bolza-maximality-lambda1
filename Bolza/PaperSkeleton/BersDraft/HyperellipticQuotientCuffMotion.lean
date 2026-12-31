/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffCircle
import Bolza.PaperSkeleton.IsometricLift
import Bolza.PaperSkeleton.IsometricLiftMetric
import Mathlib.Topology.Homotopy.Lifting

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffMotion

open Model Geodesics Hyperelliptic HyperellipticQuotientCuffAxis HyperellipticQuotientCuffCircle
open IsometricLift IsometricLiftMetric ClosedGeodesicsLoops
open Set Topology
open scoped UpperHalfPlane

variable {X : GenusTwo}

/-- An invariant cuff has an arclength action of the involution which
lifts to an isometry of its real parameter line. -/
theorem exists_isometric_cuff_parameter (h : Hyperelliptic X) (c : SimpleGeodesic X.val)
    (hi : h.ι '' range c.path = range c.path) :
    ∃ R : ℝ → ℝ, Isometry R ∧ R 0 ∈ Ico (0 : ℝ) 1 ∧
      ∀ t : ℝ, h.ι (c.periodicExtension t) = c.periodicExtension (R t) := by
  obtain ⟨e, heinj, he, htrace⟩ := exists_cuff_circle c
  let f := @IsometryEquiv.mk X.val.carrier X.val.carrier
    (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric X.val) h.ι h.ι_isometry
  let K : X.val.carrier ≃ₜ X.val.carrier :=
    @IsometryEquiv.toHomeomorph _ _ (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric X.val) f
  have hK_apply (x : X.val.carrier) : K x = h.ι x := rfl
  have hK : @Isometry X.val.carrier X.val.carrier
      (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric X.val) K := by
    intro x y
    change intrinsicEDist X.val (K x) (K y) = intrinsicEDist X.val x y
    rw [hK_apply, hK_apply]
    exact h.ι_isometry x y
  have hmem (t : ℝ) : K (c.periodicExtension t) ∈ range e := by
    rw [hK_apply, htrace, ← hi, ← range_periodic_cuff c]
    exact mem_image_of_mem h.ι (mem_range_self t)
  let k (t : ℝ) : UnitAddCircle := (hmem t).choose
  have hk (t : ℝ) : e (k t) = K (c.periodicExtension t) := (hmem t).choose_spec
  have hkc : Continuous k := (e.continuous.isClosedEmbedding heinj).isEmbedding.continuous_iff.mpr
    ((K.continuous.comp (cuff_periodic_continuous c)).congr (fun t => (hk t).symm))
  let a : Ico (0 : ℝ) (0 + 1) := AddCircle.equivIco (1 : ℝ) 0 (k 0)
  have ha : (a.val : UnitAddCircle) = k 0 := AddCircle.coe_equivIco
  let k' : C(ℝ, UnitAddCircle) := ⟨k, hkc⟩
  obtain ⟨R, ⟨hR₀, hR⟩, _⟩ :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts k' 0 a.val ha
  have hRc (t : ℝ) : K (c.periodicExtension t) = c.periodicExtension (R t) :=
    (hk t).symm.trans ((congrArg e (congrFun hR t).symm).trans (he (R t)))
  obtain ⟨G, hG, hproj⟩ := exists_centered_cuff_axis c 0
  let J (t : ℝ) := G (c.length * t)
  have hJ (t : ℝ) : X.val.projection (J t) = c.periodicExtension t := by
    simpa only [zero_add] using hproj t
  obtain ⟨L, hL₀, hL, hLi⟩ :=
    exists_liftHomeomorph X.val X.val K (J 0) (J (R 0)) (by rw [hJ 0, hJ (R 0), hRc 0])
  have hLi' : Isometry L := lift_isometry X.val X.val K hK L hL hLi
  have hJc : Continuous J := hG.continuous.comp (continuous_const.mul continuous_id)
  have hcomp : X.val.projection ∘ (L ∘ J) = X.val.projection ∘ (J ∘ R) := by
    funext t
    change X.val.projection (L (J t)) = X.val.projection (J (R t))
    rw [hL, hJ t, hJ (R t), hRc t]
  have hmove := (projection_covering X.val).eq_of_comp_eq
    (L.continuous.comp hJc) (hJc.comp R.continuous) hcomp 0 hL₀
  have hd (s t : ℝ) : dist (J s) (J t) = c.length * dist s t := by
    change dist (G (c.length * s)) (G (c.length * t)) = _
    rw [hG.dist_eq, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos c.positive]
  refine ⟨R, Isometry.of_dist_eq (fun s t => ?_), ?_, fun t => (hK_apply _).symm.trans (hRc t)⟩
  · apply mul_left_cancel₀ c.positive.ne'
    calc
      _ = dist (J (R s)) (J (R t)) := (hd _ _).symm
      _ = dist (L (J s)) (L (J t)) := by
        rw [show L (J s) = J (R s) from congrFun hmove s,
          show L (J t) = J (R t) from congrFun hmove t]
      _ = dist (J s) (J t) := hLi'.dist_eq _ _
      _ = _ := hd s t
  · rw [hR₀]
    simpa only [zero_add] using a.property

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffMotion
