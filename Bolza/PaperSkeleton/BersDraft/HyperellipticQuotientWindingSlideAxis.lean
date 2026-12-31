/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientWindingSlideCrossings
public import Bolza.PaperSkeleton.Straightening.SimpleGeodesics
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientWindingSlideAxis

open Set Model Geodesics ClosedGeodesics ClosedGeodesicsLoops
open HyperellipticQuotientCuffAxis Bolza.ThinBalancedCut.CuffGeometry
open Straightening.CrosscutLift Straightening.Carriers Straightening.SimpleGeodesics
open Straightening.Simplicity HyperellipticQuotientWindingSlideCrossings
open scoped Topology UpperHalfPlane

variable {X : GenusTwo}

private theorem lift_projects_everywhere (γ : SimpleGeodesic X.val) {g : X.val.group}
    (G : ℝ → ℍ) (hG : ∀ t : unitInterval, X.val.projection (G (t : ℝ)) = γ.path t)
    (hperiod : ∀ t, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t)) (s : ℝ) :
    X.val.projection (G s) = γ.periodicExtension s := by
  obtain ⟨r, k, hr, hs⟩ := reduce_period 0 s
  rw [zero_add] at hr
  let t : unitInterval := ⟨r, hr.1, hr.2.le⟩
  rw [hs, lift_add_int G hperiod r k, projection_invariant]
  calc
    X.val.projection (G r) = γ.path t := hG t
    _ = γ.periodicExtension r := (γ.agrees t).symm
    _ = γ.periodicExtension (r + (k : ℝ)) := by
      simpa only [zsmul_eq_mul, mul_one] using ((γ.periodic.zsmul k) r).symm

private theorem developed_speed (γ : SimpleGeodesic X.val) (G : C(ℝ, ℍ))
    (hproj : ∀ t, X.val.projection (G t) = γ.periodicExtension t) (s t : ℝ) :
    dist (G s) (G t) = γ.length * |s - t| := by
  obtain ⟨F, hF, hFproj⟩ := exists_centered_cuff_axis γ 0
  let A := fun u : ℝ => F (γ.length * u)
  have hAp (u : ℝ) : X.val.projection (A u) = γ.periodicExtension u := by
    simpa only [A, zero_add] using hFproj u
  obtain ⟨k, hk⟩ := exists_deck_of_projection_eq X.val (A 0) (G 0)
    ((hAp 0).trans (hproj 0).symm)
  have he : (G : ℝ → ℍ) = fun u => (k : ℍ ≃ᵢ ℍ) (A u) := by
    refine (projection_covering X.val).eq_of_comp_eq G.continuous
      ((k : ℍ ≃ᵢ ℍ).continuous.comp (hF.continuous.comp (continuous_const.mul continuous_id)))
      ?_ 0 hk.symm
    funext u
    exact (hproj u).trans ((hAp u).symm.trans (projection_invariant X.val k (A u)).symm)
  rw [congrFun he s, congrFun he t, (k : ℍ ≃ᵢ ℍ).dist_eq]
  change dist (F (γ.length * s)) (F (γ.length * t)) = _
  rw [hF.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos γ.positive]

/-- Lift a period in the specified oriented deck class and keep its
phase and carrier. -/
theorem periodic_carrier_development_of_represents (γ : SimpleGeodesic X.val)
    {g : X.val.group} (hrep : Represents X.val g γ.path)
    (hlen : γ.length = translationLength X.val g) :
    ∃ G : C(ℝ, ℍ), (∀ u, X.val.projection (G u) = γ.periodicExtension u) ∧
      (∀ u, G (u + 1) = (g : ℍ ≃ᵢ ℍ) (G u)) ∧ ∀ u, G u ∈ carrier g := by
  obtain ⟨G, hG, hperiod⟩ := exists_equivariant_lift γ.path hrep
  have hproj := lift_projects_everywhere γ G hG hperiod
  refine ⟨G, hproj, hperiod, fun u => ?_⟩
  change dist (G u) ((g : ℍ ≃ᵢ ℍ) (G u)) = translationLength X.val g
  rw [← hperiod u, developed_speed γ G hproj, show u - (u + 1) = -1 by ring,
    abs_neg, abs_one, mul_one, hlen]

/-- Develop the actual geodesic in its oriented deck class, with the
original phase on the whole parameter line. -/
theorem exists_periodic_carrier_development (γ : SimpleGeodesic X.val) :
    ∃ (g : X.val.group) (G : C(ℝ, ℍ)), Represents X.val g γ.path ∧
      (∀ u, X.val.projection (G u) = γ.periodicExtension u) ∧
      (∀ u, G (u + 1) = (g : ℍ ≃ᵢ ℍ) (G u)) ∧
      ∀ u, G u ∈ carrier g := by
  obtain ⟨g, _, _, hrep, hlen⟩ := simpleGeodesic_class X.val γ
  obtain ⟨G, hproj, hperiod, hcar⟩ := periodic_carrier_development_of_represents γ hrep hlen
  exact ⟨g, G, hrep, hproj, hperiod, hcar⟩

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientWindingSlideAxis
