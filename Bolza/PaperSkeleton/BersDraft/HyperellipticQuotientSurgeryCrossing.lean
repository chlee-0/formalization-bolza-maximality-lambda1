/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Straightening.CrosscutAxisDisk
public import Bolza.PaperSkeleton.Straightening.CrosscutLift
import all Bolza.PaperSkeleton.Straightening.CrosscutBridge
import all Bolza.PaperSkeleton.Straightening.CrosscutSeparation
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSurgeryCrossing

open Set Model ClosedGeodesics ClosedGeodesicsAxis ClosedGeodesicsLoops
open Straightening.Carriers Straightening.CrosscutAxisDisk Straightening.CrosscutLift
open Straightening.CrosscutBridge (neg_diameter)
open Straightening.CrosscutSeparation (eq_antipode_of_im_zero)
open ThinPartUniformizingAction ThinPartCayleySchwarz ThinPartFermi
open scoped Topology UpperHalfPlane

private theorem meets_open_diameter {u v : ℂ} {A : C(unitInterval, ℂ)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hsame : u ≠ v) (hopp : u ≠ -v)
    (h₀ : A 0 = -u) (h₁ : A 1 = u)
    (hinside : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → ‖A t‖ < 1) :
    ∃ t : unitInterval, t ≠ 0 ∧ t ≠ 1 ∧
      A t ∈ (fun r : ℝ => v * (r : ℂ)) '' Ioo (-1 : ℝ) 1 := by
  let f (t : unitInterval) : ℝ := (v⁻¹ * A t).im
  have hf : Continuous f := Complex.continuous_im.comp (continuous_const.mul A.continuous)
  have hneg : f 0 = -f 1 := by
    change (v⁻¹ * A 0).im = -(v⁻¹ * A 1).im
    rw [h₀, h₁, mul_neg, Complex.neg_im]
  have hn₁ : f 1 ≠ 0 := by
    intro he
    change (v⁻¹ * A 1).im = 0 at he
    rw [h₁] at he
    exact (eq_antipode_of_im_zero v u hv hu he).elim hopp hsame
  have hz : (0 : ℝ) ∈ f '' (univ : Set unitInterval) := by
    rcases le_total 0 (f 1) with h | h
    · exact isPreconnected_univ.intermediate_value (mem_univ 0) (mem_univ 1)
        hf.continuousOn ⟨by linarith, h⟩
    · exact isPreconnected_univ.intermediate_value (mem_univ 1) (mem_univ 0)
        hf.continuousOn ⟨h, by linarith⟩
  obtain ⟨t, _, ht⟩ := hz
  have ht₀ : t ≠ 0 := by
    intro he
    rw [he, hneg, neg_eq_zero] at ht
    exact hn₁ ht
  have ht₁ : t ≠ 1 := fun he => hn₁ (he ▸ ht)
  let w := v⁻¹ * A t
  have hw : w = (w.re : ℂ) := Complex.ext (by simp) (by rw [Complex.ofReal_im]; exact ht)
  have hnorm : ‖w‖ < 1 := by
    simpa only [w, norm_mul, norm_inv, hv, inv_one, one_mul] using hinside t ht₀ ht₁
  have hre : |w.re| < 1 := by
    rw [hw, Complex.norm_real, Real.norm_eq_abs] at hnorm
    exact hnorm
  have hvne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
  refine ⟨t, ht₀, ht₁, w.re, abs_lt.mp hre, ?_⟩
  change v * (w.re : ℂ) = A t
  rw [← hw]
  simp [w, ← mul_assoc, hvne]

/-- An equivariant path can be immersed or self-intersecting. Its limiting
antipodes are enough to force a meeting with a crossing axis. -/
theorem not_crosses_of_lift_avoids_carrier {X : Surface} {g k : X.group}
    (G : C(ℝ, ℍ)) (hG : ∀ t, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t))
    (hd : Disjoint (range G) (carrier k)) : ¬ Crosses g k := by
  rintro ⟨hg, hk, hne, z, hzg, hzk⟩
  obtain ⟨a⟩ := axisData_nonempty X g hg
  obtain ⟨b⟩ := axisData_nonempty X k hk
  let K : C(ℝ, ℍ) := ⟨axisLift b, (nativeSL2 b.matrix).continuous.comp
    ((lift_continuous (translationLength X k)).comp (continuous_const.prodMk continuous_id))⟩
  obtain ⟨u, A, hu, h₀, h₁, hdu, _, hA⟩ := compactified_lift_diameter a hzg G hG
  obtain ⟨v, _, hv, _, _, hdv, _, _⟩ :=
    compactified_lift_diameter b hzk K (axisLift_add_one b)
  have hinj : Function.Injective (fun w : ℍ => toDisk z w) :=
    R2EOctagonBelyiSide.CayleyRotation.toDisk_injective z
  have hdn : (fun w : ℍ => toDisk z w) '' carrier g ≠ (fun w : ℍ => toDisk z w) '' carrier k :=
    fun he => hne (hinj.image_injective he)
  have hsame : u ≠ v := by
    intro h
    exact hdn (hdu.trans (by rw [h, hdv]))
  have hopp : u ≠ -v := by
    intro h
    exact hdn (hdu.trans (by rw [h, neg_diameter, hdv]))
  have hins (t : unitInterval) (ht₀ : t ≠ 0) (ht₁ : t ≠ 1) : ‖A t‖ < 1 := by
    obtain ⟨s, hs⟩ := hA t ht₀ ht₁
    rw [← hs]
    exact toDisk_lt z _
  obtain ⟨t, ht₀, ht₁, ht⟩ := meets_open_diameter hu hv hsame hopp h₀ h₁ hins
  obtain ⟨s, hs⟩ := hA t ht₀ ht₁
  rw [← hdv] at ht
  obtain ⟨w, hw, he⟩ := ht
  have hsw : G s = w := hinj (hs.trans he.symm)
  exact Set.disjoint_left.mp hd (mem_range_self s) (hsw.symm ▸ hw)

/-- A loop avoiding a projected central cuff cannot straighten to a
carrier that crosses any lift of that cuff. -/
theorem no_crossing_of_disjoint_period {X : Surface} {g k : X.group} {x : X.carrier}
    (q : Path x x) (hq : Represents X g q)
    (hd : Disjoint (range q) (X.projection '' carrier k)) (j : X.group) :
    ¬ Crosses g (j * k * j⁻¹) := by
  obtain ⟨G, hproj, hG⟩ := exists_equivariant_lift q hq
  apply not_crosses_of_lift_avoids_carrier G hG
  rw [carrier_conj]
  apply Set.disjoint_left.mpr
  rintro _ ⟨t, rfl⟩ ⟨w, hw, he⟩
  obtain ⟨s, n, hs, ht⟩ := Straightening.Simplicity.reduce_period 0 t
  rw [zero_add] at hs
  let v : unitInterval := ⟨s, hs.1, hs.2.le⟩
  have hq' : X.projection (G t) = q v := by
    rw [ht, lift_add_int G hG, projection_invariant]
    exact hproj v
  exact Set.disjoint_left.mp hd ⟨v, hq'.symm⟩
    ⟨w, hw, (projection_invariant X j w).symm.trans (congrArg X.projection he)⟩

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSurgeryCrossing
