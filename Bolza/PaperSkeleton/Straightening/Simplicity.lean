/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Straightening.AxisTranslations

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.Straightening.Simplicity

open Set Model ClosedGeodesics ClosedGeodesicsAxis ClosedGeodesicsLoops
open Geodesics Carriers AxisTranslations
open scoped UpperHalfPlane

variable {X : Surface} {g : X.group}

theorem projection_eq_iff_deck (X : Surface) (z w : ℍ) :
    X.projection z = X.projection w ↔ ∃ k : X.group, (k : ℍ ≃ᵢ ℍ) z = w := by
  rw [← X.projection_eq z, ← X.projection_eq w, X.quotient.injective.eq_iff]
  exact ThinPartEmbeddedCollar.ambientProjection_eq_iff X.group z w

theorem projected_axis_periodic (a : AxisData X g) :
    Function.Periodic (X.projection ∘ axisLift a) 1 := by
  intro t
  change X.projection (axisLift a (t + 1)) = X.projection (axisLift a t)
  rw [axisLift_add_one, projection_invariant]

/-- Normalization to a half-open period, with the corresponding integral shift. -/
theorem reduce_period (r t : ℝ) :
    ∃ (u : ℝ) (n : ℤ), u ∈ Ico r (r + 1) ∧ t = u + (n : ℝ) := by
  let n : ℤ := ⌊t - r⌋
  have h₀ : (n : ℝ) ≤ t - r := Int.floor_le _
  have h₁ : t - r < (n : ℝ) + 1 := Int.lt_floor_add_one _
  exact ⟨t - n, n, ⟨by linarith, by linarith⟩, by ring⟩

theorem periodic_range_eq_image_Ico {Y : Type} (f : ℝ → Y) (hf : Function.Periodic f 1)
    (r : ℝ) : range f = f '' Ico r (r + 1) := by
  refine Subset.antisymm ?_ (image_subset_range _ _)
  rintro _ ⟨t, rfl⟩
  obtain ⟨u, n, hu, rfl⟩ := reduce_period r t
  exact ⟨u, hu, (by simpa only [zsmul_eq_mul, mul_one] using (hf.zsmul n u).symm)⟩

private theorem eq_of_int_difference {r t u : ℝ} (ht : t ∈ Ico r (r + 1))
    (hu : u ∈ Ico r (r + 1)) {n : ℤ} (he : u = t + (n : ℝ)) : u = t := by
  have h₀ : (-1 : ℝ) < (n : ℝ) := by linarith [ht.2, hu.1]
  have h₁ : (n : ℝ) < 1 := by linarith [ht.1, hu.2]
  have hn₀ : (-1 : ℤ) < n := by exact_mod_cast h₀
  have hn₁ : n < 1 := by exact_mod_cast h₁
  have hn : n = 0 := by omega
  simpa [hn] using he

/-- Injectivity of one half-open period transfers to any choice of starting phase. -/
theorem projected_axis_injOn_of_phase (a : AxisData X g) (r : ℝ)
    (hinj : InjOn (X.projection ∘ axisLift a) (Ico r (r + 1))) :
    InjOn (X.projection ∘ axisLift a) (Ico 0 1) := by
  intro s hs t ht he
  obtain ⟨u, n, hu, hs'⟩ := reduce_period r s
  obtain ⟨v, m, hv, ht'⟩ := reduce_period r t
  have hp := projected_axis_periodic a
  have hsu : (X.projection ∘ axisLift a) s = (X.projection ∘ axisLift a) u := by
    rw [hs']
    simpa only [zsmul_eq_mul, mul_one] using hp.zsmul n u
  have htv : (X.projection ∘ axisLift a) t = (X.projection ∘ axisLift a) v := by
    rw [ht']
    simpa only [zsmul_eq_mul, mul_one] using hp.zsmul m v
  have huv := hinj hu hv (hsu.symm.trans (he.trans htv))
  apply (eq_of_int_difference (r := 0) (by simpa only [zero_add] using hs)
    (by simpa only [zero_add] using ht) (n := m - n) ?_).symm
  rw [Int.cast_sub]
  linarith

theorem axis_injective_of_primitive_non_crossing (a : AxisData X g)
    (hg : Primitive g) (hc : ∀ k : X.group, ¬ Crosses g (k * g * k⁻¹)) :
    InjOn (X.projection ∘ axisLift a) (Ico 0 1) := by
  intro t ht u hu he
  obtain ⟨k, hk⟩ := (projection_eq_iff_deck X (axisLift a t) (axisLift a u)).mp he
  have hmem (x : ℝ) : axisLift a x ∈ carrier g := by
    rw [← axisCarrier_eq_carrier a]
    exact mem_range_self x
  have hstab : (k : ℍ ≃ᵢ ℍ) '' carrier g = carrier g := by
    by_contra hn
    apply hc k
    refine ⟨hg.1, ?_, ?_, axisLift a u, hmem u, ?_⟩
    · intro h
      apply hg.1
      calc
        g = k⁻¹ * (k * g * k⁻¹) * k := by group
        _ = 1 := by rw [h]; simp
    · rw [carrier_conj]
      exact fun heq => hn heq.symm
    · rw [carrier_conj]
      exact ⟨axisLift a t, hmem t, hk⟩
  obtain ⟨n, rfl⟩ := hg.2 k hstab
  have he' : u = t + (n : ℝ) :=
    axisLift_injective a (hk.symm.trans (axisLift_add_int a t n).symm)
  exact (eq_of_int_difference (r := 0) (by simpa only [zero_add] using ht)
    (by simpa only [zero_add] using hu) he').symm

theorem exists_simpleGeodesic_of_primitive_non_crossing (X : Surface) (g : X.group)
    (hg : Primitive g) (hc : ∀ k : X.group, ¬ Crosses g (k * g * k⁻¹)) :
    ∃ c : SimpleGeodesic X, Represents X g c.path ∧ c.length = translationLength X g := by
  obtain ⟨a⟩ := axisData_nonempty X g hg.1
  exact exists_simpleGeodesic_of_axis_injective X g
    ⟨a, axis_injective_of_primitive_non_crossing a hg hc⟩

theorem primitive_of_axis_injective (a : AxisData X g)
    (hinj : InjOn (X.projection ∘ axisLift a) (Ico 0 1)) : Primitive g := by
  have hg : g ≠ 1 := by
    intro h
    have he : (g : ℍ ≃ᵢ ℍ) = 1 := congrArg Subtype.val h
    have ht : axisLift a 1 = axisLift a 0 := by
      simpa only [zero_add, he, IsometryEquiv.coe_one, id_eq] using axisLift_add_one a 0
    exact one_ne_zero (axisLift_injective a ht)
  refine ⟨hg, fun k hk => ?_⟩
  rw [← axisCarrier_eq_carrier a] at hk
  obtain ⟨s, hs⟩ := shifts_of_image_eq a k hk
  obtain ⟨u, n, hu, hsu⟩ := reduce_period 0 s
  have hku : X.projection (axisLift a u) = X.projection (axisLift a 0) := by
    have he : X.projection (axisLift a s) = X.projection (axisLift a u) := by
      rw [hsu]
      simpa only [zsmul_eq_mul, mul_one, Function.comp_apply] using
        (projected_axis_periodic a).zsmul n u
    have hk₀ := (congrArg X.projection (hs 0)).symm.trans (projection_invariant X k _)
    exact he.symm.trans (by simpa only [zero_add] using hk₀)
  have hu0 := hinj (by simpa only [zero_add] using hu) (by simp) hku
  refine ⟨n, deck_eval_injective X (axisLift a 0) ?_⟩
  calc
    (k : ℍ ≃ᵢ ℍ) (axisLift a 0) = axisLift a (0 + s) := hs 0
    _ = axisLift a (0 + (n : ℝ)) := by simp only [hsu, hu0, zero_add]
    _ = ((g ^ n : X.group) : ℍ ≃ᵢ ℍ) (axisLift a 0) := axisLift_add_int a 0 n

theorem no_crossing_conjugate_of_axis_injective (a : AxisData X g)
    (hinj : InjOn (X.projection ∘ axisLift a) (Ico 0 1)) :
    ∀ k : X.group, ¬ Crosses g (k * g * k⁻¹) := by
  rintro k ⟨_, _, hne, z, hz, hz'⟩
  rw [carrier_conj, ← axisCarrier_eq_carrier a] at hz'
  rw [← axisCarrier_eq_carrier a] at hz
  obtain ⟨t, ht⟩ := hz
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := hz'
  obtain ⟨u, n, hu, htu⟩ := reduce_period 0 t
  obtain ⟨v, m, hv, hsv⟩ := reduce_period 0 s
  rw [← ht, hsv, htu, axisLift_add_int, axisLift_add_int] at hs
  have hproj := congrArg X.projection hs
  simp only [projection_invariant] at hproj
  have huv := hinj (by simpa only [zero_add] using hv) (by simpa only [zero_add] using hu) hproj
  have hdeck : k * g ^ m = g ^ n := by
    apply deck_eval_injective X (axisLift a u)
    change (k : ℍ ≃ᵢ ℍ) (((g ^ m : X.group) : ℍ ≃ᵢ ℍ) (axisLift a u)) = _
    simpa only [huv] using hs
  have hk : k = g ^ (n - m) := by
    rw [zpow_sub]
    exact eq_mul_inv_of_mul_eq hdeck
  apply hne
  rw [carrier_conj, ← axisCarrier_eq_carrier a, hk]
  exact (shifts_image_eq a (shifts_zpow a (shifts_generator a) (n - m))).symm

end Bolza.PaperSkeleton.Straightening.Simplicity
