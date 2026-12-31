/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorBasedAxis
import all Bolza.HyperellipticQuotientG9SeparatorBasedAxis
import all Bolza.PaperSkeleton.Straightening.Simplicity
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorEmbeddedPeriods

open Set Bolza.PaperSkeleton
open Model Geodesics ClosedGeodesics ClosedGeodesicsAxis ClosedGeodesicsLoops ClosedGeodesicsHomotopy
open Straightening.Carriers Straightening.Simplicity Straightening.SimpleGeodesics
open BersDraft.HyperellipticQuotientCuffAxis
open HyperellipticQuotientG9SeparatorBasedAxis HyperellipticQuotientG9SeparatorDeckCommutator
open scoped UpperHalfPlane

variable {X : GenusTwo} {g : X.val.group}

private theorem period_range (a : AxisData X.val g) (s : ℝ) :
    range (fun t : unitInterval => X.val.projection (axisLift a (s + (t : ℝ)))) =
      X.val.projection '' carrier g := by
  let f := X.val.projection ∘ axisLift a
  have hf : range f = X.val.projection '' carrier g := by
    rw [← axisCarrier_eq_carrier a, axisCarrier, ← range_comp]
  rw [← hf]
  apply Subset.antisymm
  · intro y hy
    obtain ⟨t, ht⟩ := hy
    exact ⟨s + (t : ℝ), ht⟩
  · rw [periodic_range_eq_image_Ico f (projected_axis_periodic a) s]
    intro y hy
    obtain ⟨v, hv, he⟩ := hy
    let t : unitInterval := ⟨v - s, sub_nonneg.mpr hv.1, by linarith [hv.2]⟩
    refine ⟨t, ?_⟩
    change f (s + (v - s)) = y
    exact (congrArg f (show s + (v - s) = v by linarith)).trans he

private theorem period_injective (a : AxisData X.val g) (s : ℝ)
    (ha : InjOn (X.val.projection ∘ axisLift a) (Ico 0 1)) :
    InjOn (fun t : unitInterval => X.val.projection (axisLift a (s + (t : ℝ))))
      {t | (t : ℝ) < 1} := by
  intro t ht u hu he
  let f := X.val.projection ∘ axisLift a
  let q : ℝ := s + (t : ℝ)
  let r : ℝ := s + (u : ℝ)
  obtain ⟨v, m, hv, hq⟩ := reduce_period 0 q
  obtain ⟨w, n, hw, hr⟩ := reduce_period 0 r
  have hper := projected_axis_periodic a
  have hfirst : f q = f v := by
    rw [hq]
    simpa only [zsmul_eq_mul, mul_one] using hper.zsmul m v
  have hsecond : f r = f w := by
    rw [hr]
    simpa only [zsmul_eq_mul, mul_one] using hper.zsmul n w
  have hvw := ha (by simpa only [zero_add] using hv) (by simpa only [zero_add] using hw)
    (hfirst.symm.trans ((show f q = f r from he).trans hsecond))
  have hqI : q ∈ Ico s (s + 1) := by
    refine ⟨le_add_of_nonneg_right t.property.1, ?_⟩
    change s + (t : ℝ) < s + 1
    exact add_lt_add_of_le_of_lt le_rfl ht
  have hrI : r ∈ Ico s (s + 1) := by
    refine ⟨le_add_of_nonneg_right u.property.1, ?_⟩
    change s + (u : ℝ) < s + 1
    exact add_lt_add_of_le_of_lt le_rfl hu
  have hqr : r = q := eq_of_int_difference hqI hrI (n := n - m) (by
    rw [hq, hr, hvw, Int.cast_sub]
    ring)
  exact Subtype.ext (add_left_cancel hqr.symm)

/-- An embedded period based at any lift of the common point on this axis. -/
theorem exists_embedded_period (a : AxisData X.val g) {z : ℍ} (hz : z ∈ carrier g)
    (ha : InjOn (X.val.projection ∘ axisLift a) (Ico 0 1)) :
    ∃ p : Path (X.val.projection z) (X.val.projection z),
      BasedLift p z g ∧ InjOn p {t | (t : ℝ) < 1} ∧
        range p = X.val.projection '' carrier g := by
  rw [← axisCarrier_eq_carrier a] at hz
  obtain ⟨s, rfl⟩ := hz
  let P : Path (axisLift a s) ((g : ℍ ≃ᵢ ℍ) (axisLift a s)) :=
    ⟨⟨fun t => axisLift a (s + (t : ℝ)),
      (axis_continuous a).comp (continuous_const.add continuous_subtypeVal)⟩,
      (by change axisLift a (s + 0) = axisLift a s; rw [add_zero]),
      axisLift_add_one a s⟩
  let p := (P.map (projection_continuous X.val)).cast rfl
    (projection_invariant X.val g (axisLift a s)).symm
  exact ⟨p, ⟨P, fun _ => rfl⟩, period_injective a s ha, period_range a s⟩

/-- A once-around parametrization of the supplied geodesic through a
prescribed point over its trace. -/
theorem exists_embedded_period_at (c : SimpleGeodesic X.val) (z : ℍ)
    (hz : X.val.projection z ∈ range c.path) :
    ∃ (k : X.val.group) (p : Path (X.val.projection z) (X.val.projection z)),
      k ≠ 1 ∧ z ∈ carrier k ∧ X.val.projection '' carrier k = range c.path ∧
        BasedLift p z k ∧ InjOn p {t | (t : ℝ) < 1} ∧ range p = range c.path := by
  obtain ⟨k, hk, _, hc, hlen⟩ := simpleGeodesic_class X.val c
  obtain ⟨a⟩ := axisData_nonempty X.val k hk.1
  have htrace : range c.path = X.val.projection '' carrier k :=
    (range_periodic_cuff c).symm.trans (simpleGeodesic_range_eq_projected_carrier c a hc hlen)
  rw [htrace] at hz
  obtain ⟨w, hw, hwz⟩ := hz
  obtain ⟨j, hj⟩ := (projection_eq_iff_deck X.val w z).mp hwz
  have hjk : j * k * j⁻¹ ≠ 1 := by
    intro he
    apply hk.1
    calc
      k = j⁻¹ * (j * k * j⁻¹) * j := by group
      _ = 1 := by rw [he, mul_one, inv_mul_cancel]
  have hz' : z ∈ carrier (j * k * j⁻¹) := by
    rw [carrier_conj]
    exact ⟨w, hw, hj⟩
  have htr' : X.val.projection '' carrier (j * k * j⁻¹) = range c.path := by
    rw [htrace, carrier_conj, Set.image_image]
    exact congrArg (fun f : ℍ → X.val.carrier => f '' carrier k)
      (funext (projection_invariant X.val j))
  obtain ⟨p, ⟨P, hP⟩, hs, hr⟩ := exists_embedded_period a hw
    (simpleGeodesic_axis_injective c a hc hlen)
  let e : ℍ ≃ᵢ ℍ := j
  have hcenter : e w = z := hj
  have hend : ((j * k * j⁻¹ : X.val.group) : ℍ ≃ᵢ ℍ) z = e ((k : ℍ ≃ᵢ ℍ) w) := by
    change e ((k : ℍ ≃ᵢ ℍ) (e.symm z)) = _
    rw [← hcenter, e.symm_apply_apply]
  let p' := p.cast hwz.symm hwz.symm
  have hP' : BasedLift p' z (j * k * j⁻¹) := by
    refine ⟨(P.map e.continuous).cast hj.symm hend, fun t => ?_⟩
    change X.val.projection (e (P t)) = p t
    exact (projection_invariant X.val j (P t)).trans (hP t)
  exact ⟨j * k * j⁻¹, p', hjk, hz', htr', hP', hs, hr.trans htrace.symm⟩

/-- Use the embedded periods, with their chosen orientations, in the
boundary word. Every representative of that word is essential. -/
theorem exists_embedded_commutator_periods (α β : SimpleGeodesic X.val) {x : X.val.carrier}
    (hα : x ∈ range α.path) (hβ : x ∈ range β.path)
    (hne : range α.path ≠ range β.path) :
    ∃ a b : Path x x, range a = range α.path ∧ range b = range β.path ∧
      InjOn a {t | (t : ℝ) < 1} ∧ InjOn b {t | (t : ℝ) < 1} ∧
      ∀ (y : X.val.carrier) (p : Path y y),
        FreeHomotopic X.val (((a.trans b).trans a.symm).trans b.symm) p →
          ¬ p.Homotopic (Path.refl y) := by
  obtain ⟨z, rfl⟩ := projection_surjective X.val x
  obtain ⟨g, a, hg, hgz, htrg, ha, hai, har⟩ := exists_embedded_period_at α z hα
  obtain ⟨k, b, hk, hkz, htrk, hb, hbi, hbr⟩ := exists_embedded_period_at β z hβ
  have hd : carrier g ≠ carrier k := by
    intro he
    apply hne
    rw [← htrg, ← htrk, he]
  have hc : Crosses g k := ⟨hg, hk, hd, z, hgz, hkz⟩
  exact ⟨a, b, har, hbr, hai, hbi, fun _ p hp => essential_of_commutator_class a b p ha hb hc hp⟩

end Bolza.HyperellipticQuotientG9SeparatorEmbeddedPeriods
