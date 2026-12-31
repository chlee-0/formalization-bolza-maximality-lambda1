/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorDeckCommutator
public import Bolza.PaperSkeleton.Straightening.SimpleGeodesics
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffAxis
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorBasedAxis

open Set Bolza.PaperSkeleton
open Model Geodesics ClosedGeodesics ClosedGeodesicsAxis ClosedGeodesicsLoops ClosedGeodesicsHomotopy
open Straightening.Carriers Straightening.Simplicity Straightening.SimpleGeodesics
open Bolza.ThinPartFermi Bolza.ThinPartUniformizingAction
open BersDraft.HyperellipticQuotientCuffAxis
open HyperellipticQuotientG9SeparatorDeckCommutator
open scoped UpperHalfPlane

variable {X : GenusTwo}

private theorem projected_carrier_at (c : SimpleGeodesic X.val)
    (z : ℍ) (hz : X.val.projection z ∈ range c.path) :
    ∃ g : X.val.group, g ≠ 1 ∧ z ∈ carrier g ∧ X.val.projection '' carrier g = range c.path := by
  obtain ⟨k, hk, _, hrep, hlen⟩ := simpleGeodesic_class X.val c
  obtain ⟨a⟩ := axisData_nonempty X.val k hk.1
  have htrace : range c.path = X.val.projection '' carrier k :=
    (range_periodic_cuff c).symm.trans (simpleGeodesic_range_eq_projected_carrier c a hrep hlen)
  rw [htrace] at hz
  obtain ⟨w, hw, hwz⟩ := hz
  obtain ⟨j, hj⟩ := (projection_eq_iff_deck X.val w z).mp hwz
  refine ⟨j * k * j⁻¹, ?_, ?_, ?_⟩
  · intro he
    apply hk.1
    calc
      k = j⁻¹ * (j * k * j⁻¹) * j := by group
      _ = 1 := by rw [he, mul_one, inv_mul_cancel]
  · rw [carrier_conj]
    exact ⟨w, hw, hj⟩
  · rw [htrace, carrier_conj, Set.image_image]
    exact congrArg (fun f : ℍ → X.val.carrier => f '' carrier k)
      (funext (projection_invariant X.val j))

private theorem axis_continuous {g : X.val.group} (a : AxisData X.val g) :
    Continuous (axisLift a) :=
  (nativeSL2 a.matrix).continuous.comp
    ((lift_continuous (translationLength X.val g)).comp (continuous_const.prodMk continuous_id))

/-- A single period of a deck axis projected from the prescribed lift
of the basepoint, with the whole projected carrier as its trace. -/
theorem exists_based_axis_loop {g : X.val.group} (hg : g ≠ 1) {z : ℍ} (hz : z ∈ carrier g) :
    ∃ p : Path (X.val.projection z) (X.val.projection z),
      BasedLift p z g ∧ range p = X.val.projection '' carrier g := by
  obtain ⟨a⟩ := axisData_nonempty X.val g hg
  rw [← axisCarrier_eq_carrier a] at hz
  obtain ⟨s, rfl⟩ := hz
  let P : Path (axisLift a s) ((g : ℍ ≃ᵢ ℍ) (axisLift a s)) :=
    ⟨⟨fun t => axisLift a (s + (t : ℝ)), (axis_continuous a).comp
      (continuous_const.add continuous_subtypeVal)⟩,
      (by
        change axisLift a (s + 0) = axisLift a s
        rw [add_zero]),
      axisLift_add_one a s⟩
  let p := (P.map (projection_continuous X.val)).cast rfl
    (projection_invariant X.val g (axisLift a s)).symm
  refine ⟨p, ⟨P, fun _ => rfl⟩, ?_⟩
  let f := X.val.projection ∘ axisLift a
  have hf : range f = X.val.projection '' carrier g := by
    rw [← axisCarrier_eq_carrier a, axisCarrier, ← range_comp]
  have hperiod : Function.Periodic f 1 := projected_axis_periodic a
  rw [← hf]
  apply Subset.antisymm
  · intro y hy
    obtain ⟨t, ht⟩ := hy
    refine ⟨s + (t : ℝ), ?_⟩
    change p t = y
    exact ht
  · rw [periodic_range_eq_image_Ico f hperiod s]
    intro y hy
    obtain ⟨v, hv, he⟩ := hy
    let t : unitInterval := ⟨v - s, by
      exact ⟨sub_nonneg.mpr hv.1, by linarith [hv.2]⟩⟩
    refine ⟨t, ?_⟩
    change f (s + (v - s)) = y
    exact (congrArg f (show s + (v - s) = v by linarith)).trans he

/-- Rebase the two traces at their common point, using two deck axes
through one lift of that point. Distinct traces give distinct axes. -/
theorem exists_based_crossing_loops (α β : SimpleGeodesic X.val) {x : X.val.carrier}
    (hα : x ∈ range α.path) (hβ : x ∈ range β.path)
    (hne : range α.path ≠ range β.path) :
    ∃ (z : ℍ) (g k : X.val.group) (a b : Path x x),
      X.val.projection z = x ∧ range a = range α.path ∧ range b = range β.path ∧
      BasedLift a z g ∧ BasedLift b z k ∧ Crosses g k := by
  obtain ⟨z, rfl⟩ := projection_surjective X.val x
  obtain ⟨g, hg, hgz, htrg⟩ := projected_carrier_at α z hα
  obtain ⟨k, hk, hkz, htrk⟩ := projected_carrier_at β z hβ
  obtain ⟨a, ha, hra⟩ := exists_based_axis_loop hg hgz
  obtain ⟨b, hb, hrb⟩ := exists_based_axis_loop hk hkz
  have hd : carrier g ≠ carrier k := by
    intro he
    apply hne
    rw [← htrg, ← htrk, he]
  exact ⟨z, g, k, a, b, rfl, hra.trans htrg, hrb.trans htrk, ha, hb,
    hg, hk, hd, z, hgz, hkz⟩

/-- Any boundary representative of the selected based commutator is
essential. Its construction as an embedded loop is a separate step. -/
theorem exists_essential_commutator_class (α β : SimpleGeodesic X.val) {x : X.val.carrier}
    (hα : x ∈ range α.path) (hβ : x ∈ range β.path)
    (hne : range α.path ≠ range β.path) :
    ∃ a b : Path x x, range a = range α.path ∧ range b = range β.path ∧
      ∀ (y : X.val.carrier) (p : Path y y),
        FreeHomotopic X.val (((a.trans b).trans a.symm).trans b.symm) p →
          ¬ p.Homotopic (Path.refl y) := by
  obtain ⟨z, g, k, a, b, hz, ha, hb, hla, hlb, hc⟩ := exists_based_crossing_loops α β hα hβ hne
  exact ⟨a, b, ha, hb, fun _ p hp => essential_of_commutator_class a b p hla hlb hc hp⟩

end Bolza.HyperellipticQuotientG9SeparatorBasedAxis
