/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Straightening.Simplicity
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.AxisSeparation

open Set Metric Model ClosedGeodesics ClosedGeodesicsAxis ClosedGeodesicsFinite
open Straightening.Carriers Straightening.AxisTranslations Straightening.Simplicity
open scoped UpperHalfPlane

variable {X : Surface}

theorem carrier_closed (g : X.group) : IsClosed (carrier g) :=
  isClosed_eq (continuous_id.dist (g : ℍ ≃ᵢ ℍ).continuous) continuous_const

private theorem translate_carrier_mem (k g : X.group) {z : ℍ} (hz : z ∈ carrier g) :
    (k : ℍ ≃ᵢ ℍ) z ∈ carrier (k * g * k⁻¹) := by
  rw [carrier_conj]
  exact mem_image_of_mem _ hz

private theorem compact_period (g : X.group) (a : AxisData X g) :
    IsCompact (axisLift a '' Icc (0 : ℝ) 1) := by
  apply isCompact_Icc.image
  unfold axisLift
  exact (ThinPartUniformizingAction.nativeSL2 a.matrix).continuous.comp
    ((ThinPartFermi.lift_continuous _).comp (continuous_const.prodMk continuous_id))

private theorem period_bound {g : X.group} (a : AxisData X g) {z : ℍ}
    (hz : z ∈ axisLift a '' Icc (0 : ℝ) 1) :
    dist z (axisLift a 0) ≤ translationLength X g := by
  obtain ⟨t, ht, rfl⟩ := hz
  rw [axisLift_dist, sub_zero, abs_of_nonneg ht.1]
  exact mul_le_of_le_one_right a.positive.le ht.2

private theorem normalize_point {g : X.group} (a : AxisData X g) {z : ℍ}
    (hz : z ∈ carrier g) :
    ∃ (n : ℤ) (u : ℍ), u ∈ axisLift a '' Icc (0 : ℝ) 1 ∧
      ((g ^ n : X.group) : ℍ ≃ᵢ ℍ) u = z := by
  rw [← axisCarrier_eq_carrier a] at hz
  obtain ⟨t, rfl⟩ := hz
  obtain ⟨s, n, hs, hts⟩ := reduce_period 0 t
  refine ⟨n, axisLift a s, ⟨s, ⟨hs.1, ?_⟩, rfl⟩, ?_⟩
  · simpa only [zero_add] using hs.2.le
  · rw [hts, axisLift_add_int]

private theorem power_carrier (g : X.group) (a : AxisData X g) (n : ℤ) :
    ((g ^ n : X.group) : ℍ ≃ᵢ ℍ) '' carrier g = carrier g := by
  rw [← axisCarrier_eq_carrier a]
  exact shifts_image_eq a (shifts_zpow a (shifts_generator a) n)

private theorem disjoint_after_power {g h : X.group} (a : AxisData X g)
    (hd : Disjoint (carrier g) (carrier h)) (n : ℤ) :
    Disjoint (carrier g) (carrier ((g ^ n)⁻¹ * h * ((g ^ n)⁻¹)⁻¹)) := by
  rw [carrier_conj, ← zpow_neg, ← power_carrier g a (-n)]
  exact (Set.disjoint_image_iff (((g ^ (-n) : X.group) : ℍ ≃ᵢ ℍ).injective)).mpr hd

/-- A periodic axis has one positive distance bound from all deck translates
of a second axis that are disjoint from it. -/
theorem separated_translates {g h : X.group} (a : AxisData X g) :
    ∃ r > 0, ∀ k : X.group,
      Disjoint (carrier g) (carrier (k * h * k⁻¹)) →
      ∀ z ∈ carrier g, ∀ w ∈ carrier (k * h * k⁻¹), r ≤ dist z w := by
  let P := axisLift a '' Icc (0 : ℝ) 1
  let B := closedBall (axisLift a 0) (translationLength X g + 1)
  let F : Set X.group := {v | ∃ u ∈ B, dist u ((v : ℍ ≃ᵢ ℍ) u) ≤ translationLength X h}
  let S : Set X.group := {v ∈ F | Disjoint (carrier g) (carrier v)}
  have hF : F.Finite :=
    ThinPartNativeMinimum.finite_motions X.group X.disjoint B (isCompact_closedBall _ _) _
  have hS : S.Finite := hF.subset fun _ hv => hv.1
  have hclosed : IsClosed (⋃ v ∈ S, carrier v) :=
    hS.isClosed_biUnion fun v _ => carrier_closed v
  have hdisj : Disjoint P (⋃ v ∈ S, carrier v) := by
    rw [Set.disjoint_iUnion_right]
    intro v
    rw [Set.disjoint_iUnion_right]
    intro hv
    apply hv.2.mono_left
    rw [← axisCarrier_eq_carrier a]
    exact image_subset_range _ _
  obtain ⟨δ, hδ, hdist⟩ := Metric.exists_pos_forall_lt_edist (compact_period g a) hclosed hdisj
  refine ⟨min (δ : ℝ) 1, lt_min (by exact_mod_cast hδ) zero_lt_one, ?_⟩
  intro k hk z hz w hw
  by_cases hb : 1 ≤ dist z w
  · exact (min_le_right _ _).trans hb
  obtain ⟨n, u, hu, he⟩ := normalize_point a hz
  let j : X.group := (g ^ n)⁻¹
  let v : X.group := j * (k * h * k⁻¹) * j⁻¹
  let w' := (j : ℍ ≃ᵢ ℍ) w
  have huv : dist u w' = dist z w := by
    rw [← he]
    change dist u ((j : ℍ ≃ᵢ ℍ) w) = _
    have hh := (j : ℍ ≃ᵢ ℍ).dist_eq (((g ^ n : X.group) : ℍ ≃ᵢ ℍ) u) w
    change dist (((g ^ n : X.group) : ℍ ≃ᵢ ℍ).symm (((g ^ n : X.group) : ℍ ≃ᵢ ℍ) u))
      ((j : ℍ ≃ᵢ ℍ) w) = _ at hh
    rwa [IsometryEquiv.symm_apply_apply] at hh
  have hwv : w' ∈ carrier v := translate_carrier_mem j _ hw
  have hB : w' ∈ B := by
    apply mem_closedBall.mpr
    have ht := dist_triangle w' u (axisLift a 0)
    rw [dist_comm w' u, huv] at ht
    linarith [period_bound a hu, lt_of_not_ge hb]
  have hlen : translationLength X v = translationLength X h := by
    have heq : v = (j * k) * h * (j * k)⁻¹ := by dsimp [v]; group
    exact (translationLength_eq_of_isConj X (isConj_iff.mpr ⟨j * k, heq.symm⟩)).symm
  have hvS : v ∈ S := by
    refine ⟨⟨w', hB, ?_⟩, disjoint_after_power a hk n⟩
    change dist w' ((v : ℍ ≃ᵢ ℍ) w') = translationLength X v at hwv
    rw [hwv, hlen]
  have hδ' := hdist u hu w' (mem_iUnion₂.mpr ⟨v, hvS, hwv⟩)
  rw [edist_nndist, ENNReal.coe_lt_coe] at hδ'
  have hreal : (δ : ℝ) < dist u w' := hδ'
  exact (min_le_left _ _).trans (le_of_lt (hreal.trans_le huv.le))

end Bolza.PaperSkeleton.MetricPants.AxisSeparation
