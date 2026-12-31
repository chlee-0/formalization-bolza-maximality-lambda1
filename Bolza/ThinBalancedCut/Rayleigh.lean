/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Model

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThinBalancedCut.Rayleigh
open MeasureTheory Filter
open scoped UpperHalfPlane InnerProductSpace
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartAmbientScalarH1

private theorem inner_combination {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a b : ℝ) (u v : H) :
    ⟪a • u + b • v, a • u + b • v⟫_ℝ =
      a ^ 2 * ⟪u, u⟫_ℝ + b ^ 2 * ⟪v, v⟫_ℝ + 2 * a * b * ⟪u, v⟫_ℝ := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm v u]
  ring

/-- Scalar orthogonality for L2 representatives with disjoint supports almost everywhere. -/
theorem scalar_cross_zero {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (u v : Lp ℝ 2 μ) (h : ∀ᵐ y ∂μ, u y = 0 ∨ v y = 0) :
    ⟪u, v⟫_ℝ = 0 := by
  rw [L2.inner_def]
  calc
    _ = ∫ _ : Y, (0 : ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [h] with y hy
      rcases hy with hu | hv
      · rw [hu, inner_zero_left]
      · rw [hv, inner_zero_right]
    _ = _ := integral_zero _ _

section Native
variable {Γ : Subgroup (ℍ ≃ᵢ ℍ)} {h : LocalDisjoint Γ}
variable (A : ThinPartAmbientL2.Cover Γ h) (ha : AnalyticAction Γ)
variable [IsFiniteMeasure (ThinPartAmbientVolume.metricVolume Γ h)]
local instance h1Normed : NormedAddCommGroup (ScalarH1 A ha) := scalarNormedGroup A ha
local instance h1Inner : InnerProductSpace ℝ (ScalarH1 A ha) := scalarInnerProduct A ha
local notation "V" => ThinPartAmbientCentering.valueLinear A ha
local notation "D" => ThinPartAmbientResolvent.dirichlet A ha

private theorem value_mass_combination (a b : ℝ) (u v : ScalarH1 A ha)
    (hM : ⟪V u, V v⟫_ℝ = 0) :
    ‖V (a • u + b • v)‖ ^ 2 = a ^ 2 * ‖V u‖ ^ 2 + b ^ 2 * ‖V v‖ ^ 2 := by
  rw [map_add, map_smul, map_smul]
  simpa only [real_inner_self_eq_norm_sq, hM, mul_zero, add_zero] using
    inner_combination a b (V u) (V v)

private theorem energy_combination (a b : ℝ) (u v : ScalarH1 A ha) (hD : D u v = 0) :
    D (a • u + b • v) (a • u + b • v) = a ^ 2 * D u u + b ^ 2 * D v v := by
  have hl (w : ScalarH1 A ha) : value A ha w = V w :=
    (ThinPartAmbientCentering.valueLinear_apply A ha w).symm
  unfold ThinPartAmbientResolvent.dirichlet at hD ⊢
  rw [hl u, hl v] at hD
  rw [hl (a • u + b • v), hl u, hl v]
  let G := (scalarH1Equiv A ha).symm
  change ⟪G u, G v⟫_ℝ - ⟪V u, V v⟫_ℝ = 0 at hD
  change ⟪G (a • u + b • v), G (a • u + b • v)⟫_ℝ -
      ⟪V (a • u + b • v), V (a • u + b • v)⟫_ℝ =
    a ^ 2 * (⟪G u, G u⟫_ℝ - ⟪V u, V u⟫_ℝ) +
      b ^ 2 * (⟪G v, G v⟫_ℝ - ⟪V v, V v⟫_ℝ)
  have hG : ⟪G (a • u + b • v), G (a • u + b • v)⟫_ℝ =
      a ^ 2 * ⟪G u, G u⟫_ℝ + b ^ 2 * ⟪G v, G v⟫_ℝ +
        2 * a * b * ⟪G u, G v⟫_ℝ := by
    rw [map_add, map_smul, map_smul]
    exact inner_combination a b (G u) (G v)
  have hV : ⟪V (a • u + b • v), V (a • u + b • v)⟫_ℝ =
      a ^ 2 * ⟪V u, V u⟫_ℝ + b ^ 2 * ⟪V v, V v⟫_ℝ +
        2 * a * b * ⟪V u, V v⟫_ℝ := by
    rw [map_add, map_smul, map_smul]
    exact inner_combination a b (V u) (V v)
  rw [hG, hV]
  linear_combination 2 * a * b * hD

/-- The full H1 Rayleigh principle applied to the mean-zero vector in the span of a pair. -/
theorem native_two_function_bound
    (u v : ScalarH1 A ha) (hu : 0 < ‖value A ha u‖ ^ 2) (hv : 0 < ‖value A ha v‖ ^ 2)
    (hM : ⟪value A ha u, value A ha v⟫_ℝ = 0) (hD : D u v = 0) :
    ThinPartAmbientEigenspaces.firstValue A ha ≤
      max (D u u / ‖value A ha u‖ ^ 2) (D v v / ‖value A ha v‖ ^ 2) := by
  let I := (ThinPartAmbientPoincare.integralMap (h := h)).toLinearMap.comp V
  let F := ThinPartAmbientEigenspaces.firstValue A ha
  let Q := max (D u u / ‖V u‖ ^ 2) (D v v / ‖V v‖ ^ 2)
  rw [← ThinPartAmbientCentering.valueLinear_apply A ha u] at hu
  rw [← ThinPartAmbientCentering.valueLinear_apply A ha v] at hv
  rw [← ThinPartAmbientCentering.valueLinear_apply A ha u,
    ← ThinPartAmbientCentering.valueLinear_apply A ha v] at hM ⊢
  change F ≤ Q
  have hfirst (w : ScalarH1 A ha) (hw : I w = 0) : F * ‖V w‖ ^ 2 ≤ D w w := by
    have hm : value A ha w ∈ ThinPartAmbientFirstEigenvalue.meanZero (h := h) := by
      change ThinPartAmbientPoincare.integralMap (value A ha w) = 0
      rw [← ThinPartAmbientCentering.valueLinear_apply]
      exact hw
    rw [ThinPartAmbientCentering.valueLinear_apply A ha w]
    exact ThinPartAmbientEigenspaces.firstValue_bound A ha w hm
  by_cases hzero : I u = 0
  · exact ((le_div_iff₀ hu).2 (hfirst u hzero)).trans (le_max_left _ _)
  · let a := I v
    let b := -I u
    have hb : 0 < b ^ 2 := sq_pos_of_ne_zero (neg_ne_zero.mpr hzero)
    let w := a • u + b • v
    have hw : I w = 0 := by
      simp only [w, map_add, map_smul, smul_eq_mul, a, b]
      ring
    have hm := value_mass_combination A ha a b u v hM
    have he := energy_combination A ha a b u v hD
    change ‖V w‖ ^ 2 = _ at hm
    change D w w = _ at he
    have hpos : 0 < ‖V w‖ ^ 2 := by
      rw [hm]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hu.le) (mul_pos hb hv)
    have heu : D u u ≤ Q * ‖V u‖ ^ 2 := (div_le_iff₀ hu).mp (le_max_left _ _)
    have hev : D v v ≤ Q * ‖V v‖ ^ 2 := (div_le_iff₀ hv).mp (le_max_right _ _)
    have hupper : D w w ≤ Q * ‖V w‖ ^ 2 := by
      rw [hm, he]
      calc
        _ ≤ a ^ 2 * (Q * ‖V u‖ ^ 2) + b ^ 2 * (Q * ‖V v‖ ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left heu (sq_nonneg _))
            (mul_le_mul_of_nonneg_left hev (sq_nonneg _))
        _ = _ := by ring
    exact le_of_mul_le_mul_right ((hfirst w hw).trans hupper) hpos

end Native

open PaperSkeleton.Model

/-- The trial pair bound for the packed surface's intrinsic first spectral value. -/
theorem two_function_bound (X : Surface) (A : ThinPartAmbientL2.Cover X.group X.disjoint)
    (u v : ThinPartSourceH1.ScalarH1 X.group X.disjoint X.projection X.quotient
      X.projection_eq X.localDiffeo X.pullback A)
    (hu : 0 < ‖ThinPartSourceH1.value X.group X.disjoint X.projection X.quotient
      X.projection_eq X.localDiffeo X.pullback A u‖ ^ 2)
    (hv : 0 < ‖ThinPartSourceH1.value X.group X.disjoint X.projection X.quotient
      X.projection_eq X.localDiffeo X.pullback A v‖ ^ 2)
    (hM : ⟪ThinPartSourceH1.value X.group X.disjoint X.projection X.quotient
      X.projection_eq X.localDiffeo X.pullback A u,
      ThinPartSourceH1.value X.group X.disjoint X.projection X.quotient
      X.projection_eq X.localDiffeo X.pullback A v⟫_ℝ = 0)
    (hD : ThinPartSourceOperator.dirichlet X.group X.disjoint X.projection X.quotient
      X.projection_eq X.localDiffeo X.pullback A u v = 0) :
    lambda1 X ≤
      max (ThinPartSourceOperator.dirichlet X.group X.disjoint X.projection X.quotient
        X.projection_eq X.localDiffeo X.pullback A u u /
          ‖ThinPartSourceH1.value X.group X.disjoint X.projection X.quotient
            X.projection_eq X.localDiffeo X.pullback A u‖ ^ 2)
        (ThinPartSourceOperator.dirichlet X.group X.disjoint X.projection X.quotient
          X.projection_eq X.localDiffeo X.pullback A v v /
            ‖ThinPartSourceH1.value X.group X.disjoint X.projection X.quotient
              X.projection_eq X.localDiffeo X.pullback A v‖ ^ 2) := by
  letI := regularMetric X
  letI : CompactSpace (Ambient X.group) := X.quotient.symm.compactSpace
  letI := ThinPartUniformizingAction.finite_volume X.group X.disjoint
    (ThinPartIsometryAnalytic.groups_analytic X.group)
  rw [show lambda1 X = ThinPartSourceThin.firstValue X.group X.disjoint X.quotient A from
    ThinPartIntrinsicSpectrum.lambda1_eq_firstValue X.group X.disjoint X.projection X.quotient
      X.projection_eq X.localDiffeo X.pullback A]
  let e := ThinPartSourceH1.h1Equiv X.group X.disjoint X.projection X.quotient
    X.projection_eq X.localDiffeo X.pullback A
  let U := ThinPartSourceVolume.scalarL2Equiv X.group X.disjoint X.projection X.quotient
    X.projection_eq X.localDiffeo X.pullback
  have hV (w : ThinPartSourceH1.ScalarH1 X.group X.disjoint X.projection X.quotient
      X.projection_eq X.localDiffeo X.pullback A) :=
    ThinPartSourceOperator.value_pull X.group X.disjoint X.projection X.quotient
      X.projection_eq X.localDiffeo X.pullback A w
  have hb := native_two_function_bound A (ThinPartIsometryAnalytic.groups_analytic X.group)
    (e u) (e v) (by rw [hV, U.norm_map]; exact hu) (by rw [hV, U.norm_map]; exact hv)
    (by rw [hV, hV, U.inner_map_map]; exact hM)
    (by rwa [ThinPartSourceOperator.dirichlet_pull] at hD)
  rw [hV u, hV v, U.norm_map, U.norm_map] at hb
  rw [ThinPartSourceOperator.dirichlet_pull X.group X.disjoint X.projection X.quotient
      X.projection_eq X.localDiffeo X.pullback A u u,
    ThinPartSourceOperator.dirichlet_pull X.group X.disjoint X.projection X.quotient
      X.projection_eq X.localDiffeo X.pullback A v v]
  exact hb

end Bolza.ThinBalancedCut.Rayleigh
