/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.YangYau.DegreeEnergyChart
import Bolza.PaperSkeleton.YangYau.DegreeEnergyCount
import Bolza.PaperSkeleton.YangYau.DegreeEnergyFibres
import Bolza.ThinPartStereographicVolume
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Volume
import TauCeti.Geometry.Manifold.Polish
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.PaperSkeleton.YangYau.DegreeEnergyArea

open Bundle MeasureTheory Set TauCeti TauCeti.RiemannSurface
open scoped ContDiff ENNReal Manifold
open Model ThinPartFermi DegreeEnergyBase DegreeEnergyChart DegreeEnergyCount DegreeEnergyFibres

local notation "P" => 𝓘(ℝ, Plane)
local notation "σ" => riemannianVolume (𝓡 2) RoundSphere

variable {X : Surface} [ChartedSpace ℂ X.carrier] [IsManifold 𝓘(ℂ) 1 X.carrier]
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [PreconnectedSpace Y]
  [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]

private theorem regular_preimage_full_measure (p : FiniteHolomorphicMap X.carrier Y)
    (e : Y ≃ₜ RoundSphere) :
    (Model.volume X).restrict (roundMap p e ⁻¹' (branchSet p e)ᶜ) = Model.volume X := by
  have hn : Model.volume X (roundMap p e ⁻¹' branchSet p e) = 0 := by
    rw [Model.volume, ThinPartSourceAtlasVolume.atlasVolume_eq X.group X.disjoint X.projection
      X.quotient X.projection_eq X.localDiffeo X.pullback]
    exact ThinPartStereographicVolume.countable_null X.group X.disjoint X.projection X.quotient
      X.projection_eq X.localDiffeo X.pullback _ (preimage_branchSet_finite p e).countable
  exact Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.mp hn)

/-- Sum the one-chart change-of-variables identities. On the complement of the
finite branch-value set the sum of image indicators equals the holomorphic degree. -/
theorem lintegral_factor_eq_degree_mul (p : FiniteHolomorphicMap X.carrier Y)
    (e : Y ≃ₜ RoundSphere) (hf : ContMDiff P (𝓡 2) ∞ (roundMap p e))
    {a : X.carrier → ℝ} (ha : ConformalFactor X (roundMap p e) a) (hameas : Measurable a) :
    (∫⁻ x, ENNReal.ofReal (a x) ∂Model.volume X) = (degree p : ℝ≥0∞) * σ univ := by
  classical
  let f := roundMap p e
  let S := f ⁻¹' (branchSet p e)ᶜ
  obtain ⟨D, hD, hd, hcover, hlocal⟩ := regular_partition p e
  have hinj (n : ℕ) : InjOn f (D n) := (hlocal n).choose_spec.2
  have hmeas (n : ℕ) : MeasurableSet (f '' D n) :=
    (hD n).image_of_continuousOn_injOn_chartedSpace Plane (EuclideanSpace ℝ (Fin 2))
      hf.continuous.continuousOn (hinj n)
  have hpiece (n : ℕ) :
      (∫⁻ x in D n, ENNReal.ofReal (a x) ∂Model.volume X) = σ (f '' D n) := by
    obtain ⟨q, hq, hqinj⟩ := hlocal n
    exact chart_lintegral_factor hf ha hameas (chartAt Plane q)
      (IsManifold.chart_mem_maximalAtlas q) (hD n) hq hqinj
  have hcount : (fun y => ∑' n, (f '' D n).indicator (1 : RoundSphere → ℝ≥0∞) y) =ᵐ[σ]
      fun _ => (degree p : ℝ≥0∞) := by
    have hn : σ (branchSet p e) = 0 := (branchSet_finite p e).measure_zero σ
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hn] with y hy
    have he : S ∩ f ⁻¹' {y} = f ⁻¹' {y} := by
      refine inter_eq_right.mpr ?_
      intro x hx
      have hxy : f x = y := mem_singleton_iff.mp hx
      change f x ∉ branchSet p e
      simpa only [hxy] using hy
    change (∑' n, (f '' D n).indicator (1 : RoundSphere → ℝ≥0∞) y) = _
    rw [tsum_image_indicator_eq_encard D hd hinj y, hcover]
    change ((S ∩ f ⁻¹' {y}).encard : ℝ≥0∞) = _
    rw [he, regular_fibre_encard p e hy] <;> simp
  calc
    _ = ∫⁻ x in ⋃ n, D n, ENNReal.ofReal (a x) ∂Model.volume X := by
      rw [hcover, regular_preimage_full_measure p e]
    _ = ∑' n, σ (f '' D n) := (lintegral_iUnion hD hd _).trans (tsum_congr hpiece)
    _ = ∑' n, ∫⁻ y, (f '' D n).indicator (fun _ : RoundSphere => (1 : ℝ≥0∞)) y ∂σ :=
      tsum_congr fun n => (lintegral_indicator_one (hmeas n)).symm
    _ = ∫⁻ y, ∑' n, (f '' D n).indicator (1 : RoundSphere → ℝ≥0∞) y ∂σ :=
      (lintegral_tsum (fun n => (measurable_const.indicator (hmeas n)).aemeasurable)).symm
    _ = (degree p : ℝ≥0∞) * σ univ := by rw [lintegral_congr_ae hcount, lintegral_const]

/-- Integrating the squared dilation against the installed source volume gives
the exact round area with multiplicity. -/
theorem integral_factor_eq_degree_mul_round_area (p : FiniteHolomorphicMap X.carrier Y)
    (e : Y ≃ₜ RoundSphere) (hf : ContMDiff P (𝓡 2) ∞ (roundMap p e))
    {a : X.carrier → ℝ} (ha : ConformalFactor X (roundMap p e) a) (hameas : Measurable a)
    (hint : Integrable a (Model.volume X)) :
    (∫ x, a x ∂Model.volume X) = (degree p : ℝ) * (4 * Real.pi) := by
  have hnn := conformalFactor_nonneg ha
  have h := lintegral_factor_eq_degree_mul p e hf ha hameas
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)] at h
  have hmass : (σ univ).toReal = 4 * Real.pi := by
    change riemannianTotalVolume (𝓡 2) RoundSphere = _
    rw [riemannianTotalVolume_sphere, roundSphereVolume_two]
  have hreal := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (integral_nonneg hnn), ENNReal.toReal_mul,
    ENNReal.toReal_natCast, hmass] at hreal
  exact hreal

end Bolza.PaperSkeleton.YangYau.DegreeEnergyArea
