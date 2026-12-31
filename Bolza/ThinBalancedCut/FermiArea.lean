/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartFermiMetricVolume

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThinBalancedCut.FermiArea
open Set MeasureTheory
open scoped ENNReal BigOperators
open ThinPartFermi

/-- One angular period and positive inward radius. -/
def halfStrip : Set Plane := Ioi 0 ×ˢ Ioc 0 1

/-- Integration of a radial test over the actual Fermi density and one angular period. -/
theorem radial_lintegral (ell : ℝ) (hell : 0 ≤ ell) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ p in halfStrip, g p.1 ∂ThinPartFermiVolume.area ell) =
      ENNReal.ofReal ell * ∫⁻ r in Ioi (0 : ℝ), g r * ENNReal.ofReal (Real.cosh r) := by
  letI : SFinite (ThinPartFermiVolume.radialArea ell) := by
    unfold ThinPartFermiVolume.radialArea
    infer_instance
  rw [halfStrip, ThinPartFermiVolume.area_product, ← Measure.prod_restrict]
  have h := lintegral_prod_mul
    (μ := (ThinPartFermiVolume.radialArea ell).restrict (Ioi 0))
    (ν := (volume : Measure ℝ).restrict (Ioc 0 1))
    hg.aemeasurable (show AEMeasurable (fun _ : ℝ => (1 : ℝ≥0∞)) _ from aemeasurable_const)
  simp only [lintegral_const, one_mul, mul_one, Measure.restrict_apply_univ, Real.volume_Ioc,
    sub_zero, ENNReal.ofReal_one] at h
  rw [h, ThinPartFermiVolume.radialArea,
    setLIntegral_withDensity_eq_setLIntegral_mul volume (by fun_prop) hg measurableSet_Ioi]
  have hg' : Measurable (fun r => g r * ENNReal.ofReal (Real.cosh r)) := hg.mul (by fun_prop)
  calc
    _ = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal ell *
        (g r * ENNReal.ofReal (Real.cosh r)) := by
      apply lintegral_congr
      intro r
      change ENNReal.ofReal (ell * Real.cosh r) * g r =
        ENNReal.ofReal ell * (g r * ENNReal.ofReal (Real.cosh r))
      rw [ENNReal.ofReal_mul hell]
      ac_rfl
    _ = _ := lintegral_const_mul (ENNReal.ofReal ell) hg'

/-- An overlap of images can only decrease the covered integral. The source
pieces form a disjoint measurable partition, so each is charged only once. -/
theorem covered_lintegral_le {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (ν : Measure Plane) (F : Plane → Y) (hF : Measurable F)
    (S : Set Y) (A : ℕ → Set Plane) (hA : ∀ n, MeasurableSet (A n))
    (hdisj : Pairwise (fun j k => Disjoint (A j) (A k)))
    (hcover : S ⊆ ⋃ n, F '' A n)
    (hmap : ∀ n, Measure.map F (ν.restrict (A n)) = μ.restrict (F '' A n))
    (f : Y → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in S, f x ∂μ) ≤ ∫⁻ p in ⋃ n, A n, f (F p) ∂ν := by
  calc
    _ ≤ ∫⁻ x in ⋃ n, F '' A n, f x ∂μ := lintegral_mono_set hcover
    _ ≤ ∑' n, ∫⁻ x in F '' A n, f x ∂μ := lintegral_iUnion_le _ _
    _ = ∑' n, ∫⁻ p in A n, f (F p) ∂ν := by
      congr 1
      funext n
      rw [← hmap n, lintegral_map hf hF]
    _ = _ := by rw [Measure.restrict_iUnion hdisj hA, lintegral_sum_measure]

/-- Radial area-formula bound for a side covered by finitely many Fermi maps.
The patches keep only points where the normal radius equals the requested distance. -/
theorem normal_cover_lintegral_le {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    {ι : Type*} [Fintype ι] (ell : ι → ℝ) (hell : ∀ i, 0 ≤ ell i)
    (F : ι → Plane → Y) (hF : ∀ i, Measurable (F i)) (S : Set Y)
    (A : ι → ℕ → Set Plane) (hA : ∀ i n, MeasurableSet (A i n))
    (hdisj : ∀ i, Pairwise (fun j k => Disjoint (A i j) (A i k)))
    (hstrip : ∀ i n, A i n ⊆ halfStrip)
    (hcover : S ⊆ ⋃ i, ⋃ n, F i '' A i n)
    (hmap : ∀ i n, Measure.map (F i) ((ThinPartFermiVolume.area (ell i)).restrict (A i n)) =
      μ.restrict (F i '' A i n))
    (d : Y → ℝ) (hd : Measurable d) (hrad : ∀ i n p, p ∈ A i n → d (F i p) = p.1)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x in S, g (d x) ∂μ) ≤
      ENNReal.ofReal (∑ i, ell i) * ∫⁻ r in Ioi (0 : ℝ), g r * ENNReal.ofReal (Real.cosh r) := by
  classical
  have hpiece (i : ι) :
      (∫⁻ x in ⋃ n, F i '' A i n, g (d x) ∂μ) ≤
        ENNReal.ofReal (ell i) * ∫⁻ r in Ioi (0 : ℝ), g r * ENNReal.ofReal (Real.cosh r) := by
    calc
      _ ≤ ∫⁻ p in ⋃ n, A i n, g (d (F i p)) ∂ThinPartFermiVolume.area (ell i) :=
        covered_lintegral_le μ _ (F i) (hF i) _ (A i) (hA i) (hdisj i) Subset.rfl
          (hmap i) _ (hg.comp hd)
      _ = ∫⁻ p in ⋃ n, A i n, g p.1 ∂ThinPartFermiVolume.area (ell i) := by
        apply setLIntegral_congr_fun (MeasurableSet.iUnion (hA i))
        intro p hp
        obtain ⟨n, hn⟩ := mem_iUnion.mp hp
        exact congrArg g (hrad i n p hn)
      _ ≤ ∫⁻ p in halfStrip, g p.1 ∂ThinPartFermiVolume.area (ell i) :=
        lintegral_mono_set (iUnion_subset (hstrip i))
      _ = _ := radial_lintegral _ (hell i) _ hg
  calc
    _ ≤ ∫⁻ x in ⋃ i, ⋃ n, F i '' A i n, g (d x) ∂μ := lintegral_mono_set hcover
    _ ≤ ∑' i, ∫⁻ x in ⋃ n, F i '' A i n, g (d x) ∂μ := lintegral_iUnion_le _ _
    _ ≤ ∑' i, ENNReal.ofReal (ell i) *
        ∫⁻ r in Ioi (0 : ℝ), g r * ENNReal.ofReal (Real.cosh r) :=
      ENNReal.tsum_le_tsum hpiece
    _ = _ := by
      rw [tsum_fintype, ← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun i _ => hell i)]

end Bolza.ThinBalancedCut.FermiArea
