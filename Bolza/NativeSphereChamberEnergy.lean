/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.NativeChamberWalls
import Bolza.ThinPartStereographicDerivatives
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The planar Dirichlet integral of the three sphere coordinates in
the native first-sheet chamber. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeSphereChamberEnergy

open Bundle Filter GluedCurve MeasureTheory Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold Topology

local notation "Plane" => ThinPartFermi.Plane
local notation "D" => ThinPartChamberTopology.domain
local notation "T" => ThinPartRealModel.coordinates '' D
local notation "sheet" => ThinPartPromotedSheets.charts NativeChamberFirstSheet.firstInclusion
  NativeChamberFirstSheet.firstInclusion_openEmbedding 0

/-- The degree-one trial is the actual sphere coordinate triple. -/
theorem degree_one_coordinate (i : Fin 3) (p : Space) :
    T3NativeTrialLaws.component (Finset.univ : Finset Unit) (fun _ => 1)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) i p =
      SphereGeneratorAction.coordinates p i := by
  fin_cases i <;>
    simp [T3NativeTrialLaws.component, EquivariantTrial.trial,
      EquivariantTrial.basis, EquivariantTrial.component]

/-- Squared distance from the planar origin. -/
def radiusSq (p : Plane) : ℝ := p.1 ^ 2 + p.2 ^ 2

/-- First-sheet coordinates in the literal Z,X,Y order. -/
def planarCoordinates (p : Plane) : Fin 3 → ℝ :=
  ![(1 - radiusSq p) / (1 + radiusSq p),
    2 * p.1 / (1 + radiusSq p), 2 * p.2 / (1 + radiusSq p)]

theorem first_sheet_coordinates (p : Plane) (hp : p ∈ T) :
    SphereGeneratorAction.coordinates ((sheet).symm p) = planarCoordinates p := by
  obtain ⟨z, hz, rfl⟩ := hp
  rw [ThinPartPromotedSheets.charts_inverse, ContinuousLinearEquiv.symm_apply_apply]
  let a := ThinPartChamberSheets.parameter false z
  change SphereGeneratorAction.coordinates
    (GluedCurve.inclusion false (NativeChamberSheetChart.toCurve a)) =
      planarCoordinates (ThinPartRealModel.coordinates z)
  have ha : a.val.1 = z :=
    congrArg Prod.fst (ThinPartChamberSheets.parameter_val false z hz)
  rw [NativeChamberFirstSheet.first_coordinates]
  change ![BranchTrial.sphereZ a.val.1, BranchTrial.sphereX a.val.1,
    BranchTrial.sphereY a.val.1] = _
  rw [ha]
  ext i
  fin_cases i <;>
    simp [planarCoordinates, radiusSq, BranchTrial.sphereZ, BranchTrial.sphereX,
      BranchTrial.sphereY, Complex.normSq_apply, pow_two, ThinPartRealModel.coordinates]

private theorem denominator_pos (p : Plane) : 0 < 1 + radiusSq p := by
  unfold radiusSq
  positivity

private theorem planar_smooth (i : Fin 3) : ContDiff ℝ 1 (fun p => planarCoordinates p i) := by
  have hR : ContDiff ℝ 1 radiusSq := by unfold radiusSq; fun_prop
  have hden : ContDiff ℝ 1 (fun p => 1 + radiusSq p) := contDiff_const.add hR
  have hinv := fun p => (denominator_pos p).ne'
  fin_cases i
  · exact (contDiff_const.sub hR).div hden hinv
  · exact (contDiff_const.mul contDiff_fst).div hden hinv
  · exact (contDiff_const.mul contDiff_snd).div hden hinv

/-- Euclidean Dirichlet energy density of one stereographic coordinate. -/
def planarEnergy (i : Fin 3) (p : Plane) : ℝ :=
  (fderiv ℝ (fun q => planarCoordinates q i) p (1, 0)) ^ 2 +
    (fderiv ℝ (fun q => planarCoordinates q i) p (0, 1)) ^ 2

local notation "stereo" => ThinPartCertificateFactors.sphere

private def stereoAxis : Fin 3 → Fin 3 := ![2, 0, 1]

private theorem planar_eq_stereo (i : Fin 3) (p : Plane) :
    planarCoordinates p i = stereo p (stereoAxis i) := by
  rw [ThinPartStereographicDerivatives.sphere_formula]
  fin_cases i <;>
    simp [planarCoordinates, stereoAxis, radiusSq, ThinPartStereographicDerivatives.denominator,
      ThinPartStereographicDerivatives.reciprocal, add_assoc, sub_sub, div_eq_mul_inv]

private theorem planar_fderiv (i : Fin 3) (p v : Plane) :
    fderiv ℝ (fun q => planarCoordinates q i) p v =
      fderiv ℝ stereo p v (stereoAxis i) := by
  let proj : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (stereoAxis i)
  have hfun : (fun q => planarCoordinates q i) = proj ∘ stereo :=
    funext (planar_eq_stereo i)
  have hs := ThinPartStereographicDerivatives.sphere_hasFDerivAt p
  rw [hfun, (proj.hasFDerivAt.comp p hs).fderiv, hs.fderiv] <;> rfl

/-- The Euclidean sum of the coordinate Dirichlet densities is twice
the round stereographic area density. -/
theorem planar_energy_sum (p : Plane) :
    (∑ i : Fin 3, planarEnergy i p) = 8 / (1 + radiusSq p) ^ 2 := by
  obtain ⟨hx, hy⟩ := ThinPartStereographicDerivatives.sphere_columns p
  have hdiag (i : Fin 3) : planarEnergy i p =
      ThinPartStereographicDerivatives.roundCoefficient p * (1 - stereo p (stereoAxis i) ^ 2) := by
    rw [planarEnergy, planar_fderiv, planar_fderiv, hx, hy]
    simpa only [pow_two, if_pos rfl, if_pos True.intro] using
      ThinPartStereographicDerivatives.coordinate_gram p (stereoAxis i) (stereoAxis i)
  have hunit : (∑ i : Fin 3, stereo p i ^ 2) = 1 :=
    ThinPartStereographicWalls.stereo_unit (ThinPartRealModel.coordinates.symm p)
  have hreordered : (∑ i : Fin 3, stereo p (stereoAxis i) ^ 2) = 1 := by
    simp [Fin.sum_univ_succ, stereoAxis] at hunit ⊢
    linarith only [hunit]
  simp_rw [hdiag]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hreordered]
  simp [ThinPartStereographicDerivatives.roundCoefficient,
    ThinPartStereographicDerivatives.reciprocal, ThinPartStereographicDerivatives.denominator,
    radiusSq, add_assoc, inv_pow, div_eq_mul_inv] <;> ring

/-- The open right triangle of leg length `r` containing the chart target. -/
def triangle (r : ℝ) : Set Plane :=
  {p | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < r}

private theorem triangle_open (r : ℝ) : IsOpen (triangle r) :=
  (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_snd continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const))

/-- Planar Lebesgue volume of the open right triangle by its vertical sections. -/
theorem triangle_volume (r : ℝ) (hr : 0 ≤ r) :
    (volume : Measure Plane) (triangle r) = ENNReal.ofReal (r ^ 2 / 2) := by
  have hslice (x : ℝ) : (volume : Measure ℝ) (Prod.mk x ⁻¹' triangle r) =
      (Ioo 0 r).indicator ENNReal.ofReal x := by
    by_cases hx : x ∈ Ioo 0 r
    · have hs : Prod.mk x ⁻¹' triangle r = Ioo 0 x := by
        ext y
        change (0 < y ∧ y < x ∧ x < r) ↔ (0 < y ∧ y < x)
        exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hx.2⟩⟩
      rw [hs, Real.volume_Ioo, sub_zero, indicator_of_mem hx]
    · have hs : Prod.mk x ⁻¹' triangle r = ∅ := by
        ext y
        exact ⟨fun hy => (hx ⟨lt_trans hy.1 hy.2.1, hy.2.2⟩).elim,
          fun hy => (Set.notMem_empty y hy).elim⟩
      rw [hs, measure_empty, indicator_of_notMem hx]
  rw [Measure.volume_eq_prod, Measure.prod_apply (triangle_open r).measurableSet]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Ioo]
  have hInt : IntegrableOn (fun x : ℝ => x) (Ioo 0 r) :=
    (continuous_id.continuousOn.integrableOn_compact (isCompact_Icc : IsCompact (Icc 0 r))).mono_set
      Ioo_subset_Icc_self
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioo 0 r)] (fun x : ℝ => x) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hx => hx.1.le
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hnonneg,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr, integral_id]
  simp

private theorem target_subset_triangle : T ⊆ triangle (5 / 12) := by
  rintro _ ⟨z, hz, rfl⟩
  change 0 < z.im ∧ z.im < z.re ∧ z.re < 5 / 12
  refine ⟨hz.1, hz.2.1, ?_⟩
  by_contra! hx
  have hs := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 5 / 12)
    (lt_trans hz.1 hz.2.1).le).mpr hx
  have hh := hz.2.2
  rw [Complex.normSq_apply] at hh
  nlinarith only [hs, hx, hh, sq_nonneg z.im]

set_option maxHeartbeats 1200000 in
/-- The sum of planar coordinate energies on one chamber sheet is at
most (25/36), from the density cap eight and a triangle of leg (5/12). -/
theorem chamber_integral_bound :
    (∑ i : Fin 3, ∫ p in T,
      (fderiv ℝ (fun q => SphereGeneratorAction.coordinates ((sheet).symm q) i) p (1, 0)) ^ 2 +
      (fderiv ℝ (fun q => SphereGeneratorAction.coordinates ((sheet).symm q) i) p (0, 1)) ^ 2)
      ≤ 25 / 36 := by
  have hT : IsOpen T :=
    ThinPartRealModel.coordinates.toHomeomorph.isOpenMap _ ThinPartChamberTopology.domain_open
  have heq (i : Fin 3) : (∫ p in T,
      (fderiv ℝ (fun q => SphereGeneratorAction.coordinates ((sheet).symm q) i) p (1, 0)) ^ 2 +
      (fderiv ℝ (fun q => SphereGeneratorAction.coordinates ((sheet).symm q) i) p (0, 1)) ^ 2) =
        ∫ p in T, planarEnergy i p := by
    apply setIntegral_congr_fun hT.measurableSet
    intro p hp
    have h : (fun q => SphereGeneratorAction.coordinates ((sheet).symm q) i) =ᶠ[𝓝 p]
        (fun q => planarCoordinates q i) := by
      filter_upwards [hT.mem_nhds hp] with q hq
      exact congrFun (first_sheet_coordinates q hq) i
    simp only [planarEnergy, h.fderiv_eq (𝕜 := ℝ)]
  have hsubset : T ⊆ Icc 0 (5 / 12 : ℝ) ×ˢ Icc 0 (5 / 12 : ℝ) := by
    intro p hp
    have ht := target_subset_triangle hp
    exact ⟨⟨(lt_trans ht.1 ht.2.1).le, ht.2.2.le⟩,
      ⟨ht.1.le, (lt_trans ht.2.1 ht.2.2).le⟩⟩
  have hInt (i : Fin 3) : IntegrableOn (planarEnergy i) T := by
    have hf := (planar_smooth i).continuous_fderiv one_ne_zero
    have hc : Continuous (planarEnergy i) :=
      ((hf.clm_apply continuous_const).pow 2).add ((hf.clm_apply continuous_const).pow 2)
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsubset
  have hmeasure : (volume : Measure Plane) T ≤ ENNReal.ofReal ((5 / 12 : ℝ) ^ 2 / 2) :=
    (measure_mono target_subset_triangle).trans_eq (triangle_volume _ (by norm_num))
  have hfinite : (volume : Measure Plane) T < (∞ : ℝ≥0∞) :=
    hmeasure.trans_lt ENNReal.ofReal_lt_top
  have hcap (p : Plane) : ‖∑ i : Fin 3, planarEnergy i p‖ ≤ (8 : ℝ) := by
    rw [planar_energy_sum, Real.norm_of_nonneg (by positivity)]
    have h : 1 ≤ 1 + radiusSq p := by unfold radiusSq; linarith [sq_nonneg p.1, sq_nonneg p.2]
    have hs := (sq_le_sq₀ zero_le_one (denominator_pos p).le).mpr h
    apply (div_le_iff₀ (sq_pos_of_pos (denominator_pos p))).mpr
    norm_num at hs ⊢
    linarith
  calc
    _ = ∫ p in T, ∑ i : Fin 3, planarEnergy i p := by
      simp_rw [heq]
      exact (integral_finsetSum _ fun i _ => hInt i).symm
    _ ≤ 8 * (volume : Measure Plane).real T :=
      (le_abs_self _).trans (by
        simpa only [Real.norm_eq_abs] using
          norm_setIntegral_le_of_norm_le_const_ae' hfinite (ae_of_all _ fun p _ => hcap p))
    _ ≤ 25 / 36 := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeasure
      rw [ENNReal.toReal_ofReal (by positivity)] at h
      change (volume : Measure Plane).real T ≤ _ at h
      linarith

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable (G : WPNativeBolzaEvaluation.Geometry)
  (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "P" => 𝓘(ℝ, Plane)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "vol" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
local notation "D0n" => ThinPartSourceOperator.dirichlet G.group G.disjoint G.projection
  G.quotient G.projection_eq G.localDiffeo HG A
local notation "coord" => SphereGeneratorAction.coordinates
local notation "grad" => ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
include A in
/-- Two sheets per chamber and 48 signed chambers bound the total
Dirichlet energy of the actual smooth sphere coordinates. -/
theorem coordinate_dirichlet_sum_le :
    letI := gR
    (∑ i : Fin 3, ∫ p, @inner ℝ (TangentSpace P p) _
      (grad (fun q => coord q i) p) (grad (fun q => coord q i) p) ∂vol) ≤ 200 / 3 := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) :=
    ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
        G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  let s : Finset Unit := Finset.univ
  let coef : Unit → ℝ := fun _ => 1
  let a : Unit → ℕ := fun _ => 0
  let c : Unit → Fin 2 := fun _ => 0
  have hs (i : Fin 3) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun p => coord p i) :=
    (VectorTrial.coordinates_analytic i).of_le (by simp)
  let u := fun i => T3AxialBaseline.liftSmooth G A (fun p => coord p i) (hs i)
  have hv (i : Fin 3) : ∀ᵐ p ∂vol, ThinPartSourceH1.value G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo HG A (u i) p =
        T3NativeTrialLaws.component s coef a a c c i p := by
    simpa only [s, coef, a, c, degree_one_coordinate] using
      T3AxialBaseline.liftSmooth_ae G A (fun p => coord p i) (hs i)
  have hnative := NativeChamberRatio.trial_energy_le_48_coefficient G A s coef a a c c u hv
  simp only [LocalMaximalitySourceRayleigh.energy_apply] at hnative
  obtain ⟨_, _, _, _, _, hchamber⟩ :=
    NativeChamberWalls.closed_chamber_budgets G s coef a a c c
  have hcomponent (i : Fin 3) :
      T3NativeTrialLaws.component s coef a a c c i ∘ (sheet).symm =
        fun p => coord ((sheet).symm p) i :=
    funext fun p => degree_one_coordinate i ((sheet).symm p)
  simp only [hcomponent] at hchamber
  rw [hchamber] at hnative
  have hsum : (∑ i : Fin 3, D0n (u i) (u i)) ≤ 200 / 3 := by
    linarith only [hnative, chamber_integral_bound]
  convert hsum using 1
  exact Finset.sum_congr rfl fun i _ =>
    (T3AxialBaseline.liftSmooth_dirichlet G A (fun p => coord p i) (fun p => coord p i)
      (hs i) (hs i)).symm

end Bolza.NativeSphereChamberEnergy

#print axioms Bolza.NativeSphereChamberEnergy.degree_one_coordinate
#print axioms Bolza.NativeSphereChamberEnergy.planarCoordinates
#print axioms Bolza.NativeSphereChamberEnergy.radiusSq
#print axioms Bolza.NativeSphereChamberEnergy.planarEnergy
#print axioms Bolza.NativeSphereChamberEnergy.triangle
#print axioms Bolza.NativeSphereChamberEnergy.first_sheet_coordinates
#print axioms Bolza.NativeSphereChamberEnergy.planar_energy_sum
#print axioms Bolza.NativeSphereChamberEnergy.triangle_volume
#print axioms Bolza.NativeSphereChamberEnergy.chamber_integral_bound
#print axioms Bolza.NativeSphereChamberEnergy.coordinate_dirichlet_sum_le
