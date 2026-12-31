/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.BolzaSpectralInputDefs
import Bolza.LocalMaximalitySourceRayleigh
import Bolza.SpectralTrace.NativeCountedSpectrumSource
import Bolza.SpectralTrace.RotationGapEnergy
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
The variational step for the heat proof.
The Ritz prefixes include the constant mode; the fourth
form value ranges over mean-zero planes in the original full H¹ domain.

The same counted sequence is used for both comparisons. The upper
Ritz step takes actual full-H¹ planes. It does not assert the physical
realization of the mesh or the heat enclosure.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.Ac0060SpectralFourthHeatProof

open Bundle GluedCurve MeasureTheory
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold UpperHalfPlane
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts

private theorem exists_trial_orthogonal {L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℝ L] {n : ℕ} (v : Fin n → L) (W : Submodule ℝ L)
    (hd : n < Module.finrank ℝ W) :
    ∃ x : W, x ≠ 0 ∧ ∀ i, inner ℝ (v i) (x : L) = 0 := by
  let F : W →ₗ[ℝ] (Fin n → ℝ) :=
    LinearMap.pi fun i => (innerSL ℝ (v i)).toLinearMap.comp W.subtype
  have hk : LinearMap.ker F ≠ ⊥ := by
    intro h
    have hle : Module.finrank ℝ W ≤ n := by
      simpa only [Module.finrank_pi, Fintype.card_fin] using
        F.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h)
    exact (not_le_of_gt hd) hle
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  exact ⟨x, hne, fun i => congrFun (LinearMap.mem_ker.mp hx) i⟩

section Source

local notation "P" => 𝓘(ℝ, Plane)
local notation "C" => 𝓘(ℝ, ℂ)

variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [RiemannianBundle (fun y : M => TangentSpace P y)]
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
  (pr : ℍ → M) (e : Ambient Γ ≃ₜ M) (ep : ∀ z, e (ambientProjection Γ z) = pr z)
  (sm : IsLocalDiffeomorph C P ω pr)
  (hg : ∀ (z : ℍ) (u v : TangentSpace C z),
    inner ℝ (mfderiv C P pr z u) (mfderiv C P pr z v) =
      upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v))
  (A : ThinPartAmbientL2.Cover Γ h)

local notation "L" => Lp ℝ 2 (ThinPartSourceVolume.metricVolume Γ h e)
local notation "ha" => ThinPartIsometryAnalytic.groups_analytic Γ
local notation "H" => ThinPartSourceH1.ScalarH1 Γ h pr e ep sm hg A
local notation "J" => ThinPartSourceH1.value Γ h pr e ep sm hg A
local notation "Q" => ThinPartSourceOperator.dirichlet Γ h pr e ep sm hg A
local notation "V" => ThinPartSourceH1.valueDomain Γ h pr e ep sm hg A
local notation "U" => ThinPartSourceVolume.scalarL2Equiv Γ h pr e ep sm hg
local notation "Z" => ThinPartFourthMinMax.sourceZeroMean Γ h pr e ep sm hg
local notation "Eig" => ThinPartSourceOperator.eigenspace Γ h pr e ep sm hg A
local notation "levels" => ThinPartFormMinMax.formFourthLevels Γ h pr e ep sm hg A

/-- The coefficient at the constant slot vanishes precisely on the native
mean-zero space. -/
private theorem zero_slot_orthogonal (b₀ : L) (hne : b₀ ≠ 0)
    (hc : letI : CompactSpace (Ambient Γ) := e.symm.compactSpace
          letI := ThinPartUniformizingAction.finite_volume Γ h ha
          U b₀ ∈ Submodule.span ℝ {ThinPartAmbientCentering.constantValue (h := h) 1})
    (x : L) : inner ℝ b₀ x = 0 ↔ x ∈ Z := by
  letI : CompactSpace (Ambient Γ) := e.symm.compactSpace
  letI := ThinPartUniformizingAction.finite_volume Γ h ha
  obtain ⟨a, ha₀⟩ := Submodule.mem_span_singleton.mp hc
  have han : a ≠ 0 := by
    intro hzero
    apply hne
    apply (U).injective
    rw [← ha₀, hzero, zero_smul, map_zero]
  have hpair :
      inner ℝ (ThinPartAmbientCentering.constantValue (h := h) 1) (U x) =
        ∫ p, x p ∂ThinPartSourceVolume.metricVolume Γ h e := by
    rw [← ThinPartSourceThin.integral_pull Γ h pr e ep sm hg x, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ThinPartAmbientCentering.constantValue_ae (h := h) 1] with p hp
    rw [hp]
    simp
  rw [ThinPartFourthMinMax.sourceZeroMean_iff, ← (U).inner_map_map b₀ x, ← ha₀,
    real_inner_smul_left, hpair]
  exact mul_eq_zero.trans (or_iff_right han)

variable [IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y)]

local notation "j" => LocalMaximalitySourceRayleigh.valueLinear Γ h pr e ep sm hg A
local notation "D" => LocalMaximalitySourceRayleigh.energyForm Γ h pr e ep sm hg A

/-- The first four positive basis vectors give an admissible variational level.
The finite span has the full geometric energy calculated by the weak equations. -/
private theorem fourth_level_of_positive_prefix (b : HilbertBasis ℕ ℝ L) (values : ℕ → ℝ)
    (w : ℕ → H) (hsorted : Monotone values)
    (hval : ∀ n, J (w n) = b n)
    (hweak : ∀ n u, D (w n) u = values n * inner ℝ (b n) (J u))
    (hconstant : ∀ x : L, inner ℝ (b 0) x = 0 ↔ x ∈ Z) :
    values 4 ∈ levels := by
  classical
  let v (i : Fin 4) : L := b (i.val + 1)
  let W : Submodule ℝ L := Submodule.span ℝ (Set.range v)
  have hon : Orthonormal ℝ v :=
    b.orthonormal.comp (fun i : Fin 4 => i.val + 1)
      (fun i k hk => Fin.ext (Nat.add_right_cancel hk))
  have hH : W ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change b (i.val + 1) ∈ V
    rw [← hval]
    exact (w (i.val + 1)).property
  have hZ : W ≤ Z := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply (hconstant _).mp
    change inner ℝ (b 0) (b (i.val + 1)) = 0
    have hi : (0 : ℕ) ≠ i.val + 1 := by omega
    rw [orthonormal_iff_ite.mp b.orthonormal, if_neg hi]
  have hr : Module.finrank ℝ W = 4 := by
    simpa only [Fintype.card_fin] using finrank_span_eq_card hon.linearIndependent
  refine ⟨W, hH, hZ, FiniteDimensional.span_of_finite ℝ (Set.finite_range v), hr.ge, ?_⟩
  intro u hu
  change J u ∈ Submodule.span ℝ (Set.range v) at hu
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
  let z : H := ∑ i : Fin 4, c i • w (i.val + 1)
  have hz : J z = ∑ i : Fin 4, c i • v i := by
    change j z = _
    simp only [z, map_sum, map_smul]
    change (∑ i : Fin 4, c i • J (w (i.val + 1))) = _
    simp only [hval, v]
  have hzu : z = u := Subtype.ext (hz.trans hc)
  have hcoord (i : Fin 4) : inner ℝ (v i) (J z) = c i := by
    rw [hz]
    exact hon.inner_right_fintype c i
  have hmass : ‖J z‖ ^ 2 = ∑ i : Fin 4, c i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hz, hon.inner_sum c c Finset.univ]
    simp only [starRingEnd_apply, star_trivial, pow_two]
  rw [← hzu, ← LocalMaximalitySourceRayleigh.energy_apply, hmass]
  calc
    D z z = ∑ i : Fin 4, c i * D (w (i.val + 1)) z := by
      change D (∑ i : Fin 4, c i • w (i.val + 1)) z = _
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    _ = ∑ i : Fin 4, values (i.val + 1) * c i ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hweak]
      change c i * (values (i.val + 1) * inner ℝ (v i) (J z)) = _
      rw [hcoord]
      ring
    _ ≤ values 4 * ∑ i : Fin 4, c i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hsorted (show i.val + 1 ≤ 4 by omega)) (sq_nonneg _)

private theorem source_energy_lower (b : HilbertBasis ℕ ℝ L) (values : ℕ → ℝ) (w : ℕ → H)
    (hval : ∀ n, J (w n) = b n)
    (hweak : ∀ n u, D (w n) u = values n * inner ℝ (b n) (J u))
    (u : H) (q : ℝ) (hq : 0 ≤ q)
    (hvanish : ∀ n, values n < q → inner ℝ (b n) (J u) = 0) :
    q * ‖J u‖ ^ 2 ≤ Q u u := by
  rw [← LocalMaximalitySourceRayleigh.energy_apply]
  exact SpectralTrace.RotationGapEnergy.lower_bound j D b values w
    (LocalMaximalitySourceRayleigh.energy_symmetric Γ h pr e ep sm hg A)
    (LocalMaximalitySourceRayleigh.energy_nonneg Γ h pr e ep sm hg A)
    hval hweak u q hq hvanish

private theorem source_minmax (b : HilbertBasis ℕ ℝ L) (values : ℕ → ℝ)
    (w : ℕ → H) (hsorted : Monotone values) (hzero : values 0 = 0)
    (hval : ∀ n, J (w n) = b n)
    (hweak : ∀ n u, D (w n) u = values n * inner ℝ (b n) (J u))
    (hconstant : ∀ x : L, inner ℝ (b 0) x = 0 ↔ x ∈ Z) :
    ThinPartFormMinMax.formFourthValue Γ h pr e ep sm hg A = values 4 := by
  have hhi := fourth_level_of_positive_prefix Γ h pr e ep sm hg A b values w
    hsorted hval hweak hconstant
  apply le_antisymm (csInf_le (ThinPartFormMinMax.form_levels_bddBelow Γ h pr e ep sm hg A) hhi)
  apply le_csInf ⟨values 4, hhi⟩
  rintro c ⟨W, hH, hZ, _, hd, hform⟩
  obtain ⟨x, hx, ho⟩ := exists_trial_orthogonal (fun i : Fin 3 => b (i.val + 1)) W
    (by omega)
  let u : H := ⟨x.val, hH x.property⟩
  have hne : J u ≠ 0 := fun hz => hx (Subtype.ext hz)
  have hm : 0 < ‖J u‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)
  have hlow := source_energy_lower Γ h pr e ep sm hg A b values w hval hweak u (values 4)
    (hzero.symm.trans_le (hsorted (Nat.zero_le _))) (fun n hn => by
      have hlt : n < 4 := lt_of_not_ge fun hh => (not_lt_of_ge (hsorted hh)) hn
      cases n with
      | zero => exact (hconstant _).mpr (hZ x.property)
      | succ n => exact ho ⟨n, by omega⟩)
  exact le_of_mul_le_mul_right (hlow.trans (hform u x.property)) hm

private theorem source_ritz (b : HilbertBasis ℕ ℝ L) (values : ℕ → ℝ) (w : ℕ → H)
    (hsorted : Monotone values) (hzero : values 0 = 0)
    (hval : ∀ n, J (w n) = b n)
    (hweak : ∀ n u, D (w n) u = values n * inner ℝ (b n) (J u))
    (k : ℕ) (c : ℝ) (W : Submodule ℝ L) (hH : W ≤ V)
    (hd : k + 1 ≤ Module.finrank ℝ W)
    (hform : ∀ u : H, J u ∈ W → Q u u ≤ c * ‖J u‖ ^ 2) : values k ≤ c := by
  obtain ⟨x, hx, ho⟩ := exists_trial_orthogonal (fun i : Fin k => b i.val) W (by omega)
  let u : H := ⟨x.val, hH x.property⟩
  have hne : J u ≠ 0 := fun hz => hx (Subtype.ext hz)
  have hm : 0 < ‖J u‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)
  have hlow := source_energy_lower Γ h pr e ep sm hg A b values w hval hweak u (values k)
    (hzero.symm.trans_le (hsorted (Nat.zero_le _))) (fun n hn => by
      have hlt : n < k := lt_of_not_ge fun hh => (not_lt_of_ge (hsorted hh)) hn
      exact ho ⟨n, hlt⟩)
  exact le_of_mul_le_mul_right (hlow.trans (hform u x.property)) hm

/-- Slot four of the counted weak spectrum on any compact source surface.
Index zero is the constant mode. -/
theorem exists_counted_fourth :
    letI : CompactSpace (Ambient Γ) := e.symm.compactSpace
    letI := ThinPartUniformizingAction.finite_volume Γ h ha
    ∃ values : ℕ → ℝ, Monotone values ∧ Filter.Tendsto values Filter.atTop Filter.atTop ∧
      values 0 = 0 ∧ (∀ n, 0 < values (n + 1)) ∧
      (∀ t : ℝ, Module.finrank ℝ (Eig t) = {i | values i = t}.ncard) ∧
      ThinPartFormMinMax.formFourthValue Γ h pr e ep sm hg A = values 4 := by
  letI : CompactSpace (Ambient Γ) := e.symm.compactSpace
  letI := ThinPartUniformizingAction.finite_volume Γ h ha
  obtain ⟨b, values, w, hm, ht, hz, hc, hp, _, hv, hw, hn⟩ :=
    SpectralTrace.NativeCountedSpectrumSource.exists_source_counted_weak_spectrum
      Γ h pr e ep sm hg A
  refine ⟨values, hm, ht, hz, hp, hn, ?_⟩
  exact source_minmax Γ h pr e ep sm hg A b values w hm hz hv
    (fun n u => by rw [LocalMaximalitySourceRayleigh.energy_apply, hw, real_inner_smul_left])
    (zero_slot_orthogonal Γ h pr e ep sm hg (b 0) (b.orthonormal.ne_zero 0) hc)

end Source

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local instance ac0060Compact : CompactSpace Space := CurveAtlas.topology_model.1

variable (G : WPNativeBolzaEvaluation.Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "NativeL2" => Lp ℝ 2 (BolzaSpectralInput.nativeVolume G)
local notation "NativeH1" => ThinPartSourceH1.ScalarH1 G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "nativeDomain" => ThinPartSourceH1.valueDomain G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "nativeValue" => ThinPartSourceH1.value G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "nativeEnergy" => ThinPartSourceOperator.dirichlet G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "nativeEigenspace" => ThinPartSourceOperator.eigenspace G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A

/-- Retain the ordered native weak eigenbasis used for the fourth-value
identity and Ritz bound, so the same spectrum can feed a cutoff projection. -/
theorem exists_counted_minmax_basis :
    letI := gR
    ∃ (b : HilbertBasis ℕ ℝ NativeL2) (values : ℕ → ℝ) (w : ℕ → NativeH1),
      Monotone values ∧ values 0 = 0 ∧
      (∀ n, 0 < values (n + 1)) ∧
      (∀ n, ThinPartSourceOperator.resolvent G.group G.disjoint G.projection G.quotient
        G.projection_eq G.localDiffeo HG A (b n) = (values n + 1)⁻¹ • b n) ∧
      (∀ n, nativeValue (w n) = b n) ∧
      (∀ n u, nativeEnergy (w n) u = inner ℝ (values n • b n) (nativeValue u)) ∧
      (∀ f : NativeL2, (∫ p, f p ∂BolzaSpectralInput.nativeVolume G) = 0 →
        inner ℝ (b 0) f = 0) ∧
      (∀ ν : ℝ, Module.finrank ℝ (nativeEigenspace ν) = {n | values n = ν}.ncard) ∧
      BolzaSpectralInput.fourthValue G A = values 4 ∧
      ∀ (k : ℕ) (c : ℝ) (W : Submodule ℝ NativeL2),
        W ≤ nativeDomain →
        k + 1 ≤ Module.finrank ℝ W →
        (∀ u : NativeH1, nativeValue u ∈ W → nativeEnergy u u ≤ c * ‖nativeValue u‖ ^ 2) →
        values k ≤ c := by
  letI := gR
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
    (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
      G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) 1 Plane
      (fun p : Space => TangentSpace 𝓘(ℝ, Plane) p) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  obtain ⟨b, values, w, hsorted, _, hzero, hc, hp, hR, hval, hweak, hcount⟩ :=
    SpectralTrace.NativeCountedSpectrumSource.exists_source_counted_weak_spectrum G.group
      G.disjoint G.projection G.quotient G.projection_eq G.localDiffeo HG A
  have hconst (f : NativeL2) := zero_slot_orthogonal G.group G.disjoint G.projection
    G.quotient G.projection_eq G.localDiffeo HG (b 0) (b.orthonormal.ne_zero 0) hc f
  refine ⟨b, values, w, hsorted, hzero, hp, hR, hval, hweak, ?_, hcount, ?_, ?_⟩
  · intro f hf
    exact (hconst f).mpr ((ThinPartFourthMinMax.sourceZeroMean_iff G.group G.disjoint
      G.projection G.quotient G.projection_eq G.localDiffeo HG f).mpr hf)
  · exact source_minmax G.group G.disjoint G.projection G.quotient G.projection_eq G.localDiffeo HG A
      b values w hsorted hzero hval
      (fun n u => by rw [LocalMaximalitySourceRayleigh.energy_apply, hweak, real_inner_smul_left])
      hconst
  · exact source_ritz G.group G.disjoint G.projection G.quotient G.projection_eq G.localDiffeo HG A
      b values w hsorted hzero hval
      (fun n u => by rw [LocalMaximalitySourceRayleigh.energy_apply, hweak, real_inner_smul_left])

/-- On the same native operator and measure, index four equals the full
mean-zero H¹ variational value. An unrestricted native H¹ trial plane of
dimension at least `k+1` controls counted index `k` including the zero slot. -/
theorem exists_counted_minmax :
    letI := gR
    ∃ values : ℕ → ℝ, Monotone values ∧ values 0 = 0 ∧
      (∀ n, 0 < values (n + 1)) ∧
      (∀ ν : ℝ, Module.finrank ℝ (nativeEigenspace ν) = {n | values n = ν}.ncard) ∧
      BolzaSpectralInput.fourthValue G A = values 4 ∧
      ∀ (k : ℕ) (c : ℝ) (W : Submodule ℝ NativeL2),
        W ≤ nativeDomain →
        k + 1 ≤ Module.finrank ℝ W →
        (∀ u : NativeH1, nativeValue u ∈ W → nativeEnergy u u ≤ c * ‖nativeValue u‖ ^ 2) →
        values k ≤ c := by
  letI := gR
  obtain ⟨_, values, _, hsorted, hzero, hp, _, _, _, _, hcount, hfourth, hritz⟩ :=
    exists_counted_minmax_basis G A
  exact ⟨values, hsorted, hzero, hp, hcount, hfourth, hritz⟩

set_option pp.fullNames true in
#print axioms exists_counted_minmax_basis

end Bolza.Ac0060SpectralFourthHeatProof

#print axioms Bolza.Ac0060SpectralFourthHeatProof.exists_counted_fourth
