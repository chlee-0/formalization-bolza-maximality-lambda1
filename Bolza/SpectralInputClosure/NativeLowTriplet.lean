/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.ThinPartCyclicSelection
import Bolza.SpectralTrace.NativeCountedSpectrumSource
import Bolza.SpectralInputClosure.CountedTriplet
import Bolza.SpectralInputClosure.ScalarFiveMode
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# First multiplicity three from a low rotation mode

The counted spectrum records the dimension of each eigenspace
of the weak operator for the original metric and volume.

The cyclic resolvent argument selects a low eigenvalue from a trial
in the operator domain. The trial satisfies three generator laws,
a mean-zero condition and a Rayleigh bound.
The theorem `third_lt_of_rotation_trial` bounds the third positive
slot by using the multiplicity of the selected eigenvalue.

For `first_multiplicity_of_rotation_trial` the scalar multiplier bounds
and the five-mode estimate are explicit hypotheses. They imply that
the fourth positive slot exceeds `3.9`. The first three slots then
coincide at the first positive value, which is below `3.839`.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace Bolza.SpectralInputClosure.NativeLowTriplet

open Bundle Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold UpperHalfPlane
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "Iℂ" => 𝓘(ℝ, ℂ)

variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace ThinPartFermi.Plane M]
    [IsManifold P ω M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun y : M => TangentSpace P y)] [CompactSpace M]
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    (pr : ℍ → M) (e : Ambient Γ ≃ₜ M)
    (ep : ∀ z, e (ambientProjection Γ z) = pr z)
    (sm : IsLocalDiffeomorph Iℂ P ω pr)
    (hg : ∀ (z : ℍ) (u v : TangentSpace Iℂ z),
      inner ℝ (mfderiv Iℂ P pr z u) (mfderiv Iℂ P pr z v) =
        upperMetric z (ThinPartFermiCovering.realTangent z u)
          (ThinPartFermiCovering.realTangent z v))
    (A : ThinPartAmbientL2.Cover Γ h)

local notation "μ" => ThinPartSourceVolume.metricVolume Γ h e
local notation "Ltwo" => Lp ℝ 2 μ
local notation "Eig" => ThinPartSourceOperator.eigenspace Γ h pr e ep sm hg A
local notation "T" => ThinPartSourceOperator.laplace Γ h pr e ep sm hg A
local notation "F" => ThinPartSourceThin.firstValue Γ h e A

/-- Identify the native variational first value from the counted multiplicity
identity and a positive first counted slot of nonzero multiplicity.
Attainment and minimality are derived from the existing native operator. -/
theorem firstValue_eq_of_counted_first (values : ℕ → ℝ)
    (he : Monotone values) (hzero : values 0 = 0)
    (hcount : ∀ ν : ℝ, Module.finrank ℝ (Eig ν) = {n | values n = ν}.ncard)
    (κ : ℝ) (hκ : 0 < κ) (hfirst : values 1 = κ)
    (hkcount : 0 < {n | values n = κ}.ncard) : F = κ := by
  have hdimκ : 0 < Module.finrank ℝ (Eig κ) := by
    rw [hcount κ]
    exact hkcount
  letI : Nontrivial (Eig κ) := Module.nontrivial_of_finrank_pos hdimκ
  obtain ⟨v, hv⟩ := exists_ne (0 : Eig κ)
  have hv0 : (v : Ltwo) ≠ 0 := by
    intro hz
    exact hv (Subtype.ext hz)
  have hle : F ≤ κ :=
    ThinPartSourceThin.firstValue_le_eigenvalue Γ h pr e ep sm hg A
      κ hκ v v.property hv0
  obtain ⟨w, hw0, hwE, _⟩ :=
    ThinPartSourceThin.firstValue_attained Γ h pr e ep sm hg A
  letI : FiniteDimensional ℝ (Eig F) :=
    ThinPartSourceOperator.compact_eigenspace_finite Γ h pr e ep sm hg A F
  have hdimF : 0 < Module.finrank ℝ (Eig F) := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    refine ⟨⟨w, hwE⟩, ?_⟩
    intro hz
    exact hw0 (congrArg Subtype.val hz)
  have hcardF : 0 < {n | values n = F}.ncard := by
    rw [← hcount F]
    exact hdimF
  obtain ⟨n, hn⟩ := Set.nonempty_of_ncard_ne_zero hcardF.ne'
  change values n = F at hn
  have hFpos : 0 < F := ThinPartSourceThin.firstValue_pos Γ h pr e ep sm hg A
  have hn0 : n ≠ 0 := by
    intro hz
    have hFzero : F = 0 := hn.symm.trans (by simpa only [hz] using hzero)
    exact hFpos.ne' hFzero
  have hn1 : 1 ≤ n := by omega
  have hge : κ ≤ F := by
    calc
      κ = values 1 := hfirst.symm
      _ ≤ values n := he hn1
      _ = F := hn
  exact le_antisymm hle hge

/-- The low eigenvalue has multiplicity at least three. The scalar comparison
separates it from the fourth positive slot. The resulting multiplicity
statement applies to the entire first eigenspace. -/
theorem first_multiplicity_of_low_mode_and_test (values : ℕ → ℝ)
    (he : Monotone values) (hzero : values 0 = 0)
    (hcount : ∀ ν : ℝ, Module.finrank ℝ (Eig ν) = {n | values n = ν}.ncard)
    (κ : ℝ) (hκ : 0 < κ) (hκupper : κ < 3.839)
    (hκdim : 3 ≤ Module.finrank ℝ (Eig κ))
    (W : ℝ → ℝ)
    (hwzero : (4.155 : ℝ)^2 ≤ W 0)
    (hwthree : ∀ x, 0 ≤ x → x ≤ 3.839 → (1.031 : ℝ)^2 ≤ W x)
    (hwfour : ∀ x, 0 ≤ x → x ≤ 3.9 → 1 ≤ W x)
    (hfive : values 4 ≤ 3.9 → (∑ j : Fin 5, W (values j.val)) ≤ 21.4) :
    F < 3.839 ∧ Module.finrank ℝ (Eig F) = 3 ∧
      values 1 = F ∧ values 2 = F ∧ values 3 = F ∧ 3.9 < values 4 := by
  have hkcount : 3 ≤ {n | values n = κ}.ncard := by
    rw [← hcount κ]
    exact hκdim
  have hthird : values 3 < 3.839 :=
    CountedTriplet.third_lt_of_low_multiplicity he hzero hκ hkcount hκupper
  have hfour : 3.9 < values 4 :=
    ScalarFiveMode.scalar_of_third_bound W he hzero hthird.le
      hwzero hwthree hwfour hfive
  obtain ⟨h1, h2, h3, hc⟩ :=
    CountedTriplet.identify_low_triplet he hzero hκ hkcount hκupper hfour
  have hfirst : F = κ := firstValue_eq_of_counted_first Γ h pr e ep sm hg A
    values he hzero hcount κ hκ h1 (by rw [hc]; norm_num)
  have hdim : Module.finrank ℝ (Eig F) = 3 := by
    rw [hfirst, hcount κ]
    exact hc
  exact ⟨hfirst.trans_lt hκupper, hdim, h1.trans hfirst.symm,
    h2.trans hfirst.symm, h3.trans hfirst.symm, hfour⟩

section RotationTrial

variable [IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
    (fun y : M => TangentSpace P y)]
variable (S : Fin 3 → Diffeomorph P P M M ω)
    (hS : ∀ k (y : M) (v w : TangentSpace P y),
      inner ℝ (mfderiv P P (S k) y v) (mfderiv P P (S k) y w) = inner ℝ v w)
    (B : ThinPartRotationTriple.Triple →ₗ[ℝ] Lp ℝ 2 (ThinPartSourceVolume.metricVolume Γ h e))
    (hBX : ∀ v, ThinPartSourceSymmetry.scalarPull Γ h pr e ep sm hg
      (S 0) (hS 0) (B v) = B (ThinPartRotationTriple.halfX v))
    (hBZ : ∀ v, ThinPartSourceSymmetry.scalarPull Γ h pr e ep sm hg
      (S 1) (hS 1) (B v) = B (ThinPartRotationTriple.halfZ v))
    (hBC : ∀ v, ThinPartSourceSymmetry.scalarPull Γ h pr e ep sm hg
      (S 2) (hS 2) (B v) = B (ThinPartRotationTriple.cycle v))
    (v : Fin 3 → ThinPartSourceOperator.operatorDomain Γ h pr e ep sm hg A)
    (hv : ∀ i, (v i).val = B (ThinPartRotationTriple.axis i))
    (hmean : ∀ i, (∫ y, (v i).val y ∂(ThinPartSourceVolume.metricVolume Γ h e)) = 0)
    (htrial : ThinPartTemple.energy (ThinPartSourceOperator.laplace Γ h pr e ep sm hg A) Finset.univ v <
      (3.839 : ℝ) * ThinPartTemple.mass (ThinPartSourceOperator.laplace Γ h pr e ep sm hg A) Finset.univ v)

include hBX hBZ hBC hv hmean htrial

/-- An actual low trial supplies the third-slot bound on the existing native
counted sequence. The native counted-spectrum theorem supplies `hcount`.
Only the coarse cutoff 3.839 is needed at this stage. -/
theorem third_lt_of_rotation_trial (values : ℕ → ℝ)
    (he : Monotone values) (hzero : values 0 = 0)
    (hcount : ∀ ν : ℝ, Module.finrank ℝ (Eig ν) = {n | values n = ν}.ncard) :
    values 3 < 3.839 := by
  obtain ⟨κ, hκ, hκupper, hκdim⟩ :=
    ThinPartCyclicSelection.rotation_family_multiplicity Γ h pr e ep sm hg A
      S hS B hBX hBZ hBC v hv hmean 3.839 htrial
  apply CountedTriplet.third_lt_of_low_multiplicity he hzero hκ _ hκupper
  rw [← hcount κ]
  exact hκdim

/-- The rotation trial and the scalar five-mode estimate give first
multiplicity three. The hypotheses specify the multiplier bounds and
the estimate for the sum over the first five modes. -/
theorem first_multiplicity_of_rotation_trial (values : ℕ → ℝ)
    (he : Monotone values) (hzero : values 0 = 0)
    (hcount : ∀ ν : ℝ, Module.finrank ℝ (Eig ν) = {n | values n = ν}.ncard)
    (W : ℝ → ℝ)
    (hwzero : (4.155 : ℝ)^2 ≤ W 0)
    (hwthree : ∀ x, 0 ≤ x → x ≤ 3.839 → (1.031 : ℝ)^2 ≤ W x)
    (hwfour : ∀ x, 0 ≤ x → x ≤ 3.9 → 1 ≤ W x)
    (hfive : values 4 ≤ 3.9 → (∑ j : Fin 5, W (values j.val)) ≤ 21.4) :
    F < 3.839 ∧ Module.finrank ℝ (Eig F) = 3 ∧
      values 1 = F ∧ values 2 = F ∧ values 3 = F ∧ 3.9 < values 4 := by
  obtain ⟨κ, hκ, hκupper, hκdim⟩ :=
    ThinPartCyclicSelection.rotation_family_multiplicity Γ h pr e ep sm hg A
      S hS B hBX hBZ hBC v hv hmean 3.839 htrial
  exact first_multiplicity_of_low_mode_and_test Γ h pr e ep sm hg A
    values he hzero hcount κ hκ hκupper hκdim W hwzero hwthree hwfour hfive

/-- The counted sequence and its multiplicity identity are already supplied
by the native compact weak operator. This endpoint records the independent
coarse third-slot bound on such a sequence without a new restricted basis. -/
theorem exists_counted_third_lt :
    ∃ values : ℕ → ℝ, Monotone values ∧ values 0 = 0 ∧
      (∀ ν : ℝ, Module.finrank ℝ (Eig ν) = {n | values n = ν}.ncard) ∧
      values 3 < 3.839 := by
  letI : CompactSpace (Ambient Γ) := e.symm.compactSpace
  letI := ThinPartUniformizingAction.finite_volume Γ h
    (ThinPartIsometryAnalytic.groups_analytic Γ)
  obtain ⟨b, values, u, he, ht, hzero, hconst, hpos, hR, hu, hw, hc⟩ :=
    SpectralTrace.NativeCountedSpectrumSource.exists_source_counted_weak_spectrum
      Γ h pr e ep sm hg A
  refine ⟨values, he, hzero, hc, ?_⟩
  exact third_lt_of_rotation_trial Γ h pr e ep sm hg A
    S hS B hBX hBZ hBC v hv hmean htrial values he hzero hc

end RotationTrial

end Bolza.SpectralInputClosure.NativeLowTriplet
