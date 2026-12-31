/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartSourceOperator

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartSourceThin
open Topology Set Filter MeasureTheory Bundle
open scoped UpperHalfPlane ContDiff Manifold ENNReal Bundle InnerProductSpace MatrixGroups
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "C" => 𝓘(ℝ, ℂ)
local notation "P" => 𝓘(ℝ, Plane)

/-- Full finite metric lengths of actual noncontractible continuous based loops in the original source. -/
def rectifiableLoopLengths (M : Type*) [PseudoEMetricSpace M] : Set ℝ≥0∞ :=
  {L | ∃ x : M, ∃ p : Path x x,
    ¬p.Homotopic (Path.refl x) ∧ eVariationOn p univ = L ∧ L < ⊤}

def rectifiableSystole (M : Type*) [PseudoEMetricSpace M] : ℝ≥0∞ := sInf (rectifiableLoopLengths M)

/-- Actual variation over every finite ordered partition is unchanged under an isometry. -/
theorem variation_isometry {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (f : X → Y) (hf : Isometry f) (g : unitInterval → X) :
    eVariationOn (f ∘ g) univ = eVariationOn g univ := by
  unfold eVariationOn
  simp only [Function.comp_apply,hf.edist_eq]

/-- All rectifiable length sets, including the based non-null condition, transport under a metric homeomorphism. -/
theorem rectifiableLengths_isometry {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (e : X ≃ₜ Y) (hf : Isometry e) : rectifiableLoopLengths Y = rectifiableLoopLengths X := by
  have hi : Isometry e.symm := by
    intro x y
    have hh := hf.edist_eq (e.symm x) (e.symm y)
    simpa only [e.apply_symm_apply] using hh.symm
  apply le_antisymm
  · rintro L ⟨y,p,hn,hL,hfin⟩
    refine ⟨e.symm y,p.map e.symm.continuous,?_,?_,hfin⟩
    · exact fun hz => hn ((ThinPartClosedLoops.null_map_iff e.symm p).mp hz)
    · exact (variation_isometry e.symm hi p).trans hL
  · rintro L ⟨x,p,hn,hL,hfin⟩
    refine ⟨e x,p.map e.continuous,?_,?_,hfin⟩
    · exact fun hz => hn ((ThinPartClosedLoops.null_map_iff e p).mp hz)
    · exact (variation_isometry e hf p).trans hL

theorem rectifiableSystole_isometry {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (e : X ≃ₜ Y) (hf : Isometry e) : rectifiableSystole Y = rectifiableSystole X :=
  congrArg sInf (rectifiableLengths_isometry e hf)

section Source
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
variable [MeasurableSpace M] [BorelSpace M]
variable [RiemannianBundle (fun y : M => TangentSpace P y)]
variable (pr : ℍ → M) (e : Ambient Γ ≃ₜ M)
variable (ep : ∀ z, e (ambientProjection Γ z) = pr z) (sm : IsLocalDiffeomorph C P ω pr)
variable (hg : ∀ (z : ℍ) (v u : TangentSpace C z),
  @inner ℝ (TangentSpace P (pr z)) _ (mfderiv C P pr z v) (mfderiv C P pr z u) =
    upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z u))
local notation "ha" => ThinPartIsometryAnalytic.groups_analytic Γ
local notation "μ" => ThinPartSourceVolume.metricVolume Γ h e
local notation "ν" => ThinPartAmbientVolume.metricVolume Γ h
local notation "U" => ThinPartSourceVolume.scalarL2Equiv Γ h pr e ep sm hg
include ep sm hg

section Metric
variable [IsRiemannianManifold P M]

/-- The original installed metric yields exactly the entire native rectifiable length set. -/
theorem source_lengths : rectifiableLoopLengths M = ThinPartAmbientLengthMetric.rectifiableLoopLengths Γ h ha := by
  letI := ThinPartAmbientLengthMetric.emetric Γ h ha
  have he := ThinPartSmoothSource.source_isometry Γ h pr e ep sm hg
  exact rectifiableLengths_isometry e he

/-- The original full metric systolic infimum agrees, without changing the loop domain. -/
theorem source_systole : rectifiableSystole M = ThinPartAmbientLengthMetric.rectifiableSystole Γ h ha :=
  congrArg sInf (source_lengths Γ h pr e ep sm hg)

end Metric

/-- The actual original scalar L2 integral agrees with that of its selected native pullback. -/
theorem integral_pull (f : Lp ℝ 2 μ) : (∫ q, U f q ∂ν) = ∫ y, f y ∂μ := by
  calc
    _ = ∫ q, f (e q) ∂ν := integral_congr_ae (ThinPartSourceVolume.scalarPull_ae Γ h pr e ep sm hg f)
    _ = _ := ThinPartSourceVolume.forward_integral Γ h pr e ep sm hg f (Lp.memLp f).aestronglyMeasurable

variable (A : ThinPartAmbientL2.Cover Γ h)
local notation "H" => ThinPartSourceH1.ScalarH1 Γ h pr e ep sm hg A
local notation "E" => ThinPartSourceH1.h1Equiv Γ h pr e ep sm hg A
local notation "sv" => ThinPartSourceH1.value Γ h pr e ep sm hg A
local notation "D" => ThinPartSourceOperator.dirichlet Γ h pr e ep sm hg A

section Compact
variable [CompactSpace M]

/-- Canonical native sharp value, identified below by intrinsic original full-H1 sharpness and attainment. -/
def firstValue : ℝ := by
  letI : CompactSpace (Ambient Γ) := e.symm.compactSpace
  letI := ThinPartUniformizingAction.finite_volume Γ h ha
  exact ThinPartAmbientEigenspaces.firstValue A ha
local notation "F" => firstValue Γ h e A

theorem firstValue_pos : 0 < F := by
  letI : CompactSpace (Ambient Γ) := e.symm.compactSpace
  letI := ThinPartUniformizingAction.finite_volume Γ h ha
  exact ThinPartAmbientEigenspaces.firstValue_pos A ha

/-- The derived bound quantifies every original mean-zero H1 value with its actual original energy. -/
theorem firstValue_bound (u : H) (hm : ∫ y, sv u y ∂μ = 0) : F*‖sv u‖^2 ≤ D u u := by
  letI : CompactSpace (Ambient Γ) := e.symm.compactSpace
  letI := ThinPartUniformizingAction.finite_volume Γ h ha
  have hn : ThinPartAmbientScalarH1.value A ha (E u) ∈ ThinPartAmbientFirstEigenvalue.meanZero (h := h) := by
    rw [ThinPartAmbientFirstEigenvalue.meanZero_iff,ThinPartSourceOperator.value_pull Γ h pr e ep sm hg A,
      integral_pull Γ h pr e ep sm hg]
    exact hm
  have hb := ThinPartAmbientEigenspaces.firstValue_bound A ha (E u) hn
  rwa [ThinPartSourceOperator.value_pull Γ h pr e ep sm hg A,(U).norm_map,
    ← ThinPartSourceOperator.dirichlet_pull Γ h pr e ep sm hg A] at hb

/-- Canonical source sharp value is attained in the full actual original stronger operator domain. -/
theorem firstValue_attained : ∃ f : Lp ℝ 2 μ, f ≠ 0 ∧
    f ∈ ThinPartSourceOperator.eigenspace Γ h pr e ep sm hg A F ∧ ∫ y, f y ∂μ = 0 := by
  letI : CompactSpace (Ambient Γ) := e.symm.compactSpace
  letI := ThinPartUniformizingAction.finite_volume Γ h ha
  obtain ⟨v,hv,he⟩ := ThinPartAmbientEigenspaces.firstValue_attained A ha
  refine ⟨(U).symm v,?_,?_,?_⟩
  · intro hz
    exact hv ((U).symm.injective (hz.trans (map_zero (U).symm).symm))
  · change U ((U).symm v) ∈ ThinPartAmbientEigenspaces.eigenspace A ha F
    rwa [LinearIsometryEquiv.apply_symm_apply]
  · rw [← integral_pull Γ h pr e ep sm hg,LinearIsometryEquiv.apply_symm_apply]
    exact (ThinPartAmbientFirstEigenvalue.meanZero_iff v).mp
      (ThinPartAmbientEigenspaces.eigen_mean_zero A ha _ (ne_of_gt (firstValue_pos Γ h pr e ep sm hg A)) v he)

/-- Every positive actual original operator eigenvalue is bounded below by the canonical sharp value. -/
theorem firstValue_le_eigenvalue (lambda : ℝ) (hl : 0 < lambda) (f : Lp ℝ 2 μ)
    (hf : f ∈ ThinPartSourceOperator.eigenspace Γ h pr e ep sm hg A lambda) (hn : f ≠ 0) : F ≤ lambda := by
  letI : CompactSpace (Ambient Γ) := e.symm.compactSpace
  letI := ThinPartUniformizingAction.finite_volume Γ h ha
  apply ThinPartAmbientEigenspaces.firstValue_le_eigenvalue A ha lambda hl (U f) hf
  intro hz
  exact hn ((U).injective (hz.trans (map_zero U).symm))

/-- The original all-H1 variational principle with actual nonzero attainment uniquely determines firstValue. -/
theorem sharp_value_unique (lambda : ℝ) (u : H) (hu : sv u ≠ 0) (hm : ∫ y, sv u y ∂μ = 0)
    (he : D u u = lambda*‖sv u‖^2)
    (hb : ∀ v : H, (∫ y, sv v y ∂μ) = 0 → lambda*‖sv v‖^2 ≤ D v v) : lambda = F := by
  letI : CompactSpace (Ambient Γ) := e.symm.compactSpace
  letI := ThinPartUniformizingAction.finite_volume Γ h ha
  apply ThinPartAmbientEigenspaces.sharp_value_unique A ha lambda (E u)
  · rw [ThinPartSourceOperator.value_pull Γ h pr e ep sm hg A]
    intro hz
    exact hu ((U).injective (hz.trans (map_zero U).symm))
  · rw [ThinPartAmbientFirstEigenvalue.meanZero_iff,ThinPartSourceOperator.value_pull Γ h pr e ep sm hg A,
      integral_pull Γ h pr e ep sm hg]
    exact hm
  · rw [← ThinPartSourceOperator.dirichlet_pull Γ h pr e ep sm hg A,
      ThinPartSourceOperator.value_pull Γ h pr e ep sm hg A,(U).norm_map]
    exact he
  · intro w hw
    let v := (E).symm w
    have hv : E v = w := (E).apply_symm_apply w
    have hm' : (∫ y, sv v y ∂μ) = 0 := by
      rw [← integral_pull Γ h pr e ep sm hg,← ThinPartSourceOperator.value_pull Γ h pr e ep sm hg A,hv]
      exact (ThinPartAmbientFirstEigenvalue.meanZero_iff _).mp hw
    have hh := hb v hm'
    rw [← (U).norm_map (sv v),ThinPartSourceOperator.dirichlet_pull Γ h pr e ep sm hg A,
      ← ThinPartSourceOperator.value_pull Γ h pr e ep sm hg A,hv] at hh
    exact hh

/-- Auxiliary native Borel frames do not change the source canonical value. -/
theorem firstValue_cover (B : ThinPartAmbientL2.Cover Γ h) : firstValue Γ h e A = firstValue Γ h e B := by
  letI : CompactSpace (Ambient Γ) := e.symm.compactSpace
  letI := ThinPartUniformizingAction.finite_volume Γ h ha
  exact ThinPartAmbientEigenspaces.firstValue_cover A ha B

end Compact
end Source

section NativeSL2
variable (Λ : Subgroup SL(2,ℝ)) [DiscreteTopology Λ] [IsMulTorsionFree Λ]
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
variable [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun y : M => TangentSpace P y)]
variable [IsRiemannianManifold P M] [CompactSpace M]
variable (pr : ℍ → M) (e : Ambient (ThinPartUniformizingAction.nativeGroup Λ) ≃ₜ M)
variable (ep : ∀ z, e (ambientProjection (ThinPartUniformizingAction.nativeGroup Λ) z) = pr z) (sm : IsLocalDiffeomorph C P ω pr)
variable (hg : ∀ (z : ℍ) (v u : TangentSpace C z),
  @inner ℝ (TangentSpace P (pr z)) _ (mfderiv C P pr z v) (mfderiv C P pr z u) =
    upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z u))
local notation "G" => ThinPartUniformizingAction.nativeGroup Λ
local notation "hd" => ThinPartUniformizingAction.nativeGroup_localDisjoint Λ
include Λ ep sm hg

/-- The original source metric infimum is positive and actually attained by a full rectifiable loop. -/
theorem original_systole_attained : ∃ ell > 0, rectifiableSystole M = ENNReal.ofReal ell ∧
    ENNReal.ofReal ell ∈ rectifiableLoopLengths M := by
  letI : CompactSpace (Ambient G) := e.symm.compactSpace
  obtain ⟨ell,hell,hs,hm,hc⟩ := ThinPartAmbientLengthMetric.source_rectifiable_attained Λ
  refine ⟨ell,hell,?_,?_⟩
  · rw [source_systole G hd pr e ep sm hg]
    exact hs
  · rw [source_lengths G hd pr e ep sm hg]
    exact hm

/-- Actual original area and original full rectifiable systole imply the canonical source spectral thin bound. -/
theorem original_firstValue_thin (A : ThinPartAmbientL2.Cover G hd)
    (hsys : rectifiableSystole M ≤ ENNReal.ofReal (31/20))
    (harea : (ThinPartSourceVolume.metricVolume (M := M) G hd e).real univ = 4*Real.pi) :
    firstValue (M := M) G hd e A < 3823719/1000000 := by
  letI : CompactSpace (Ambient G) := e.symm.compactSpace
  letI := ThinPartUniformizingAction.finite_volume G hd (ThinPartUniformizingAction.nativeGroup_analytic Λ)
  have hs : ThinPartAmbientLengthMetric.rectifiableSystole G hd (ThinPartUniformizingAction.nativeGroup_analytic Λ) ≤
      ENNReal.ofReal (31/20) := by
    rw [← source_systole G hd pr e ep sm hg]
    exact hsys
  have hv : (ThinPartAmbientVolume.metricVolume G hd).real univ = 4*Real.pi := by
    change ((ThinPartSourceVolume.metricVolume (M := M) G hd e) univ).toReal = _ at harea
    change ((ThinPartAmbientVolume.metricVolume G hd) univ).toReal = _
    rw [ThinPartSourceVolume.total_volume (M := M) G hd pr e ep sm hg] at harea
    exact harea
  exact ThinPartAmbientEigenspaces.source_firstValue_thin Λ A hs hv

end NativeSL2

/-- A genuine original cyclic metric source has full attained rectifiable systole exactly one. -/
theorem genuine_cyclic_systole :
    let Γ := periodGroup 1
    let h := cyclic_localDisjoint 1
    let hc := ThinPartIsometryAnalytic.groups_analytic Γ
    letI := ThinPartAmbientLengthMetric.emetric Γ h hc
    rectifiableSystole (Ambient Γ) = 1 ∧ 1 ∈ rectifiableLoopLengths (Ambient Γ) := by
  exact ThinPartAmbientLengthMetric.genuine_cyclic_rectifiable

end Bolza.ThinPartSourceThin
