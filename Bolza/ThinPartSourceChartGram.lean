/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartMetricFirstValue

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartSourceChartGram
open Topology Set Filter MeasureTheory Bundle
open scoped UpperHalfPlane ContDiff Manifold ENNReal Bundle
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ, Plane)

/-- The genuine Fermi form pulled back by an arbitrary coordinate differential. -/
def fermiGram (r : ℝ) (L : Plane →L[ℝ] Plane) : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
  ThinPartCollarCylinder.metric 1 r (L (ThinPartFermiMetricVolume.coordinateVector i))
    (L (ThinPartFermiMetricVolume.coordinateVector j))

/-- No isometry hypothesis is required for the actual Gram determinant change of variables. -/
theorem fermiGram_det (r : ℝ) (L : Plane →L[ℝ] Plane) :
    (fermiGram r L).det = Real.cosh r^2 * (LinearMap.det L.toLinearMap)^2 := by
  rw [Matrix.det_fin_two,ThinPartAmbientVolume.determinant_columns]
  simp only [fermiGram,ThinPartFermiMetricVolume.coordinateVector,Matrix.cons_val_zero,
    Matrix.cons_val_one,ThinPartCollarCylinder.metric,one_mul]
  ring

theorem fermiGram_density (r : ℝ) (L : Plane →L[ℝ] Plane) :
    Real.sqrt (fermiGram r L).det = Real.cosh r * |LinearMap.det L.toLinearMap| := by
  rw [fermiGram_det,← mul_pow,Real.sqrt_sq_eq_abs,abs_mul,abs_of_pos (Real.cosh_pos r)]

variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [RiemannianBundle (fun y : M => TangentSpace P y)]

/-- Actual installed-source Gram matrix of an arbitrary parametrization. -/
def gram (f : Plane → M) (p : Plane) : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
  @inner ℝ (TangentSpace P (f p)) _
    (mfderiv P P f p (ThinPartFermiMetricVolume.coordinateVector i))
    (mfderiv P P f p (ThinPartFermiMetricVolume.coordinateVector j))

def density (f : Plane → M) (p : Plane) : ℝ := Real.sqrt (gram f p).det

variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    (pr : ℍ → M) (e : Ambient Γ ≃ₜ M) (ep : ∀ z, e (ambientProjection Γ z) = pr z)
    (sm : IsLocalDiffeomorph 𝓘(ℝ,ℂ) P ω pr)
    (hg : ∀ (z : ℍ) (v u : TangentSpace 𝓘(ℝ,ℂ) z),
      @inner ℝ (TangentSpace P (pr z)) _ (mfderiv 𝓘(ℝ,ℂ) P pr z v) (mfderiv 𝓘(ℝ,ℂ) P pr z u) =
        upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z u))
include ep sm hg

/-- An arbitrary differentiable reparametrization has its literal original-metric Gram matrix. -/
theorem reparam_gram (z : ℍ) (ψ : Plane → Plane) (p : Plane) (hψ : DifferentiableAt ℝ ψ p) :
    gram ((ThinPartSourceVolume.chart Γ h e z).symm ∘ ψ) p = fermiGram (ψ p).1 (fderiv ℝ ψ p) := by
  have hd := mfderiv_comp p
    ((ThinPartSourceVolume.inverseChart_analytic Γ h pr e ep sm z).mdifferentiable (by simp) (ψ p))
    hψ.mdifferentiableAt
  rw [mfderiv_eq_fderiv] at hd
  ext i j
  change @inner ℝ (TangentSpace P ((ThinPartSourceVolume.chart Γ h e z).symm (ψ p))) _
    (mfderiv P P ((ThinPartSourceVolume.chart Γ h e z).symm ∘ ψ) p (ThinPartFermiMetricVolume.coordinateVector i))
    (mfderiv P P ((ThinPartSourceVolume.chart Γ h e z).symm ∘ ψ) p (ThinPartFermiMetricVolume.coordinateVector j)) = _
  rw [hd]
  exact ThinPartSourceVolume.inverseChart_inner Γ h pr e ep sm hg z (ψ p) _ _

/-- Actual source Gram density transforms with the absolute coordinate Jacobian in both orientations. -/
theorem reparam_density (z : ℍ) (ψ : Plane → Plane) (p : Plane) (hψ : DifferentiableAt ℝ ψ p) :
    density ((ThinPartSourceVolume.chart Γ h e z).symm ∘ ψ) p =
      Real.cosh (ψ p).1 * |LinearMap.det (fderiv ℝ ψ p).toLinearMap| := by
  rw [density,reparam_gram Γ h pr e ep sm hg z ψ p hψ,fermiGram_density]

/-- Actual transition from any original atlas chart into a derived source Gram chart. -/
def transition (c : OpenPartialHomeomorph M Plane) (z : ℍ) : OpenPartialHomeomorph Plane Plane :=
  c.symm.trans (ThinPartSourceVolume.chart Γ h e z)

/-- Atlas compatibility derives the full coordinate transition differential on its actual open source. -/
theorem transition_differentiable (c : OpenPartialHomeomorph M Plane) (hc : c ∈ IsManifold.maximalAtlas P ω M)
    (z : ℍ) (p : Plane) (hp : p ∈ (transition Γ h e c z).source) :
    DifferentiableAt ℝ (transition Γ h e c z) p := by
  have hci := contMDiffAt_symm_of_mem_maximalAtlas (I := P) hc hp.1
  have ht := (ThinPartSourceVolume.chart_analytic Γ h pr e ep sm z (c.symm p) hp.2).mdifferentiableAt (by simp)
  have hd := ht.comp p (hci.mdifferentiableAt (by simp))
  exact mdifferentiableAt_iff_differentiableAt.mp hd

/-- Actual atlas compatibility gives analyticity of the literal overlap transition. -/
theorem transition_analytic (c : OpenPartialHomeomorph M Plane) (hc : c ∈ IsManifold.maximalAtlas P ω M)
    (z : ℍ) (p : Plane) (hp : p ∈ (transition Γ h e c z).source) :
    ContDiffAt ℝ ω (transition Γ h e c z) p := by
  have hi := contMDiffAt_symm_of_mem_maximalAtlas (I := P) hc hp.1
  exact ((ThinPartSourceVolume.chart_analytic Γ h pr e ep sm z (c.symm p) hp.2).comp p hi).contDiffAt

/-- The actual atlas inverse and its reparametrized source inverse agree on a genuine neighborhood. -/
theorem inverse_germ (c : OpenPartialHomeomorph M Plane) (z : ℍ) (p : Plane)
    (hp : p ∈ (transition Γ h e c z).source) :
    (c.symm : Plane → M) =ᶠ[𝓝 p] (ThinPartSourceVolume.chart Γ h e z).symm ∘ transition Γ h e c z := by
  filter_upwards [(transition Γ h e c z).open_source.mem_nhds hp] with q hq
  exact ((ThinPartSourceVolume.chart Γ h e z).left_inv hq.2).symm

/-- The actual original atlas Gram density, rather than a supplied density law, has the exact Jacobian. -/
theorem atlas_density (c : OpenPartialHomeomorph M Plane) (hc : c ∈ IsManifold.maximalAtlas P ω M)
    (z : ℍ) (p : Plane) (hp : p ∈ (transition Γ h e c z).source) :
    density c.symm p = Real.cosh (transition Γ h e c z p).1 *
      |LinearMap.det (fderiv ℝ (transition Γ h e c z) p).toLinearMap| := by
  have he := inverse_germ Γ h pr e ep sm hg c z p hp
  have hd := he.mfderiv_eq (I := P) (I' := P)
  have hv := he.self_of_nhds
  have hm : gram c.symm p = gram ((ThinPartSourceVolume.chart Γ h e z).symm ∘ transition Γ h e c z) p := by
    unfold gram
    rw [hd,hv]
    rfl
  rw [density,hm]
  exact reparam_density Γ h pr e ep sm hg z _ p (transition_differentiable Γ h pr e ep sm hg c hc z p hp)

/-- The pinned Jacobian theorem transports the arbitrary original atlas density on each actual overlap. -/
theorem transition_lintegral (c : OpenPartialHomeomorph M Plane) (hc : c ∈ IsManifold.maximalAtlas P ω M)
    (z : ℍ) (F : Plane → ℝ≥0∞) :
    (∫⁻ q in (transition Γ h e c z).target, F q ∂ThinPartAmbientVolume.coordinateVolume) =
      ∫⁻ p in (transition Γ h e c z).source, ENNReal.ofReal (density c.symm p) * F (transition Γ h e c z p) := by
  let T := transition Γ h e c z
  rw [ThinPartAmbientVolume.coordinate_setLIntegral T.target T.open_target.measurableSet]
  have hj := lintegral_image_eq_lintegral_abs_det_fderiv_mul ((volume : Measure ℝ).prod volume)
    T.open_source.measurableSet
    (fun p hp => (transition_differentiable Γ h pr e ep sm hg c hc z p hp).hasFDerivAt.hasFDerivWithinAt)
    T.injOn (fun q => ENNReal.ofReal (Real.cosh q.1) * F q)
  rw [T.image_source_eq_target] at hj
  change (∫⁻ q in T.target, ENNReal.ofReal (Real.cosh q.1) * F q ∂((volume : Measure ℝ).prod volume)) = _
  rw [hj]
  apply setLIntegral_congr_fun T.open_source.measurableSet
  intro p hp
  dsimp only
  rw [atlas_density Γ h pr e ep sm hg c hc z p hp,ENNReal.ofReal_mul (Real.cosh_pos _).le]
  ring

variable [MeasurableSpace M] [BorelSpace M]
include h

/-- The independently defined actual atlas Gram density is continuous on its entire actual target. -/
theorem density_continuousOn (c : OpenPartialHomeomorph M Plane) (hc : c ∈ IsManifold.maximalAtlas P ω M) :
    ContinuousOn (density c.symm) c.target := by
  intro p hp
  obtain ⟨S,hS,hcov⟩ := ThinPartSourceVolume.exists_countable_charts Γ h pr e ep sm hg
  have hq : c.symm p ∈ ⋃ z ∈ S,(ThinPartSourceVolume.chart Γ h e z).source := by rw [hcov]; trivial
  obtain ⟨z,hq⟩ := mem_iUnion.mp hq
  obtain ⟨hz,hq⟩ := mem_iUnion.mp hq
  have ht : p ∈ (transition Γ h e c z).source := ⟨hp,hq⟩
  let T := transition Γ h e c z
  have hT := transition_analytic Γ h pr e ep sm hg c hc z p ht
  have hd := hT.continuousAt_fderiv (by simp)
  have hdet : ContinuousAt (fun q => LinearMap.det (fderiv ℝ T q).toLinearMap) p := by
    simp_rw [ThinPartAmbientVolume.determinant_columns]
    exact (((hd.clm_apply continuousAt_const).fst).mul ((hd.clm_apply continuousAt_const).snd)).sub
      (((hd.clm_apply continuousAt_const).fst).mul ((hd.clm_apply continuousAt_const).snd))
  have H : ContinuousAt (fun q => Real.cosh (T q).1 * |LinearMap.det (fderiv ℝ T q).toLinearMap|) p :=
    (Real.continuous_cosh.continuousAt.comp hT.continuousAt.fst).mul hdet.abs
  apply (H.congr ?_).continuousWithinAt
  filter_upwards [T.open_source.mem_nhds ht] with q hq
  exact (atlas_density Γ h pr e ep sm hg c hc z q hq).symm
end Bolza.ThinPartSourceChartGram
