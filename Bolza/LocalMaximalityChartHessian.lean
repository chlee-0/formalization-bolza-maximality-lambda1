/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityChartFields
public import Bolza.LocalMaximalityConformalConnection
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityChartHessian
open Topology Set Filter Bundle
open scoped Manifold ContDiff
open LocalMaximalityChartFields
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
local notation "C" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold C ω M]
/-- Neighborhood equality transports the actual real-valued scalar derivative. -/
theorem scalar_germ (f g : M → ℝ) (p : M) (he : f =ᶠ[𝓝 p] g) :
    letI := ThinPartRealModel.chartedSpace M
    mvfderiv P f p=mvfderiv P g p := by
  letI := ThinPartRealModel.chartedSpace M
  have H := he.mfderiv_eq (I := P) (I' := IR)
  ext V
  have H' := congrArg (fun L => L V) H
  simpa [mvfderiv,tangentSpaceCast,NormedSpace.fromTangentSpace,tangentSpaceCastModel] using H'
/-- The partial inverse is analytic only on the genuine open target. -/
theorem scalar_coordinates (c : OpenPartialHomeomorph M ℂ) (hc : c∈atlas ℂ M)
    (phi : M → ℝ) :
    letI := ThinPartRealModel.chartedSpace M
    letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
    ContMDiff P IR ∞ phi → ContDiffOn ℝ ∞ (phi ∘ c.symm) c.target := by
  letI := ThinPartRealModel.chartedSpace M
  letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
  intro hphi z hz
  have hs := ThinPartRealModel.identity_to_real.contMDiffAt.comp z
    (contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (I := C) (n := ω) hc) hz)
  have H := hphi.contMDiffAt.comp z (hs.of_le (show (∞ : ℕ∞ω)≤ω by simp))
  exact H.contDiffAt.contDiffWithinAt
/-- Differentiate a scalar twice along the actual constant-coordinate fields. -/
theorem scalar_second (c : OpenPartialHomeomorph M ℂ) (hc : c∈atlas ℂ M)
    (phi : M → ℝ) (f : ℂ → ℝ) (hf : ContDiffOn ℝ ∞ f c.target)
    (he : ∀ q∈c.source,phi q=f (c q)) (p : M) (hp : p∈c.source) (v w : ℂ) :
    letI := ThinPartRealModel.chartedSpace M
    letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
    mvfderiv P (fun q => mvfderiv P phi q (field c w q)) p (field c v p)=
      fderiv ℝ (fderiv ℝ f) (c p) v w := by
  letI := ThinPartRealModel.chartedSpace M
  letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ f) c.target :=
    hf.fderiv_of_isOpen c.open_target (by simp)
  have hDp := ((hD _ (c.map_source hp)).contDiffAt (c.open_target.mem_nhds (c.map_source hp))).differentiableAt (by simp)
  have hEval := hDp.hasFDerivAt.clm_apply (hasFDerivAt_const w (c p))
  have he' : (fun q => mvfderiv P phi q (field c w q)) =ᶠ[𝓝 p]
      ((fun z => fderiv ℝ f z w) ∘ c) := by
    filter_upwards [c.open_source.mem_nhds hp] with q hq
    have heq : phi =ᶠ[𝓝 q] f ∘ c := by
      filter_upwards [c.open_source.mem_nhds hq] with r hr
      exact he r hr
    rw [scalar_germ phi (f ∘ c) q heq]
    exact scalar_derivative c hc f q hq
      (((hf _ (c.map_source hq)).contDiffAt (c.open_target.mem_nhds (c.map_source hq))).differentiableAt (by simp)) w
  rw [scalar_germ _ _ p he',scalar_derivative c hc _ p hp hEval.differentiableAt v,hEval.fderiv]
  simp
/-- Actual mixed derivatives commute without supplied CR or scalar commutator data. -/
theorem scalar_commute (c : OpenPartialHomeomorph M ℂ) (hc : c∈atlas ℂ M)
    (phi : M → ℝ) :
    letI := ThinPartRealModel.chartedSpace M
    letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
    ContMDiff P IR ∞ phi → ∀ p∈c.source,∀ v w : ℂ,
      mvfderiv P (fun q => mvfderiv P phi q (field c w q)) p (field c v p)=
      mvfderiv P (fun q => mvfderiv P phi q (field c v q)) p (field c w p) := by
  letI := ThinPartRealModel.chartedSpace M
  letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
  intro hphi p hp v w
  have hf := scalar_coordinates c hc phi hphi
  have he : ∀ q∈c.source,phi q=(phi ∘ c.symm) (c q) := by
    intro q hq
    rw [Function.comp_apply,c.left_inv hq]
  rw [scalar_second c hc phi _ hf he p hp v w,scalar_second c hc phi _ hf he p hp w v]
  exact (((hf _ (c.map_source hp)).contDiffAt (c.open_target.mem_nhds (c.map_source hp))).isSymmSndFDerivAt (by simp)).eq v w
/-- Actual compatibility and zero torsion turn the derived scalar identity into Hessian symmetry.
The metric and gradient pairing are explicit generic inputs, derived by the curve consumer. -/
theorem gradient_symmetric (c : OpenPartialHomeomorph M ℂ) (hc : c∈atlas ℂ M)
    (phi : M → ℝ) :
    letI := ThinPartRealModel.chartedSpace M
    letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
    ∀ (g : RiemannianBundle (fun p : M => TangentSpace P p))
      (hg : letI := g;IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane (fun p : M => TangentSpace P p)),
      letI := g
      letI := hg
      ∀ (G : (p : M) → TangentSpace P p),
        ContMDiff P IR ∞ phi →
        (∀ r U,g.g.inner r (G r) U=mvfderiv P phi r U) →
        ∀ p∈c.source,
          MDifferentiableAt P (P).tangent (fun r => (⟨r,G r⟩ : TangentBundle P M)) p →
          ∀ v w : ℂ,
            g.g.inner p (ThinPartConnectionTransport.connection M G p (field c v p)) (field c w p)=
            g.g.inner p (ThinPartConnectionTransport.connection M G p (field c w p)) (field c v p) := by
  letI := ThinPartRealModel.chartedSpace M
  letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
  intro g hg
  letI := g
  letI := hg
  intro G hphi hGP p hp hG v w
  have hX := (field_regular c hc v p hp).mdifferentiableAt (by simp)
  have hY := (field_regular c hc w p hp).mdifferentiableAt (by simp)
  have hXY := (ThinPartConnectionTransport.connection_leviCivita M).isMetricCompatible.mvfderiv_inner_eq (field c v) hG hY
  have hYX := (ThinPartConnectionTransport.connection_leviCivita M).isMetricCompatible.mvfderiv_inner_eq (field c w) hG hX
  change mvfderiv P (fun r => g.g.inner r (G r) (field c w r)) p (field c v p)=
    g.g.inner p (ThinPartConnectionTransport.connection M G p (field c v p)) (field c w p)+
      g.g.inner p (G p) (ThinPartConnectionTransport.connection M (field c w) p (field c v p)) at hXY
  change mvfderiv P (fun r => g.g.inner r (G r) (field c v r)) p (field c w p)=
    g.g.inner p (ThinPartConnectionTransport.connection M G p (field c w p)) (field c v p)+
      g.g.inner p (G p) (ThinPartConnectionTransport.connection M (field c v) p (field c w p)) at hYX
  have eY : (fun r => g.g.inner r (G r) (field c w r))=(fun r => mvfderiv P phi r (field c w r)) := by
    funext r;exact hGP r (field c w r)
  have eX : (fun r => g.g.inner r (G r) (field c v r))=(fun r => mvfderiv P phi r (field c v r)) := by
    funext r;exact hGP r (field c v r)
  rw [eY] at hXY
  rw [eX] at hYX
  have ht := (ThinPartConnectionTransport.connection M).torsion_apply hX hY
  rw [(ThinPartConnectionTransport.connection_leviCivita M).torsion] at ht
  have hv : ThinPartConnectionTransport.connection M (field c w) p (field c v p)=
      ThinPartConnectionTransport.connection M (field c v) p (field c w p) := by
    simpa only [Pi.zero_apply,IsZeroApply.zero_apply,field_bracket c hc v w p hp,sub_zero,sub_eq_zero] using ht.symm
  rw [hv] at hXY
  have hcomm := scalar_commute c hc phi hphi p hp v w
  linarith only [hXY,hYX,hcomm]
end Bolza.LocalMaximalityChartHessian
run_cmd do
  for n in [``Bolza.LocalMaximalityChartHessian.scalar_germ,
      ``Bolza.LocalMaximalityChartHessian.scalar_coordinates,
      ``Bolza.LocalMaximalityChartHessian.scalar_second,
      ``Bolza.LocalMaximalityChartHessian.scalar_commute,
      ``Bolza.LocalMaximalityChartHessian.gradient_symmetric] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"