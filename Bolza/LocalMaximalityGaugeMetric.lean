/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityGaugeConnection
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityGaugeMetric
open Topology Bundle
open scoped Manifold ContDiff
open ThinPartFermi ThinPartConnectionTransport LocalMaximalityGaugeConnection
local notation "P" => 𝓘(ℝ,Plane)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [g : RiemannianBundle (fun p : M => TangentSpace P p)]
    [hg : IsContMDiffRiemannianBundle P 1 Plane (fun p : M => TangentSpace P p)]
variable (B : (p : M) → TangentSpace P p →L[ℝ] TangentSpace P p)
    (A : (p : M) → TangentSpace P p ≃L[ℝ] TangentSpace P p)
    (hB : ∀ (p : M) (Y : (q : M) → TangentSpace P q),
      MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P M)) p →
      MDifferentiableAt P (P).tangent (fun q => (⟨q,B q (Y q)⟩ : TangentBundle P M)) p)
    (hA : ∀ p v,A p v=v+B p v)

include hA in
/-- Baseline compatibility and actual gauge evaluation differentiate the literal pullback pairing.
No regularity of the second metric is assumed for this scalar identity. -/
theorem pairing_derivative (h : RiemannianBundle (fun p : M => TangentSpace P p))
    (hp : ∀ p v w,h.g.inner p v w=g.g.inner p (A p v) (A p w)) :
    letI := g
    letI := hg
    ∀ (X Y Z : (q : M) → TangentSpace P q) (p : M),
      MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P M)) p →
      MDifferentiableAt P (P).tangent (fun q => (⟨q,Z q⟩ : TangentBundle P M)) p →
      mfderiv P 𝓘(ℝ,ℝ) (fun q => h.g.inner q (Y q) (Z q)) p (X p)=
        h.g.inner p (gauge B A hB Y p (X p)) (Z p)+
        h.g.inner p (Y p) (gauge B A hB Z p (X p)) := by
  letI := g
  letI := hg
  intro X Y Z p hY hZ
  have hAY : MDifferentiableAt P (P).tangent
      (fun q => (⟨q,A q (Y q)⟩ : TangentBundle P M)) p := by
    simpa only [hA,Pi.add_apply] using mdifferentiableAt_add_section hY (hB p Y hY)
  have hAZ : MDifferentiableAt P (P).tangent
      (fun q => (⟨q,A q (Z q)⟩ : TangentBundle P M)) p := by
    simpa only [hA,Pi.add_apply] using mdifferentiableAt_add_section hZ (hB p Z hZ)
  have he : (fun q => h.g.inner q (Y q) (Z q))=
      (fun q => g.g.inner q (A q (Y q)) (A q (Z q))) := by
    funext q;exact hp q (Y q) (Z q)
  have hd : mfderiv P 𝓘(ℝ,ℝ) (fun q => g.g.inner q (A q (Y q)) (A q (Z q))) p (X p)=
      g.g.inner p (connection M (fun q => A q (Y q)) p (X p)) (A p (Z p))+
      g.g.inner p (A p (Y p)) (connection M (fun q => A q (Z q)) p (X p)) := by
    exact (connection_leviCivita M).isMetricCompatible.mvfderiv_inner_eq X hAY hAZ
  calc
    _ = mfderiv P 𝓘(ℝ,ℝ) (fun q => g.g.inner q (A q (Y q)) (A q (Z q))) p (X p) :=
      congrArg (fun f : M → ℝ => (mfderiv P 𝓘(ℝ,ℝ) f p : TangentSpace P p →L[ℝ] ℝ) (X p)) he
    _ = g.g.inner p (connection M (fun q => A q (Y q)) p (X p)) (A p (Z p))+
        g.g.inner p (A p (Y p)) (connection M (fun q => A q (Z q)) p (X p)) := hd
    _ = _ := by
      rw [hp,hp,gauge_apply B A hB hA Y p hY,gauge_apply B A hB hA Z p hZ]
      simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply]

include hA in
/-- The SAME baseline-constructed gauge is compatible after installing the derived C1 pullback metric. -/
theorem compatible (h : RiemannianBundle (fun p : M => TangentSpace P p))
    (hh : letI := h; IsContMDiffRiemannianBundle P 1 Plane (fun p : M => TangentSpace P p))
    (hp : ∀ p v w,h.g.inner p v w=g.g.inner p (A p v) (A p w)) :
    letI := g
    letI := hg
    let cov := gauge B A hB
    letI := h
    letI := hh
    cov.IsMetricCompatible := by
  letI := g
  letI := hg
  let cov := gauge B A hB
  have hid := pairing_derivative B A hB hA h hp
  letI := h
  letI := hh
  apply (CovariantDerivative.isMetricCompatible_iff (cov := cov)).mpr
  intro p X Y Z hX hY hZ
  exact hid X Y Z p hY hZ
include hA in
/-- Zero torsion and derived compatibility identify the SAME gauge only on differentiable tests. -/
theorem leviCivita (h : RiemannianBundle (fun p : M => TangentSpace P p))
    (hh : letI := h; IsContMDiffRiemannianBundle P 1 Plane (fun p : M => TangentSpace P p))
    (hp : ∀ p v w,h.g.inner p v w=g.g.inner p (A p v) (A p w))
    (hz : letI := g; letI := hg; (gauge B A hB).torsion=0) :
    letI := g
    letI := hg
    let cov := gauge B A hB
    letI := h
    letI := hh
    cov.IsLeviCivitaConnection ∧
      ∀ (Y : (q : M) → TangentSpace P q) (p : M),
        MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P M)) p →
        cov Y p=connection M Y p := by
  letI := g
  letI := hg
  let cov := gauge B A hB
  have hc := compatible B A hB hA h hh hp
  letI := h
  letI := hh
  have hl : cov.IsLeviCivitaConnection := ⟨hc,hz⟩
  refine ⟨hl,?_⟩
  intro Y p hY
  ext V
  exact hl.uniqueness P (connection_leviCivita M) hY V

end Bolza.LocalMaximalityGaugeMetric
run_cmd do
  for n in [``Bolza.LocalMaximalityGaugeMetric.pairing_derivative,
      ``Bolza.LocalMaximalityGaugeMetric.compatible,
      ``Bolza.LocalMaximalityGaugeMetric.leviCivita] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
