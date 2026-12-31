/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityGaugeMetric
public import Bolza.LocalMaximalityConformalCorrection
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityConformalConnection
open Topology Bundle
open scoped Manifold ContDiff
open ThinPartFermi ThinPartConnectionTransport
local notation "P" => 𝓘(ℝ,Plane)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [g : RiemannianBundle (fun p : M => TangentSpace P p)]
    [hg : IsContMDiffRiemannianBundle P 1 Plane (fun p : M => TangentSpace P p)]
variable (ell : (p : M) → TangentSpace P p →L[ℝ] ℝ)
    (G : (p : M) → TangentSpace P p)
/-- Fix the unscaled connection and the actual bilinear correction before changing metrics. -/
def conformal : CovariantDerivative P Plane (TangentSpace P : M → Type _) :=
  (connection M).addOneForm (fun p => LocalMaximalityConformalCorrection.correction (ell p) (G p))
/-- This is the literal value of the constructed connection; LC comparison will require differentiable tests. -/
theorem conformal_apply (Y : (p : M) → TangentSpace P p) (p : M) (X : TangentSpace P p) :
    conformal ell G Y p X=connection M Y p X+
      (ell p X • Y p+ell p (Y p) • X-g.g.inner p (Y p) X • G p) := by
  change connection M Y p X+LocalMaximalityConformalCorrection.correction (ell p) (G p) (Y p) X=_
  rw [LocalMaximalityConformalCorrection.correction_apply]
  rfl
/-- Symmetry of the literal correction preserves zero torsion. -/
theorem torsion_zero : (conformal ell G).torsion=0 := by
  apply (conformal ell G).torsion_eq_zero_iff.mpr
  intro X Y p hX hY
  have ht := (connection_leviCivita M).torsion
  have hv := (connection M).torsion_apply hX hY
  rw [ht] at hv
  rw [conformal_apply,conformal_apply]
  have hs := LocalMaximalityConformalCorrection.correction_symmetric (ell p) (G p) (X p) (Y p)
  have hc : (ell p (X p) • Y p+ell p (Y p) • X p-g.g.inner p (Y p) (X p) • G p)=
      (ell p (Y p) • X p+ell p (X p) • Y p-g.g.inner p (X p) (Y p) • G p) := hs
  rw [hc]
  have hz : connection M Y p (X p)-connection M X p (Y p)=VectorField.mlieBracket P X Y p := by
    simpa only [Pi.zero_apply,IsZeroApply.zero_apply,sub_eq_zero] using hv.symm
  calc
    _ = connection M Y p (X p)-connection M X p (Y p) := by abel
    _ = _ := hz
/-- Differentiate the actual scaled pairing using only scalar and tested-section differentiability. -/
theorem pairing_derivative (q : M → ℝ)
    (hq : ∀ p,MDifferentiableAt P IR q p)
    (hdq : ∀ p X,mvfderiv P q p X=2*q p*ell p X)
    (hG : ∀ p U,g.g.inner p (G p) U=ell p U)
    (h : RiemannianBundle (fun p : M => TangentSpace P p))
    (hp : ∀ p U V,h.g.inner p U V=q p*g.g.inner p U V) :
    letI := g
    letI := hg
    ∀ (X Y Z : (p : M) → TangentSpace P p) (p : M),
      MDifferentiableAt P (P).tangent (fun r => (⟨r,Y r⟩ : TangentBundle P M)) p →
      MDifferentiableAt P (P).tangent (fun r => (⟨r,Z r⟩ : TangentBundle P M)) p →
      mfderiv P IR (fun r => h.g.inner r (Y r) (Z r)) p (X p)=
        h.g.inner p (conformal ell G Y p (X p)) (Z p)+
        h.g.inner p (Y p) (conformal ell G Z p (X p)) := by
  letI := g
  letI := hg
  intro X Y Z p hY hZ
  have he : (fun r => h.g.inner r (Y r) (Z r))=
      (fun r => q r*g.g.inner r (Y r) (Z r)) := by funext r;exact hp r (Y r) (Z r)
  have hb := (connection_leviCivita M).isMetricCompatible.mvfderiv_inner_eq X hY hZ
  have hm := congrArg (fun L => L (X p)) (mvfderiv_fun_mul (hq p) (hY.inner_bundle hZ))
  have hc := LocalMaximalityConformalCorrection.correction_pair (ell p) (G p) (hG p) (X p) (Y p) (Z p)
  change mvfderiv P (fun r => q r*g.g.inner r (Y r) (Z r)) p (X p)=
    (q p • mvfderiv P (fun r => g.g.inner r (Y r) (Z r)) p+
      g.g.inner p (Y p) (Z p) • mvfderiv P q p) (X p) at hm
  change mvfderiv P (fun r => g.g.inner r (Y r) (Z r)) p (X p)=
    g.g.inner p (connection M Y p (X p)) (Z p)+
      g.g.inner p (Y p) (connection M Z p (X p)) at hb
  rw [he]
  change mvfderiv P (fun r => q r*g.g.inner r (Y r) (Z r)) p (X p)=_
  rw [hm]
  change q p*mvfderiv P (fun r => g.g.inner r (Y r) (Z r)) p (X p)+
    g.g.inner p (Y p) (Z p)*mvfderiv P q p (X p)=_
  rw [hb,hdq,hp,hp]
  change _=q p*inner ℝ (connection M Y p (X p)+
      LocalMaximalityConformalCorrection.correction (ell p) (G p) (Y p) (X p)) (Z p)+
    q p*inner ℝ (Y p) (connection M Z p (X p)+
      LocalMaximalityConformalCorrection.correction (ell p) (G p) (Z p) (X p))
  rw [inner_add_left,inner_add_right]
  linear_combination -(q p)*hc
/-- Install the scaled C1 metric only after fixing the constructed connection. -/
theorem compatible (q : M → ℝ)
    (hq : ∀ p,MDifferentiableAt P IR q p)
    (hdq : ∀ p X,mvfderiv P q p X=2*q p*ell p X)
    (hG : ∀ p U,g.g.inner p (G p) U=ell p U)
    (h : RiemannianBundle (fun p : M => TangentSpace P p))
    (hh : letI := h;IsContMDiffRiemannianBundle P 1 Plane (fun p : M => TangentSpace P p))
    (hp : ∀ p U V,h.g.inner p U V=q p*g.g.inner p U V) :
    letI := g
    letI := hg
    let cov := conformal ell G
    letI := h
    letI := hh
    cov.IsMetricCompatible := by
  letI := g
  letI := hg
  let cov := conformal ell G
  have hid := pairing_derivative ell G q hq hdq hG h hp
  letI := h
  letI := hh
  apply (CovariantDerivative.isMetricCompatible_iff (cov := cov)).mpr
  intro p X Y Z hX hY hZ
  exact hid X Y Z p hY hZ
/-- The constructed connection is the scaled Levi-Civita connection on differentiable tests. -/
theorem leviCivita (q : M → ℝ)
    (hq : ∀ p,MDifferentiableAt P IR q p)
    (hdq : ∀ p X,mvfderiv P q p X=2*q p*ell p X)
    (hG : ∀ p U,g.g.inner p (G p) U=ell p U)
    (h : RiemannianBundle (fun p : M => TangentSpace P p))
    (hh : letI := h;IsContMDiffRiemannianBundle P 1 Plane (fun p : M => TangentSpace P p))
    (hp : ∀ p U V,h.g.inner p U V=q p*g.g.inner p U V) :
    letI := g
    letI := hg
    let cov := conformal ell G
    letI := h
    letI := hh
    cov.IsLeviCivitaConnection ∧
      ∀ (Y : (p : M) → TangentSpace P p) (p : M),
        MDifferentiableAt P (P).tangent (fun r => (⟨r,Y r⟩ : TangentBundle P M)) p →
        cov Y p=connection M Y p := by
  letI := g
  letI := hg
  let cov := conformal ell G
  have hm := compatible ell G q hq hdq hG h hh hp
  have hz := torsion_zero ell G
  letI := h
  letI := hh
  have hl : cov.IsLeviCivitaConnection := ⟨hm,hz⟩
  refine ⟨hl,?_⟩
  intro Y p hY
  ext X
  exact hl.uniqueness P (connection_leviCivita M) hY X
/-- In dimension two, the rank-one correction trace cancels the scalar Leibniz term. -/
theorem trace_scaled (q : M → ℝ)
    (hq : ∀ p,MDifferentiableAt P IR q p)
    (hdq : ∀ p X,mvfderiv P q p X=2*q p*ell p X)
    (hG : ∀ p U,g.g.inner p (G p) U=ell p U)
    (h : RiemannianBundle (fun p : M => TangentSpace P p))
    (hh : letI := h;IsContMDiffRiemannianBundle P 1 Plane (fun p : M => TangentSpace P p))
    (hp : ∀ p U V,h.g.inner p U V=q p*g.g.inner p U V) :
    letI := g
    letI := hg
    let cov0 := connection M
    letI := h
    letI := hh
    ∀ (Y : (p : M) → TangentSpace P p) (p : M),
      MDifferentiableAt P (P).tangent (fun r => (⟨r,Y r⟩ : TangentBundle P M)) p →
      LinearMap.trace ℝ (TangentSpace P p) (cov0 (fun r => q r • Y r) p).toLinearMap=
        q p*LinearMap.trace ℝ (TangentSpace P p) (connection M Y p).toLinearMap := by
  dsimp only
  letI := g
  letI := hg
  let cov0 := connection M
  have hc (p : M) (Y : TangentSpace P p) :
      LinearMap.trace ℝ (TangentSpace P p)
        (LocalMaximalityConformalCorrection.correction (ell p) (G p) Y).toLinearMap=2*ell p Y := by
    rw [LocalMaximalityConformalCorrection.correction_trace (ell p) (G p) (hG p) Y]
    have hd : Module.finrank ℝ (TangentSpace P p)=2 := by
      change Module.finrank ℝ (ℝ × ℝ)=2
      simp
    rw [hd]
    norm_num
  have hbase (Y : (p : M) → TangentSpace P p) (p : M)
      (hY : MDifferentiableAt P (P).tangent (fun r => (⟨r,Y r⟩ : TangentBundle P M)) p) :
      LinearMap.trace ℝ (TangentSpace P p) (cov0 (fun r => q r • Y r) p).toLinearMap=
        q p*LinearMap.trace ℝ (TangentSpace P p) (conformal ell G Y p).toLinearMap := by
    have hl := cov0.isCovariantDerivativeOnUniv.leibniz hY (hq p)
    change cov0 (fun r => q r • Y r) p=q p • cov0 Y p+(mvfderiv P q p).smulRight (Y p) at hl
    rw [hl]
    change LinearMap.trace ℝ (TangentSpace P p)
      (q p • (cov0 Y p).toLinearMap+(mvfderiv P q p).toLinearMap.smulRight (Y p))=
      q p*LinearMap.trace ℝ (TangentSpace P p)
        ((cov0 Y p).toLinearMap+
          (LocalMaximalityConformalCorrection.correction (ell p) (G p) (Y p)).toLinearMap)
    rw [map_add,map_smul,LinearMap.trace_smulRight,map_add,hc]
    change q p*LinearMap.trace ℝ (TangentSpace P p) (cov0 Y p).toLinearMap+mvfderiv P q p (Y p)=_
    rw [hdq]
    ring
  have he := (leviCivita ell G q hq hdq hG h hh hp).2
  letI := h
  letI := hh
  intro Y p hY
  rw [← he Y p hY]
  exact hbase Y p hY
/-- Differentiate the literal exponential conformal weight from pointwise scalar differentiability. -/
theorem exp_derivative (f : M → ℝ) (p : M)
    (hf : MDifferentiableAt P IR f p) (X : TangentSpace P p) :
    mvfderiv P (fun r => Real.exp (2*f r)) p X=
      2*Real.exp (2*f p)*mvfderiv P f p X := by
  have hd : HasDerivAt (fun t : ℝ => 2*t) 2 (f p) := by
    simpa using (hasDerivAt_id (f p)).const_mul 2
  have he := (Real.hasDerivAt_exp (2*f p)).comp (f p) hd
  change HasDerivAt (fun t : ℝ => Real.exp (2*t)) (Real.exp (2*f p)*2) (f p) at he
  have hc := mvfderiv_comp_apply p he.differentiableAt.mdifferentiableAt hf X
  change mvfderiv P (fun r => Real.exp (2*f r)) p X=
    mvfderiv IR (fun t : ℝ => Real.exp (2*t)) (f p) (mfderiv P IR f p X) at hc
  rw [hc,mvfderiv_eq_fderiv,he.hasFDerivAt.fderiv]
  change mvfderiv P f p X*(Real.exp (2*f p)*2)=
    2*Real.exp (2*f p)*mvfderiv P f p X
  ring
end Bolza.LocalMaximalityConformalConnection

run_cmd do
  for n in [``Bolza.LocalMaximalityConformalConnection.conformal,
      ``Bolza.LocalMaximalityConformalConnection.conformal_apply,
      ``Bolza.LocalMaximalityConformalConnection.torsion_zero,
      ``Bolza.LocalMaximalityConformalConnection.pairing_derivative,
      ``Bolza.LocalMaximalityConformalConnection.compatible,
      ``Bolza.LocalMaximalityConformalConnection.leviCivita,
      ``Bolza.LocalMaximalityConformalConnection.trace_scaled,
      ``Bolza.LocalMaximalityConformalConnection.exp_derivative] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
