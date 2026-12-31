/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.T3MultipletBaseline
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
namespace Bolza.T3Corrector
open Complex Set Topology Filter Bundle MeasureTheory
open scoped ContDiff Manifold UpperHalfPlane ENNReal
open GluedCurve CurveAtlas WPNativeBolzaEvaluation
local notation "Ir" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)

/-- T06 consumes the decimal strings themselves, not their binary64 roundings. -/
def cD : ℝ := -6003982599824667/500000000000000
def cT : ℝ := 5147161982983/4000000000000

/-- T05 axes are kernel v,base component i,doublet component m. -/
def t0 : Fin 3 → Fin 3 → Fin 2 → ℝ :=
  ![![![0,0],![1/2,Real.sqrt 3/2],![0,0]],
    ![![0,0],![0,0],![1/2,-Real.sqrt 3/2]],
    ![![1,0],![0,0],![0,0]]]

/-- All six signed entries and all twenty-one zero entries are literal. -/
def t2p : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  ![![![0,0,-1],![0,0,0],![1,0,0]],
    ![![0,1,0],![-1,0,0],![0,0,0]],
    ![![0,0,0],![0,0,-1],![0,1,0]]]

def dt : Fin 3 → ℝ := ![1,1,-1]

/-- Exact change from vt to v coordinates. It is not an additional scalar fit. -/
def DT : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x v := dt v*x v
  map_add' x y := by funext v; change dt v*(x v+y v)=dt v*x v+dt v*y v; ring
  map_smul' r x := by funext v; change dt v*(r*x v)=r*(dt v*x v); ring

theorem DT_involution (x : Fin 3 → ℝ) : DT (DT x) = x := by
  funext v
  fin_cases v <;> simp [DT,dt]

/-- Literal raw source corrector matrix in v coordinates; no base mass occurs. -/
def chiS (v i : Fin 3) (p : Space) : ℝ :=
  cD * (∑ m : Fin 2,t0 v i m * T3MultipletBaseline.doubletRaw p m) +
  cT * (∑ m : Fin 3,t2p v i m * T3MultipletBaseline.tripletRaw p m)

/-- The complete sparse matrix, including its zero convention, as actual functions. -/
theorem chiS_matrix (p : Space) : (fun v i => chiS v i p) =
    ![![-cT*T3MultipletBaseline.tripletRaw p 2,
        cD*((1/2)*T3MultipletBaseline.doubletRaw p 0 +
          (Real.sqrt 3/2)*T3MultipletBaseline.doubletRaw p 1),
        cT*T3MultipletBaseline.tripletRaw p 0],
      ![cT*T3MultipletBaseline.tripletRaw p 1,-cT*T3MultipletBaseline.tripletRaw p 0,
        cD*((1/2)*T3MultipletBaseline.doubletRaw p 0 -
          (Real.sqrt 3/2)*T3MultipletBaseline.doubletRaw p 1)],
      ![cD*T3MultipletBaseline.doubletRaw p 0,-cT*T3MultipletBaseline.tripletRaw p 2,
        cT*T3MultipletBaseline.tripletRaw p 1]] := by
  funext v i
  fin_cases v <;> fin_cases i <;> simp [chiS,t0,t2p,Fin.sum_univ_succ] <;> ring <;> simp

/-- K is an exact normalization parameter; its physical WP identification is separate.
The source specialization is K=2W,not a ball midpoint or a base-mass factor. -/
def correctorValue (K : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) (p : Space) : ℝ :=
  -(∑ v : Fin 3,x v*chiS v i p) / Real.sqrt (2*K)

theorem correctorValue_add (K : ℝ) (x y : Fin 3 → ℝ) (i : Fin 3) (p : Space) :
    correctorValue K (x+y) i p = correctorValue K x i p+correctorValue K y i p := by
  unfold correctorValue
  simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,neg_add,add_div]

theorem correctorValue_smul (K r : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) (p : Space) :
    correctorValue K (r • x) i p = r*correctorValue K x i p := by
  unfold correctorValue
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]
  rw [← Finset.mul_sum]
  ring

theorem chiS_smooth (v i : Fin 3) : ContMDiff Ir IR ∞ (chiS v i) := by
  have hd : ContMDiff Ir IR ∞ (fun p =>
      ∑ m : Fin 2,t0 v i m*T3MultipletBaseline.doubletRaw p m) :=
    ContMDiff.sum (fun m _ => (contMDiff_const : ContMDiff Ir IR ∞
      (fun _ : Space => t0 v i m)).mul (T3MultipletBaseline.doublet_smooth m))
  have ht : ContMDiff Ir IR ∞ (fun p =>
      ∑ m : Fin 3,t2p v i m*T3MultipletBaseline.tripletRaw p m) :=
    ContMDiff.sum (fun m _ => (contMDiff_const : ContMDiff Ir IR ∞
      (fun _ : Space => t2p v i m)).mul (T3MultipletBaseline.triplet_smooth m))
  change ContMDiff Ir IR ∞ (fun p => cD*(∑ m : Fin 2,t0 v i m*
    T3MultipletBaseline.doubletRaw p m)+cT*(∑ m : Fin 3,t2p v i m*
    T3MultipletBaseline.tripletRaw p m))
  convert
    ((contMDiff_const : ContMDiff Ir IR ∞ (fun _ : Space => cD)).mul hd).add
    ((contMDiff_const : ContMDiff Ir IR ∞ (fun _ : Space => cT)).mul ht) using 1

theorem correctorValue_smooth (K : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    ContMDiff Ir IR ∞ (correctorValue K x i) := by
  change ContMDiff Ir IR ∞ (fun p => -(∑ v : Fin 3,x v*chiS v i p)/Real.sqrt (2*K))
  have hs : ContMDiff Ir IR ∞ (fun p => ∑ v : Fin 3,x v*chiS v i p) :=
    ContMDiff.sum (fun v _ => (contMDiff_const : ContMDiff Ir IR ∞
      (fun _ : Space => x v)).mul (chiS_smooth v i))
  exact hs.neg.div_const _

section Source
variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
@[instance_reducible]
def sourcePseudoMetric : PseudoEMetricSpace Space := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  infer_instance
attribute [local instance] sourcePseudoMetric
@[instance_reducible]
def sourceCharts : ChartedSpace ThinPartFermi.Plane Space := ThinPartRealModel.chartedSpace Space
attribute [local instance] sourceCharts
@[instance_reducible]
def sourceManifold : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
attribute [local instance] sourceManifold
local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "H0" => ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "mu0" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
local notation "VAL" => ThinPartSourceH1.value G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "GRAD" => ThinPartSourceH1.gradient G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A

/-- The full graph element is constructed before proving its parameter linearity. -/
def element (K : ℝ) (x : Fin 3 → ℝ) : letI := gR; Fin 3 → H0 := by
  letI := gR
  exact fun i => T3AxialBaseline.liftSmooth G A (correctorValue K x i)
    (correctorValue_smooth K x i)

theorem element_add (K : ℝ) (x y : Fin 3 → ℝ) : letI := gR;
    element G A K (x+y) = element G A K x+element G A K y := by
  letI := gR
  funext i
  apply Subtype.ext
  change VAL (element G A K (x+y) i) = VAL (element G A K x i)+VAL (element G A K y i)
  apply Lp.ext
  filter_upwards [T3AxialBaseline.liftSmooth_ae G A _ (correctorValue_smooth K (x+y) i),
    T3AxialBaseline.liftSmooth_ae G A _ (correctorValue_smooth K x i),
    T3AxialBaseline.liftSmooth_ae G A _ (correctorValue_smooth K y i),
    Lp.coeFn_add (VAL (element G A K x i)) (VAL (element G A K y i))] with p hxy hx hy ha
  change VAL (element G A K (x+y) i) p =
    (VAL (element G A K x i)+VAL (element G A K y i)) p
  rw [show VAL (element G A K (x+y) i) p=correctorValue K (x+y) i p from hxy,ha]
  change correctorValue K (x+y) i p = VAL (element G A K x i) p+VAL (element G A K y i) p
  rw [show VAL (element G A K x i) p=correctorValue K x i p from hx,
    show VAL (element G A K y i) p=correctorValue K y i p from hy,correctorValue_add]

theorem element_smul (K r : ℝ) (x : Fin 3 → ℝ) : letI := gR;
    element G A K (r • x) = r • element G A K x := by
  letI := gR
  funext i
  apply Subtype.ext
  change VAL (element G A K (r • x) i) = r • VAL (element G A K x i)
  apply Lp.ext
  filter_upwards [T3AxialBaseline.liftSmooth_ae G A _ (correctorValue_smooth K (r • x) i),
    T3AxialBaseline.liftSmooth_ae G A _ (correctorValue_smooth K x i),
    Lp.coeFn_smul r (VAL (element G A K x i))] with p hr hx ha
  change VAL (element G A K (r • x) i) p = (r • VAL (element G A K x i)) p
  rw [show VAL (element G A K (r • x) i) p=correctorValue K (r • x) i p from hr,ha]
  change correctorValue K (r • x) i p = r*VAL (element G A K x i) p
  rw [show VAL (element G A K x i) p=correctorValue K x i p from hx,correctorValue_smul]

/-- An actual real-linear map into the full compact-test H1 graph. -/
def corrector (K : ℝ) : letI := gR; (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → H0) := by
  letI := gR
  exact {toFun := element G A K,map_add' := element_add G A K,map_smul' := element_smul G A K}

/-- vt input changes coordinates exactly once. -/
def correctorVT (K : ℝ) : letI := gR; (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → H0) := by
  letI := gR
  exact (corrector G A K).comp DT

/-- Literal source substitution K=2W;physical WP/source-mass matching is still separate. -/
def correctorW (W : ℝ) : letI := gR; (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → H0) :=
  corrector G A (2*W)

theorem corrector_ae (K : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) : letI := gR;
    ∀ᵐ p ∂mu0,VAL (corrector G A K x i) p = correctorValue K x i p := by
  letI := gR
  exact T3AxialBaseline.liftSmooth_ae G A _ (correctorValue_smooth K x i)

theorem corrector_weak (K : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) : letI := gR;
    ThinPartSourceH1.IsWeakGradient G.group G.disjoint G.projection G.quotient
      (VAL (corrector G A K x i)) (GRAD (corrector G A K x i)) := by
  letI := gR
  exact T3AxialBaseline.liftSmooth_weak G A _ (correctorValue_smooth K x i)

theorem corrector_gradient (K : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) : letI := gR;
    ∀ᵐ p ∂mu0,GRAD (corrector G A K x i) p =
      ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient (correctorValue K x i) p := by
  letI := gR
  exact T3AxialBaseline.liftSmooth_gradient G A _ (correctorValue_smooth K x i)

theorem correctorVT_ae (K : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) : letI := gR;
    ∀ᵐ p ∂mu0,VAL (correctorVT G A K x i) p =
      -(∑ v : Fin 3,(dt v*x v)*chiS v i p)/Real.sqrt (2*K) := by
  letI := gR
  exact corrector_ae G A K (DT x) i

theorem correctorVT_DT (K : ℝ) (x : Fin 3 → ℝ) : letI := gR;
    correctorVT G A K (DT x) = corrector G A K x := by
  letI := gR
  change corrector G A K (DT (DT x)) = _
  rw [DT_involution]

theorem correctorW_ae (W : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) : letI := gR;
    ∀ᵐ p ∂mu0,VAL (correctorW G A W x i) p =
      -(∑ v : Fin 3,x v*chiS v i p)/Real.sqrt (2*(2*W)) := by
  letI := gR
  exact corrector_ae G A (2*W) x i

include A in
theorem mass_integrable (K : ℝ) (x : Fin 3 → ℝ) (i : Fin 3)
    (f : Space → ℝ) (hf : ContMDiff Ir IR ∞ f) : letI := gR;
    Integrable (fun p => correctorValue K x i p*f p) mu0 := by
  letI := gR
  exact T3AxialBaseline.liftSmooth_mass_integrable G A _ f (correctorValue_smooth K x i) hf

theorem mass (K : ℝ) (x : Fin 3 → ℝ) (i : Fin 3)
    (f : Space → ℝ) (hf : ContMDiff Ir IR ∞ f) : letI := gR;
    (∫ p,VAL (corrector G A K x i) p*VAL (T3AxialBaseline.liftSmooth G A f hf) p ∂mu0) =
      ∫ p,correctorValue K x i p*f p ∂mu0 := by
  letI := gR
  exact T3AxialBaseline.liftSmooth_mass G A _ f (correctorValue_smooth K x i) hf

include A in
theorem dirichlet_integrable (K : ℝ) (x : Fin 3 → ℝ) (i : Fin 3)
    (f : Space → ℝ) (hf : ContMDiff Ir IR ∞ f) : letI := gR;
    Integrable (fun p => @inner ℝ (TangentSpace P p) _
      (ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient (correctorValue K x i) p)
      (ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient f p)) mu0 := by
  letI := gR
  exact T3AxialBaseline.liftSmooth_dirichlet_integrable G A _ f (correctorValue_smooth K x i) hf

theorem dirichlet (K : ℝ) (x : Fin 3 → ℝ) (i : Fin 3)
    (f : Space → ℝ) (hf : ContMDiff Ir IR ∞ f) : letI := gR;
    ThinPartSourceOperator.dirichlet G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A (corrector G A K x i) (T3AxialBaseline.liftSmooth G A f hf) =
      ∫ p,@inner ℝ (TangentSpace P p) _
        (ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient (correctorValue K x i) p)
        (ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient f p) ∂mu0 := by
  letI := gR
  exact T3AxialBaseline.liftSmooth_dirichlet G A _ f (correctorValue_smooth K x i) hf
end Source
end Bolza.T3Corrector

run_cmd do
  for n in [
      ``Bolza.T3Corrector.cD,
      ``Bolza.T3Corrector.cT,
      ``Bolza.T3Corrector.t0,
      ``Bolza.T3Corrector.t2p,
      ``Bolza.T3Corrector.dt,
      ``Bolza.T3Corrector.DT,
      ``Bolza.T3Corrector.DT_involution,
      ``Bolza.T3Corrector.chiS,
      ``Bolza.T3Corrector.chiS_matrix,
      ``Bolza.T3Corrector.correctorValue,
      ``Bolza.T3Corrector.correctorValue_add,
      ``Bolza.T3Corrector.correctorValue_smul,
      ``Bolza.T3Corrector.chiS_smooth,
      ``Bolza.T3Corrector.correctorValue_smooth,
      ``Bolza.T3Corrector.sourcePseudoMetric,
      ``Bolza.T3Corrector.sourceCharts,
      ``Bolza.T3Corrector.sourceManifold,
      ``Bolza.T3Corrector.element,
      ``Bolza.T3Corrector.element_add,
      ``Bolza.T3Corrector.element_smul,
      ``Bolza.T3Corrector.corrector,
      ``Bolza.T3Corrector.correctorVT,
      ``Bolza.T3Corrector.correctorW,
      ``Bolza.T3Corrector.corrector_ae,
      ``Bolza.T3Corrector.corrector_weak,
      ``Bolza.T3Corrector.corrector_gradient,
      ``Bolza.T3Corrector.correctorVT_ae,
      ``Bolza.T3Corrector.correctorVT_DT,
      ``Bolza.T3Corrector.correctorW_ae,
      ``Bolza.T3Corrector.mass_integrable,
      ``Bolza.T3Corrector.mass,
      ``Bolza.T3Corrector.dirichlet_integrable,
      ``Bolza.T3Corrector.dirichlet] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print Bolza.T3Corrector.cD
#print axioms Bolza.T3Corrector.cD
#print Bolza.T3Corrector.cT
#print axioms Bolza.T3Corrector.cT
#print Bolza.T3Corrector.t0
#print axioms Bolza.T3Corrector.t0
#print Bolza.T3Corrector.t2p
#print axioms Bolza.T3Corrector.t2p
#print Bolza.T3Corrector.dt
#print axioms Bolza.T3Corrector.dt
#print Bolza.T3Corrector.DT
#print axioms Bolza.T3Corrector.DT
#print Bolza.T3Corrector.DT_involution
#print axioms Bolza.T3Corrector.DT_involution
#print Bolza.T3Corrector.chiS
#print axioms Bolza.T3Corrector.chiS
#print Bolza.T3Corrector.chiS_matrix
#print axioms Bolza.T3Corrector.chiS_matrix
#print Bolza.T3Corrector.correctorValue
#print axioms Bolza.T3Corrector.correctorValue
#print Bolza.T3Corrector.correctorValue_add
#print axioms Bolza.T3Corrector.correctorValue_add
#print Bolza.T3Corrector.correctorValue_smul
#print axioms Bolza.T3Corrector.correctorValue_smul
#print Bolza.T3Corrector.chiS_smooth
#print axioms Bolza.T3Corrector.chiS_smooth
#print Bolza.T3Corrector.correctorValue_smooth
#print axioms Bolza.T3Corrector.correctorValue_smooth
#print Bolza.T3Corrector.sourcePseudoMetric
#print axioms Bolza.T3Corrector.sourcePseudoMetric
#print Bolza.T3Corrector.sourceCharts
#print axioms Bolza.T3Corrector.sourceCharts
#print Bolza.T3Corrector.sourceManifold
#print axioms Bolza.T3Corrector.sourceManifold
#print Bolza.T3Corrector.element
#print axioms Bolza.T3Corrector.element
#print Bolza.T3Corrector.element_add
#print axioms Bolza.T3Corrector.element_add
#print Bolza.T3Corrector.element_smul
#print axioms Bolza.T3Corrector.element_smul
#print Bolza.T3Corrector.corrector
#print axioms Bolza.T3Corrector.corrector
#print Bolza.T3Corrector.correctorVT
#print axioms Bolza.T3Corrector.correctorVT
#print Bolza.T3Corrector.correctorW
#print axioms Bolza.T3Corrector.correctorW
#print Bolza.T3Corrector.corrector_ae
#print axioms Bolza.T3Corrector.corrector_ae
#print Bolza.T3Corrector.corrector_weak
#print axioms Bolza.T3Corrector.corrector_weak
#print Bolza.T3Corrector.corrector_gradient
#print axioms Bolza.T3Corrector.corrector_gradient
#print Bolza.T3Corrector.correctorVT_ae
#print axioms Bolza.T3Corrector.correctorVT_ae
#print Bolza.T3Corrector.correctorVT_DT
#print axioms Bolza.T3Corrector.correctorVT_DT
#print Bolza.T3Corrector.correctorW_ae
#print axioms Bolza.T3Corrector.correctorW_ae
#print Bolza.T3Corrector.mass_integrable
#print axioms Bolza.T3Corrector.mass_integrable
#print Bolza.T3Corrector.mass
#print axioms Bolza.T3Corrector.mass
#print Bolza.T3Corrector.dirichlet_integrable
#print axioms Bolza.T3Corrector.dirichlet_integrable
#print Bolza.T3Corrector.dirichlet
#print axioms Bolza.T3Corrector.dirichlet
