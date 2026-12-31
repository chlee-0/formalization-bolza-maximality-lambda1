/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.T3AxialBaseline
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
namespace Bolza.T3MultipletBaseline
open Complex Set Topology Filter Bundle MeasureTheory
open scoped ContDiff Manifold UpperHalfPlane ENNReal
open GluedCurve CurveAtlas WPNativeBolzaEvaluation
local notation "Ir" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)

-- Literal T03 binary64 dyadics and unshifted invariant exponents.
def doubletCoef1 : Fin 14 → ℝ := ![-4067276345041727/9007199254740992,7316504283290613/18014398509481984,2782254877365633/9007199254740992,-3111787006916225/288230376151711744,2812867101639833/18014398509481984,323453928808413/4503599627370496,4785603177898185/36028797018963968,-1520505914306395/288230376151711744,-8039379830865189/18446744073709551616,-677342712930497/4503599627370496,673469503212303/2251799813685248,-7542525351733493/18014398509481984,-7082000086468273/36028797018963968,312171967844155/2251799813685248]
def doubletCoef2 : Fin 14 → ℝ := ![-4515929796349887/9007199254740992,2625389221734151/4503599627370496,7266184398879293/18014398509481984,6448937212527517/144115188075855872,7404750141401573/72057594037927936,6525890280001675/144115188075855872,2263434158988957/18014398509481984,5138618841940333/36028797018963968,2648464513281971/18014398509481984,-4832691190945263/72057594037927936,4496236765542441/18014398509481984,-6778773428530611/18014398509481984,-3709594996101783/36028797018963968,8438111125249581/72057594037927936]
def doubletA : Fin 14 → ℕ := ![0,0,0,0,0,0,1,1,1,1,2,2,3,3]
def doubletB : Fin 14 → ℕ := ![0,0,1,1,2,2,0,0,1,1,0,0,0,0]
def doubletC : Fin 14 → ℕ := ![0,1,0,1,0,1,0,1,0,1,0,1,0,1]
def tripletCoef : Fin 24 → ℝ := ![-1840829070926393/2251799813685248,3052648677166197/18014398509481984,-576126248438503/4503599627370496,2484250651807435/4503599627370496,-8032113246986035/36028797018963968,1948870117563115/9007199254740992,-3386272144910629/9007199254740992,619071002474723/9007199254740992,-8021861813097503/18014398509481984,5809671929245153/144115188075855872,-1597775204833295/9007199254740992,7664707354638441/36028797018963968,6615878758385/35184372088832,-6485753044881821/72057594037927936,491490820624555/2251799813685248,-3533672616534259/9007199254740992,6367393192617857/36028797018963968,121326640920567/1125899906842624,1681380343609059/9007199254740992,-636117517348249/2251799813685248,-5558102675082715/36028797018963968,4845660594135435/36028797018963968,3614489141150491/18014398509481984,-860128596401511/4503599627370496]
def tripletA : Fin 24 → ℕ := ![0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2]
def tripletB : Fin 24 → ℕ := ![0,0,0,0,1,1,1,1,0,0,0,0,1,1,1,1,0,0,0,0,1,1,1,1]
def tripletC : Fin 24 → ℕ := ![0,0,1,1,0,0,1,1,0,0,1,1,0,0,1,1,0,0,1,1,0,0,1,1]
def tripletD : Fin 24 → ℕ := ![0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1]

/-- Unshifted sigma4 in the literal source X,Y,Z order; coordinates themselves
are the actual marked curve coordinates stored as Z,X,Y. -/
def sigma4 (p : Space) : ℝ :=
  SphereGeneratorAction.coordinates p 1 ^ 4 +
  SphereGeneratorAction.coordinates p 2 ^ 4 + SphereGeneratorAction.coordinates p 0 ^ 4

def sigma6 (p : Space) : ℝ :=
  SphereGeneratorAction.coordinates p 1 ^ 2 *
  SphereGeneratorAction.coordinates p 2 ^ 2 * SphereGeneratorAction.coordinates p 0 ^ 2

/-- Product of the three individual nonnegative branch factors, without a
shifted invariant or an additional square-root branch choice. -/
def beta (p : Space) : ℝ :=
  EquivariantRegularity.branchFactor 1 p * EquivariantRegularity.branchFactor 2 p *
    EquivariantRegularity.branchFactor 0 p

def invariantRow (j : Fin 14) (p : Space) : ℝ :=
  sigma4 p ^ doubletA j * sigma6 p ^ doubletB j * beta p ^ doubletC j

def envelope (n : Fin 2) (p : Space) : ℝ :=
  ∑ j : Fin 14,(if n = 0 then doubletCoef1 j else doubletCoef2 j) * invariantRow j p

/-- The exact two source generators n=1,2,not the shifted envelope family. -/
def doubletGenerator (n : Fin 2) (i : Fin 2) (p : Space) : ℝ :=
  if i = 0 then SphereGeneratorAction.coordinates p 1 ^ (2*(n.val+1)) -
    SphereGeneratorAction.coordinates p 2 ^ (2*(n.val+1))
  else (2 * SphereGeneratorAction.coordinates p 0 ^ (2*(n.val+1)) -
    SphereGeneratorAction.coordinates p 1 ^ (2*(n.val+1)) -
    SphereGeneratorAction.coordinates p 2 ^ (2*(n.val+1))) / Real.sqrt 3

def doubletRaw (p : Space) (i : Fin 2) : ℝ :=
  ∑ n : Fin 2,doubletGenerator n i p * envelope n p

/-- Raw even-power T04 row, including XY outside the axial powers. -/
def tripletRow (j : Fin 24) (r t u : Fin 3) (p : Space) : ℝ :=
  (SphereGeneratorAction.coordinates p r * SphereGeneratorAction.coordinates p t) *
  SphereGeneratorAction.coordinates p u ^ (2*tripletA j) *
  ((SphereGeneratorAction.coordinates p r * SphereGeneratorAction.coordinates p t)^2) ^
    tripletB j * EquivariantRegularity.branchFactor u p ^ tripletC j *
  (EquivariantRegularity.branchFactor r p * EquivariantRegularity.branchFactor t p) ^ tripletD j

def tripletAxial (r t u : Fin 3) (p : Space) : ℝ :=
  ∑ j : Fin 24,tripletCoef j * tripletRow j r t u p

/-- Literal source order XY*h_Z,YZ*h_X,ZX*h_Y. -/
def tripletRaw (p : Space) : Octahedral.Triple :=
  ![tripletAxial 1 2 0 p,tripletAxial 2 0 1 p,tripletAxial 0 1 2 p]

/-- Raw doublet followed by raw triplet; Region II scales these raw values. -/
def rawValue (i : Fin 5) (p : Space) : ℝ :=
  ![doubletRaw p 0,doubletRaw p 1,tripletRaw p 0,tripletRaw p 1,tripletRaw p 2] i

theorem raw_order (p : Space) :
    (fun i => rawValue i p) =
      ![doubletRaw p 0,doubletRaw p 1,tripletRaw p 0,tripletRaw p 1,tripletRaw p 2] := rfl

theorem sigma4_smooth : ContMDiff Ir IR ∞ sigma4 := by
  exact ((((VectorTrial.coordinates_analytic 1).pow 4).add
    ((VectorTrial.coordinates_analytic 2).pow 4)).add
    ((VectorTrial.coordinates_analytic 0).pow 4)).of_le (by simp)

theorem sigma6_smooth : ContMDiff Ir IR ∞ sigma6 := by
  exact ((((VectorTrial.coordinates_analytic 1).pow 2).mul
    ((VectorTrial.coordinates_analytic 2).pow 2)).mul
    ((VectorTrial.coordinates_analytic 0).pow 2)).of_le (by simp)

theorem beta_smooth : ContMDiff Ir IR ∞ beta := by
  exact (((EquivariantRegularity.branchFactor_analytic 1).mul
    (EquivariantRegularity.branchFactor_analytic 2)).mul
    (EquivariantRegularity.branchFactor_analytic 0)).of_le (by simp)

theorem invariantRow_smooth (j : Fin 14) : ContMDiff Ir IR ∞ (invariantRow j) := by
  exact ((sigma4_smooth.pow _).mul (sigma6_smooth.pow _)).mul (beta_smooth.pow _)

theorem envelope_smooth (n : Fin 2) : ContMDiff Ir IR ∞ (envelope n) := by
  exact ContMDiff.sum (fun j _ => contMDiff_const.mul (invariantRow_smooth j))

theorem doubletGenerator_smooth (n : Fin 2) (i : Fin 2) :
    ContMDiff Ir IR ∞ (doubletGenerator n i) := by
  have h (j : Fin 3) : ContMDiff Ir IR ∞ (fun p =>
      SphereGeneratorAction.coordinates p j ^ (2*(n.val+1))) :=
    ((VectorTrial.coordinates_analytic j).pow _).of_le (by simp)
  change ContMDiff Ir IR ∞ (fun p => doubletGenerator n i p)
  by_cases hi : i = 0
  · simpa only [doubletGenerator,if_pos hi] using (h 1).sub (h 2)
  · simpa only [doubletGenerator,if_neg hi,Pi.mul_apply] using
      ((((contMDiff_const : ContMDiff Ir IR ∞ (fun _ : Space => (2 : ℝ))).mul
        (h 0)).sub (h 1)).sub (h 2)).div_const (Real.sqrt 3)

theorem doublet_smooth (i : Fin 2) : ContMDiff Ir IR ∞ (fun p => doubletRaw p i) := by
  exact ContMDiff.sum (fun n _ => (doubletGenerator_smooth n i).mul (envelope_smooth n))

theorem tripletRow_smooth (j : Fin 24) (r t u : Fin 3) :
    ContMDiff Ir IR ∞ (tripletRow j r t u) := by
  have h (n : Fin 3) : ContMDiff Ir IR ∞ (fun p => SphereGeneratorAction.coordinates p n) :=
    (VectorTrial.coordinates_analytic n).of_le (by simp)
  have b (n : Fin 3) : ContMDiff Ir IR ∞ (EquivariantRegularity.branchFactor n) :=
    (EquivariantRegularity.branchFactor_analytic n).of_le (by simp)
  exact (((((h r).mul (h t)).mul ((h u).pow _)).mul
    ((((h r).mul (h t)).pow 2).pow _)).mul ((b u).pow _)).mul
    (((b r).mul (b t)).pow _)

theorem tripletAxial_smooth (r t u : Fin 3) : ContMDiff Ir IR ∞ (tripletAxial r t u) := by
  exact ContMDiff.sum (fun j _ => contMDiff_const.mul (tripletRow_smooth j r t u))

theorem triplet_smooth (i : Fin 3) : ContMDiff Ir IR ∞ (fun p => tripletRaw p i) := by
  fin_cases i
  · exact tripletAxial_smooth 1 2 0
  · exact tripletAxial_smooth 2 0 1
  · exact tripletAxial_smooth 0 1 2

theorem raw_smooth (i : Fin 5) : ContMDiff Ir IR ∞ (rawValue i) := by
  fin_cases i
  · exact doublet_smooth 0
  · exact doublet_smooth 1
  · exact triplet_smooth 0
  · exact triplet_smooth 1
  · exact triplet_smooth 2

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

/-- Constructed raw full-H1 elements for all five literal T03/T04 components. -/
def trial (i : Fin 5) : letI := gR; H0 := by
  letI := gR
  exact T3AxialBaseline.liftSmooth G A (rawValue i) (raw_smooth i)

theorem trial_ae (i : Fin 5) : letI := gR;
    ∀ᵐ p ∂mu0,VAL (trial G A i) p = rawValue i p := by
  letI := gR
  exact T3AxialBaseline.liftSmooth_ae G A _ (raw_smooth i)

theorem trial_weak (i : Fin 5) : letI := gR;
    ThinPartSourceH1.IsWeakGradient G.group G.disjoint G.projection G.quotient
      (VAL (trial G A i)) (GRAD (trial G A i)) := by
  letI := gR
  exact T3AxialBaseline.liftSmooth_weak G A _ (raw_smooth i)

theorem trial_gradient (i : Fin 5) : letI := gR;
    ∀ᵐ p ∂mu0,GRAD (trial G A i) p =
      ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient (rawValue i) p := by
  letI := gR
  exact T3AxialBaseline.liftSmooth_gradient G A _ (raw_smooth i)

include A in
theorem mass_integrable (i j : Fin 5) : letI := gR;
    Integrable (fun p => rawValue i p * rawValue j p) mu0 := by
  letI := gR
  exact T3AxialBaseline.liftSmooth_mass_integrable G A _ _ (raw_smooth i) (raw_smooth j)

theorem mass (i j : Fin 5) : letI := gR;
    (∫ p,VAL (trial G A i) p * VAL (trial G A j) p ∂mu0) =
      ∫ p,rawValue i p * rawValue j p ∂mu0 := by
  letI := gR
  exact T3AxialBaseline.liftSmooth_mass G A _ _ (raw_smooth i) (raw_smooth j)

include A in
theorem dirichlet_integrable (i j : Fin 5) : letI := gR;
    Integrable (fun p => @inner ℝ (TangentSpace P p) _
      (ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient (rawValue i) p)
      (ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient (rawValue j) p)) mu0 := by
  letI := gR
  exact T3AxialBaseline.liftSmooth_dirichlet_integrable G A _ _ (raw_smooth i) (raw_smooth j)

theorem dirichlet (i j : Fin 5) : letI := gR;
    ThinPartSourceOperator.dirichlet G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A (trial G A i) (trial G A j) =
      ∫ p,@inner ℝ (TangentSpace P p) _
        (ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient (rawValue i) p)
        (ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient (rawValue j) p) ∂mu0 := by
  letI := gR
  exact T3AxialBaseline.liftSmooth_dirichlet G A _ _ (raw_smooth i) (raw_smooth j)
end Source
end Bolza.T3MultipletBaseline

run_cmd do
  for n in [
      ``Bolza.T3MultipletBaseline.doubletCoef1,
      ``Bolza.T3MultipletBaseline.doubletCoef2,
      ``Bolza.T3MultipletBaseline.doubletA,
      ``Bolza.T3MultipletBaseline.doubletB,
      ``Bolza.T3MultipletBaseline.doubletC,
      ``Bolza.T3MultipletBaseline.tripletCoef,
      ``Bolza.T3MultipletBaseline.tripletA,
      ``Bolza.T3MultipletBaseline.tripletB,
      ``Bolza.T3MultipletBaseline.tripletC,
      ``Bolza.T3MultipletBaseline.tripletD,
      ``Bolza.T3MultipletBaseline.sigma4,
      ``Bolza.T3MultipletBaseline.sigma6,
      ``Bolza.T3MultipletBaseline.beta,
      ``Bolza.T3MultipletBaseline.invariantRow,
      ``Bolza.T3MultipletBaseline.envelope,
      ``Bolza.T3MultipletBaseline.doubletGenerator,
      ``Bolza.T3MultipletBaseline.doubletRaw,
      ``Bolza.T3MultipletBaseline.tripletRow,
      ``Bolza.T3MultipletBaseline.tripletAxial,
      ``Bolza.T3MultipletBaseline.tripletRaw,
      ``Bolza.T3MultipletBaseline.rawValue,
      ``Bolza.T3MultipletBaseline.raw_order,
      ``Bolza.T3MultipletBaseline.sigma4_smooth,
      ``Bolza.T3MultipletBaseline.sigma6_smooth,
      ``Bolza.T3MultipletBaseline.beta_smooth,
      ``Bolza.T3MultipletBaseline.invariantRow_smooth,
      ``Bolza.T3MultipletBaseline.envelope_smooth,
      ``Bolza.T3MultipletBaseline.doubletGenerator_smooth,
      ``Bolza.T3MultipletBaseline.doublet_smooth,
      ``Bolza.T3MultipletBaseline.tripletRow_smooth,
      ``Bolza.T3MultipletBaseline.tripletAxial_smooth,
      ``Bolza.T3MultipletBaseline.triplet_smooth,
      ``Bolza.T3MultipletBaseline.raw_smooth,
      ``Bolza.T3MultipletBaseline.sourcePseudoMetric,
      ``Bolza.T3MultipletBaseline.sourceCharts,
      ``Bolza.T3MultipletBaseline.sourceManifold,
      ``Bolza.T3MultipletBaseline.trial,
      ``Bolza.T3MultipletBaseline.trial_ae,
      ``Bolza.T3MultipletBaseline.trial_weak,
      ``Bolza.T3MultipletBaseline.trial_gradient,
      ``Bolza.T3MultipletBaseline.mass_integrable,
      ``Bolza.T3MultipletBaseline.mass,
      ``Bolza.T3MultipletBaseline.dirichlet_integrable,
      ``Bolza.T3MultipletBaseline.dirichlet] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print Bolza.T3MultipletBaseline.doubletCoef1
#print axioms Bolza.T3MultipletBaseline.doubletCoef1
#print Bolza.T3MultipletBaseline.doubletCoef2
#print axioms Bolza.T3MultipletBaseline.doubletCoef2
#print Bolza.T3MultipletBaseline.doubletA
#print axioms Bolza.T3MultipletBaseline.doubletA
#print Bolza.T3MultipletBaseline.doubletB
#print axioms Bolza.T3MultipletBaseline.doubletB
#print Bolza.T3MultipletBaseline.doubletC
#print axioms Bolza.T3MultipletBaseline.doubletC
#print Bolza.T3MultipletBaseline.tripletCoef
#print axioms Bolza.T3MultipletBaseline.tripletCoef
#print Bolza.T3MultipletBaseline.tripletA
#print axioms Bolza.T3MultipletBaseline.tripletA
#print Bolza.T3MultipletBaseline.tripletB
#print axioms Bolza.T3MultipletBaseline.tripletB
#print Bolza.T3MultipletBaseline.tripletC
#print axioms Bolza.T3MultipletBaseline.tripletC
#print Bolza.T3MultipletBaseline.tripletD
#print axioms Bolza.T3MultipletBaseline.tripletD
#print Bolza.T3MultipletBaseline.sigma4
#print axioms Bolza.T3MultipletBaseline.sigma4
#print Bolza.T3MultipletBaseline.sigma6
#print axioms Bolza.T3MultipletBaseline.sigma6
#print Bolza.T3MultipletBaseline.beta
#print axioms Bolza.T3MultipletBaseline.beta
#print Bolza.T3MultipletBaseline.invariantRow
#print axioms Bolza.T3MultipletBaseline.invariantRow
#print Bolza.T3MultipletBaseline.envelope
#print axioms Bolza.T3MultipletBaseline.envelope
#print Bolza.T3MultipletBaseline.doubletGenerator
#print axioms Bolza.T3MultipletBaseline.doubletGenerator
#print Bolza.T3MultipletBaseline.doubletRaw
#print axioms Bolza.T3MultipletBaseline.doubletRaw
#print Bolza.T3MultipletBaseline.tripletRow
#print axioms Bolza.T3MultipletBaseline.tripletRow
#print Bolza.T3MultipletBaseline.tripletAxial
#print axioms Bolza.T3MultipletBaseline.tripletAxial
#print Bolza.T3MultipletBaseline.tripletRaw
#print axioms Bolza.T3MultipletBaseline.tripletRaw
#print Bolza.T3MultipletBaseline.rawValue
#print axioms Bolza.T3MultipletBaseline.rawValue
#print Bolza.T3MultipletBaseline.raw_order
#print axioms Bolza.T3MultipletBaseline.raw_order
#print Bolza.T3MultipletBaseline.sigma4_smooth
#print axioms Bolza.T3MultipletBaseline.sigma4_smooth
#print Bolza.T3MultipletBaseline.sigma6_smooth
#print axioms Bolza.T3MultipletBaseline.sigma6_smooth
#print Bolza.T3MultipletBaseline.beta_smooth
#print axioms Bolza.T3MultipletBaseline.beta_smooth
#print Bolza.T3MultipletBaseline.invariantRow_smooth
#print axioms Bolza.T3MultipletBaseline.invariantRow_smooth
#print Bolza.T3MultipletBaseline.envelope_smooth
#print axioms Bolza.T3MultipletBaseline.envelope_smooth
#print Bolza.T3MultipletBaseline.doubletGenerator_smooth
#print axioms Bolza.T3MultipletBaseline.doubletGenerator_smooth
#print Bolza.T3MultipletBaseline.doublet_smooth
#print axioms Bolza.T3MultipletBaseline.doublet_smooth
#print Bolza.T3MultipletBaseline.tripletRow_smooth
#print axioms Bolza.T3MultipletBaseline.tripletRow_smooth
#print Bolza.T3MultipletBaseline.tripletAxial_smooth
#print axioms Bolza.T3MultipletBaseline.tripletAxial_smooth
#print Bolza.T3MultipletBaseline.triplet_smooth
#print axioms Bolza.T3MultipletBaseline.triplet_smooth
#print Bolza.T3MultipletBaseline.raw_smooth
#print axioms Bolza.T3MultipletBaseline.raw_smooth
#print Bolza.T3MultipletBaseline.sourcePseudoMetric
#print axioms Bolza.T3MultipletBaseline.sourcePseudoMetric
#print Bolza.T3MultipletBaseline.sourceCharts
#print axioms Bolza.T3MultipletBaseline.sourceCharts
#print Bolza.T3MultipletBaseline.sourceManifold
#print axioms Bolza.T3MultipletBaseline.sourceManifold
#print Bolza.T3MultipletBaseline.trial
#print axioms Bolza.T3MultipletBaseline.trial
#print Bolza.T3MultipletBaseline.trial_ae
#print axioms Bolza.T3MultipletBaseline.trial_ae
#print Bolza.T3MultipletBaseline.trial_weak
#print axioms Bolza.T3MultipletBaseline.trial_weak
#print Bolza.T3MultipletBaseline.trial_gradient
#print axioms Bolza.T3MultipletBaseline.trial_gradient
#print Bolza.T3MultipletBaseline.mass_integrable
#print axioms Bolza.T3MultipletBaseline.mass_integrable
#print Bolza.T3MultipletBaseline.mass
#print axioms Bolza.T3MultipletBaseline.mass
#print Bolza.T3MultipletBaseline.dirichlet_integrable
#print axioms Bolza.T3MultipletBaseline.dirichlet_integrable
#print Bolza.T3MultipletBaseline.dirichlet
#print axioms Bolza.T3MultipletBaseline.dirichlet
