/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CycleSource
public import Bolza.GlobalNegation
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section
noncomputable section
namespace Bolza.GeneratorTransport
open Complex Topology MeasureTheory
open scoped ContDiff ComplexConjugate ENNReal
open GluedCurve CurveAtlas QuadraticDifferential
open GlobalReciprocal (parameterVelocity)

/-- The analytic parameter has a genuine local inverse, including branch origins. -/
theorem coordinate_parameter_id (k : Kind) (w : ℂ) (hw : w ∈ parameters k) :
    coordinate k (parameter k w) = w := by
  have h := congrArg Subtype.val ((localHomeo k).apply_symm_apply ⟨w, hw⟩)
  rw [local_coordinate, local_parameter] at h
  exact h

/-- The actual inverse-coordinate chain rule proves immersion of every parameter. -/
theorem parameterVelocity_ne_zero (k : Kind) (w : ℂ) (hw : w ∈ parameters k) :
    parameterVelocity k w 1 ≠ 0 := by
  have hx := ((analytic_X k w hw).differentiableAt (by simp)).hasDerivAt
  have hy := ((analytic_Y k w hw).differentiableAt (by simp)).hasDerivAt
  have hp : HasDerivAt (parameter k) (parameterVelocity k w 1) w := by
    simpa [parameterVelocity, X, Y] using hx.prodMk hy
  have hc := analytic_coordinate k ((localHomeo k).symm ⟨w, hw⟩).val
    ((localHomeo k).symm ⟨w, hw⟩).property
  rw [local_parameter] at hc
  have h := ((hc.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt w hp
  have he : (fun z => coordinate k (parameter k z)) =ᶠ[𝓝 w] (fun z => z) := by
    filter_upwards [((chart false k).open_target.mem_nhds (by rwa [chart_target]))] with z hz
    exact coordinate_parameter_id k z (by rwa [chart_target] at hz)
  have hi := h.unique ((hasDerivAt_id w).congr_of_eventuallyEq he)
  intro hz
  rw [hz, map_zero] at hi
  exact zero_ne_one hi

theorem reciprocal_derivative_ne_zero (i : Bool) (k l : Kind) (w : ℂ)
    (hw : w ∈ GlobalReciprocal.coordinateDomain i k l) :
    deriv (GlobalReciprocal.coordinateMap i k l) w ≠ 0 := by
  have h := GlobalReciprocal.coordinate_derivatives i k l w hw
  intro hz
  rw [hz] at h
  have hv : parameterVelocity k w 1 = 0 := by
    apply Prod.ext
    · cases i <;> simpa [parameterVelocity, GlobalReciprocal.ambientReciprocal, GlobalReciprocal.ambientFlip]
        using (congrArg Prod.fst h).symm
    · cases i <;> simpa [parameterVelocity, GlobalReciprocal.ambientReciprocal, GlobalReciprocal.ambientFlip]
        using (congrArg Prod.snd h).symm
  exact parameterVelocity_ne_zero k w (GlobalReciprocal.coordinate_data i k l w hw).1 hv

theorem negation_derivative_ne_zero (i : Bool) (k l : Kind) (w : ℂ)
    (hw : w ∈ GlobalNegation.coordinateDomain i k l) :
    deriv (GlobalNegation.coordinateMap i k l) w ≠ 0 := by
  have h := GlobalNegation.coordinate_derivatives i k l w hw
  intro hz
  rw [hz] at h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  have hv : parameterVelocity k w 1 = 0 := by
    apply Prod.ext
    · simpa [parameterVelocity, GlobalNegation.ambient] using hx.symm
    · cases i <;> simpa [parameterVelocity, GlobalNegation.ambient, GlobalNegation.phase] using hy.symm
  exact parameterVelocity_ne_zero k w (GlobalNegation.coordinate_data i k l w hw).1 hv

theorem cycle_derivative_ne_zero (i j : Bool) (k l : Kind) (w : ℂ)
    (hw : w ∈ CycleSource.coordinateDomain i j k l) :
    deriv (CycleSource.coordinateMap i j k l) w ≠ 0 := by
  have h := CycleSource.coordinate_derivatives i j k l w hw
  intro hz
  rw [hz] at h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  have he : CycleSource.delta i j ≠ 0 := by cases i <;> cases j <;> norm_num [CycleSource.delta]
  have hx0 : (parameterVelocity k w 1).1 = 0 := by
    have hz0 : CycleSource.delta i j * (parameterVelocity k w 1).1 = 0 := by
      apply (div_eq_zero_iff.mp (show CycleSource.delta i j * (parameterVelocity k w 1).1 /
          GlobalCycle.denominator i j (X k w) ^ 2 = 0 by
        simpa [parameterVelocity, CycleSource.velocity, X] using hx.symm)).resolve_right
      exact pow_ne_zero _ hw.2.1
    exact (mul_eq_zero.mp hz0).resolve_left he
  have hy0 : (parameterVelocity k w 1).2 = 0 := by
    have hz0 : GlobalCycle.scale i j * (parameterVelocity k w 1).2 = 0 := by
      apply (div_eq_zero_iff.mp (show GlobalCycle.scale i j * (parameterVelocity k w 1).2 /
          GlobalCycle.denominator i j (X k w) ^ 3 = 0 by
        have hy' : 0 = (CycleSource.velocity i j (parameter k w) (parameterVelocity k w 1)).2 := by
          simpa only [parameterVelocity, mul_zero] using hy
        change 0 = GlobalCycle.scale i j * (parameterVelocity k w 1).2 /
            GlobalCycle.denominator i j (X k w) ^ 3 -
          3 * GlobalCycle.scale i j * Y k w * CycleSource.slopeD i j * (parameterVelocity k w 1).1 /
            GlobalCycle.denominator i j (X k w) ^ 4 at hy'
        simpa only [hx0, mul_zero, zero_div, sub_zero] using hy'.symm)).resolve_right
      exact pow_ne_zero _ hw.2.1
    exact (mul_eq_zero.mp hz0).resolve_left (CycleSource.scale_ne_zero i j)
  exact parameterVelocity_ne_zero k w (CycleSource.coordinate_data i j k l w hw).1 (Prod.ext hx0 hy0)

/-- Pullback phase: its orientation is opposite to the forward chart covector law. -/
def pullPhase (d : ℂ) : ℂ := d / (‖d‖ : ℂ)

theorem pullPhase_norm (d : ℂ) (hd : d ≠ 0) : ‖pullPhase d‖ = 1 := by
  simp only [pullPhase, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg d)]
  exact div_self (norm_ne_zero_iff.mpr hd)

theorem pullPhase_unit (d : ℂ) (hd : d ≠ 0) : normSq (pullPhase d) = 1 := by
  rw [← Complex.sq_norm, pullPhase_norm d hd]; norm_num

/-- Quadratic pullback and metric-density invariance derive normalized transport. -/
theorem normalized_transport (a b d : ℂ) (r s : ℝ) (hd : d ≠ 0) (hs : s ≠ 0)
    (hab : b * d ^ 2 = a) (hrs : r = s * ‖d‖ ^ 2) :
    (conj b / (s : ℂ)) * conj (pullPhase d) ^ 2 = conj a / (r : ℂ) := by
  have hdc : (‖d‖ : ℂ) ^ 2 = conj d * d := by
    rw [← Complex.ofReal_pow, Complex.sq_norm, normSq_eq_conj_mul_self]
  have hn : (‖d‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hd
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  rw [← hab, hrs]
  simp only [pullPhase, map_mul, map_pow, map_div₀, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_pow]
  field_simp [hs', hn, hd, show conj d ≠ 0 by simpa using hd]

/-- All source coefficients here are literal analytic coefficients at actual parameters. -/
def parameterMu (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)
    (n : Fin 3) (i : Bool) (k : Kind) (w : ℂ) (hw : w ∈ parameters k) : ℂ :=
  conj (sourceCoefficient n i k w) / (rho i k (QuadraticGram.parameterPoint i k w hw) : ℂ)

/-- The density hypotheses are explicit local isometry laws, not WP or Gram assumptions. -/
theorem reciprocal_normalized (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)
    (hpos : ∀ i k p, 0 < rho i k p) (n : Fin 3) (i : Bool) (k l : Kind) (w : ℂ)
    (hw : w ∈ GlobalReciprocal.coordinateDomain i k l)
    (ht : GlobalReciprocal.coordinateMap i k l w ∈ parameters l)
    (hr : rho i k (QuadraticGram.parameterPoint i k w (GlobalReciprocal.coordinate_data i k l w hw).1) =
      rho (!i) l (QuadraticGram.parameterPoint (!i) l (GlobalReciprocal.coordinateMap i k l w) ht) *
        ‖deriv (GlobalReciprocal.coordinateMap i k l) w‖ ^ 2) :
    parameterMu rho n (!i) l (GlobalReciprocal.coordinateMap i k l w) ht *
        conj (pullPhase (deriv (GlobalReciprocal.coordinateMap i k l) w)) ^ 2 =
      (Octahedral.charX n : ℂ) * parameterMu rho n i k w (GlobalReciprocal.coordinate_data i k l w hw).1 := by
  have h := normalized_transport _ _ _ _ _ (reciprocal_derivative_ne_zero i k l w hw)
    (ne_of_gt (hpos _ _ _)) (GlobalReciprocal.source_pullback n i k l w hw) hr
  simpa [parameterMu, map_mul, mul_div_assoc] using h

theorem negation_normalized (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)
    (hpos : ∀ i k p, 0 < rho i k p) (n : Fin 3) (i : Bool) (k l : Kind) (w : ℂ)
    (hw : w ∈ GlobalNegation.coordinateDomain i k l)
    (ht : GlobalNegation.coordinateMap i k l w ∈ parameters l)
    (hr : rho i k (QuadraticGram.parameterPoint i k w (GlobalNegation.coordinate_data i k l w hw).1) =
      rho i l (QuadraticGram.parameterPoint i l (GlobalNegation.coordinateMap i k l w) ht) *
        ‖deriv (GlobalNegation.coordinateMap i k l) w‖ ^ 2) :
    parameterMu rho n i l (GlobalNegation.coordinateMap i k l w) ht *
        conj (pullPhase (deriv (GlobalNegation.coordinateMap i k l) w)) ^ 2 =
      (Octahedral.charZ n : ℂ) * parameterMu rho n i k w (GlobalNegation.coordinate_data i k l w hw).1 := by
  have h := normalized_transport _ _ _ _ _ (negation_derivative_ne_zero i k l w hw)
    (ne_of_gt (hpos _ _ _)) (GlobalNegation.source_pullback n i k l w hw) hr
  simpa [parameterMu, map_mul, mul_div_assoc] using h

theorem cycle_normalized (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)
    (hpos : ∀ i k p, 0 < rho i k p) (n : Fin 3) (i j : Bool) (k l : Kind) (w : ℂ)
    (hw : w ∈ CycleSource.coordinateDomain i j k l)
    (ht : CycleSource.coordinateMap i j k l w ∈ parameters l)
    (hr : rho i k (QuadraticGram.parameterPoint i k w (CycleSource.coordinate_data i j k l w hw).1) =
      rho j l (QuadraticGram.parameterPoint j l (CycleSource.coordinateMap i j k l w) ht) *
        ‖deriv (CycleSource.coordinateMap i j k l) w‖ ^ 2) :
    parameterMu rho n j l (CycleSource.coordinateMap i j k l w) ht *
        conj (pullPhase (deriv (CycleSource.coordinateMap i j k l) w)) ^ 2 =
      ![-parameterMu rho 2 i k w (CycleSource.coordinate_data i j k l w hw).1,
        parameterMu rho 0 i k w (CycleSource.coordinate_data i j k l w hw).1,
        -parameterMu rho 1 i k w (CycleSource.coordinate_data i j k l w hw).1] n := by
  have h := normalized_transport _ _ _ _ _ (cycle_derivative_ne_zero i j k l w hw)
    (ne_of_gt (hpos _ _ _)) (CycleSource.source_pullback n i j k l w hw) hr
  fin_cases n <;> simpa [parameterMu, neg_div] using h

/-- Analytic chart derivatives give continuous phases on their exact open domains. -/
theorem phase_continuousOn (f : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (ha : ContDiffOn ℂ ω f U) (hn : ∀ w ∈ U, deriv f w ≠ 0) :
    ContinuousOn (fun w => pullPhase (deriv f w)) U := by
  have hd := ha.continuousOn_deriv_of_isOpen hU (by simp : (1 : ℕ∞ω) ≤ ω)
  exact hd.div (Complex.continuous_ofReal.comp_continuousOn hd.norm)
    (fun w hw => by exact_mod_cast norm_ne_zero_iff.mpr (hn w hw))

theorem reciprocal_phase_continuous (i : Bool) (k l : Kind) :
    Continuous (fun w : GlobalReciprocal.coordinateDomain i k l =>
      pullPhase (deriv (GlobalReciprocal.coordinateMap i k l) w.val)) :=
  (phase_continuousOn _ _ (GlobalReciprocal.coordinateDomain_open i k l)
    (GlobalReciprocal.coordinate_analytic i k l) (reciprocal_derivative_ne_zero i k l)).domRestrict

theorem negation_phase_continuous (i : Bool) (k l : Kind) :
    Continuous (fun w : GlobalNegation.coordinateDomain i k l =>
      pullPhase (deriv (GlobalNegation.coordinateMap i k l) w.val)) :=
  (phase_continuousOn _ _ (GlobalNegation.coordinateDomain_open i k l)
    (GlobalNegation.coordinate_analytic i k l) (negation_derivative_ne_zero i k l)).domRestrict

theorem cycle_phase_continuous (i j : Bool) (k l : Kind) :
    Continuous (fun w : CycleSource.coordinateDomain i j k l =>
      pullPhase (deriv (CycleSource.coordinateMap i j k l) w.val)) :=
  (phase_continuousOn _ _ (CycleSource.coordinateDomain_open i j k l)
    (CycleSource.coordinate_analytic i j k l) (cycle_derivative_ne_zero i j k l)).domRestrict

/-- Actual selected source coefficients on the checked Borel cover. -/
def sourceSelected (C : MeasurableFrame.Cover)
    (rho : ∀ i k, FrameRegularity.Patch i k → ℝ) (n : Fin 3) : Space → ℂ :=
  BeltramiEnergy.selected C (beltrami n rho)

theorem sourceSelected_single (C : MeasurableFrame.Cover)
    (rho : ∀ i k, FrameRegularity.Patch i k → ℝ) (n : Fin 3) :
    sourceSelected C rho n = QuadraticGram.selectedMap C rho (Pi.single n 1) := by
  funext p
  obtain ⟨j,hj⟩ := C.mem_cell p
  rw [sourceSelected, BeltramiEnergy.selected_of_mem C _ hj]
  change _ = BeltramiEnergy.selected C (QuadraticNorm.mu (Pi.single n 1) rho) p
  rw [BeltramiEnergy.selected_of_mem C _ hj]
  simp [QuadraticNorm.mu, QuadraticNorm.combination_single, beltrami]

theorem sourceSelected_memLp (C : MeasurableFrame.Cover)
    (rho : ∀ i k, FrameRegularity.Patch i k → ℝ) (hr : FrameChange.Compatible rho)
    (hcont : ∀ i k, Continuous (rho i k)) (hpos : ∀ i k p, 0 < rho i k p)
    (vol : Measure Space) [IsFiniteMeasure vol] (n : Fin 3) (q : ℝ≥0∞) :
    MemLp (sourceSelected C rho n) q vol := by
  rw [sourceSelected_single]
  exact QuadraticGram.selected_memLp_all C rho hr hcont hpos vol _ q

/-- Products cancel the Borel frame phase and can be evaluated in any actual chart. -/
theorem sourceSelected_pair_chart (C : MeasurableFrame.Cover)
    (rho : ∀ i k, FrameRegularity.Patch i k → ℝ) (hr : FrameChange.Compatible rho)
    (hpos : ∀ i k p, 0 < rho i k p) (n m : Fin 3) (i : Bool) (k : Kind)
    (p : Space) (hp : p ∈ (chart i k).source) :
    sourceSelected C rho n p * conj (sourceSelected C rho m p) =
      beltrami n rho i k ⟨p,hp⟩ * conj (beltrami m rho i k ⟨p,hp⟩) := by
  obtain ⟨j,hj⟩ := C.mem_cell p
  rw [sourceSelected, sourceSelected, BeltramiEnergy.selected_of_mem C _ hj,
    BeltramiEnergy.selected_of_mem C _ hj]
  rw [beltrami_compatible n rho hr hpos (C.side j) i (C.kind j) k p
    (C.cellLift j ⟨p,hj⟩).property hp,
    beltrami_compatible m rho hr hpos (C.side j) i (C.kind j) k p
    (C.cellLift j ⟨p,hj⟩).property hp]
  exact (FormPullback.phase_wp _ _ _ (FrameChange.phase_unit _ _ _ _ p
    (C.cellLift j ⟨p,hj⟩).property hp)).symm

/-- Nonzero, non-real source transport on genuine zero/infinity branch charts.
The local densities sixteen are consistency data, not a compatible global family. -/
theorem branch_normalized_model :
    pullPhase (deriv (GlobalReciprocal.coordinateMap false .zero .zero) 0) = -1 ∧
    pullPhase (deriv (GlobalNegation.coordinateMap false .zero .zero) 0) = I ∧
    (conj (sourceCoefficient 1 true .zero 0) / 16) *
      conj (pullPhase (deriv (GlobalReciprocal.coordinateMap false .zero .zero) 0)) ^ 2 =
      -(conj (sourceCoefficient 1 false .zero 0) / 16) ∧
    conj (sourceCoefficient 1 false .zero 0) / 16 ≠ 0 := by
  rw [GlobalReciprocal.zero_coordinate_model.2.2, (GlobalNegation.zero_coordinate_model false).2.2]
  norm_num [pullPhase, GlobalNegation.phase, QuadraticGram.source_infinity, QuadraticGram.source_origin,
    Complex.ext_iff, Complex.mul_re, Complex.mul_im]

/-- The three actual, already constructed homeomorphisms. -/
inductive Generator where
  | reciprocal | negation | cycle

def Generator.homeomorph : Generator → Space ≃ₜ Space
  | .reciprocal => GlobalReciprocal.homeomorph
  | .negation => GlobalNegation.homeomorph
  | .cycle => GlobalCycle.homeomorph

def Generator.targetSide (g : Generator) (i j : Bool) : Bool :=
  match g with | .reciprocal => !i | .negation => i | .cycle => j

def Generator.domain (g : Generator) (i j : Bool) (k l : Kind) : Set ℂ :=
  match g with
  | .reciprocal => GlobalReciprocal.coordinateDomain i k l
  | .negation => GlobalNegation.coordinateDomain i k l
  | .cycle => CycleSource.coordinateDomain i j k l

def Generator.coordinate (g : Generator) (i j : Bool) (k l : Kind) : ℂ → ℂ :=
  match g with
  | .reciprocal => GlobalReciprocal.coordinateMap i k l
  | .negation => GlobalNegation.coordinateMap i k l
  | .cycle => CycleSource.coordinateMap i j k l

def Generator.index (g : Generator) (n : Fin 3) : Fin 3 :=
  match g with | .cycle => ![2,0,1] n | _ => n

def Generator.sign (g : Generator) (n : Fin 3) : ℝ :=
  match g with | .reciprocal => Octahedral.charX n | .negation => Octahedral.charZ n | .cycle => ![-1,1,-1] n

theorem Generator.source_member (g : Generator) (i j : Bool) (k l : Kind) (w : ℂ)
    (hw : w ∈ g.domain i j k l) : w ∈ parameters k := by
  cases g
  · exact (GlobalReciprocal.coordinate_data i k l w hw).1
  · exact (GlobalNegation.coordinate_data i k l w hw).1
  · exact (CycleSource.coordinate_data i j k l w hw).1

theorem Generator.target_member (g : Generator) (i j : Bool) (k l : Kind) (w : ℂ)
    (hw : w ∈ g.domain i j k l) : g.coordinate i j k l w ∈ parameters l := by
  have h : g.coordinate i j k l w ∈ (chart (g.targetSide i j) l).target := by
    cases g
    · exact (chart (!i) l).map_source hw.2
    · exact (chart i l).map_source hw.2
    · exact (chart j l).map_source hw.2.2
  rwa [chart_target] at h

theorem Generator.source_target (g : Generator) (i j : Bool) (k l : Kind) (w : ℂ)
    (hw : w ∈ g.domain i j k l) :
    w ∈ parameters k ∧ g.coordinate i j k l w ∈ parameters l ∧
      (QuadraticGram.parameterPoint (g.targetSide i j) l (g.coordinate i j k l w)
        (g.target_member i j k l w hw)).val =
        g.homeomorph (QuadraticGram.parameterPoint i k w (g.source_member i j k l w hw)).val := by
  refine ⟨g.source_member i j k l w hw,g.target_member i j k l w hw,?_⟩
  cases g
  · exact (chart (!i) l).left_inv hw.2
  · exact (chart i l).left_inv hw.2
  · exact (chart j l).left_inv hw.2.2

/-- A valid target denominator copy/chart exists at every actual source parameter. -/
theorem Generator.cover (g : Generator) (i : Bool) (k : Kind) (w : ℂ) (hw : w ∈ parameters k) :
    ∃ j l, w ∈ g.domain i j k l := by
  cases g
  · let a : Affine := ⟨parameter k w, parameter_on_curve k w hw⟩
    obtain ⟨l,hl⟩ := affine_cover (GlobalReciprocal.affineReciprocal i a)
    refine ⟨false,l,?_,?_⟩
    · rwa [chart_target]
    · rw [chart_inverse i k w hw, GlobalReciprocal.restriction_copies, chart_source]
      exact ⟨_,hl,rfl⟩
  · let a : Affine := ⟨parameter k w, parameter_on_curve k w hw⟩
    obtain ⟨l,hl⟩ := affine_cover (GlobalNegation.affine i a)
    refine ⟨false,l,?_,?_⟩
    · rwa [chart_target]
    · rw [chart_inverse i k w hw, GlobalNegation.restriction, chart_source]
      exact ⟨_,hl,rfl⟩
  · exact CycleSource.coordinate_cover i k w hw

theorem Generator.normalized (g : Generator)
    (rho : ∀ i k, FrameRegularity.Patch i k → ℝ) (hpos : ∀ i k p, 0 < rho i k p)
    (n : Fin 3) (i j : Bool) (k l : Kind) (w : ℂ) (hw : w ∈ g.domain i j k l)
    (hs : w ∈ parameters k) (ht : g.coordinate i j k l w ∈ parameters l)
    (hr : rho i k (QuadraticGram.parameterPoint i k w hs) =
      rho (g.targetSide i j) l (QuadraticGram.parameterPoint _ l (g.coordinate i j k l w) ht) *
        ‖deriv (g.coordinate i j k l) w‖ ^ 2) :
    parameterMu rho n (g.targetSide i j) l (g.coordinate i j k l w) ht *
      conj (pullPhase (deriv (g.coordinate i j k l) w)) ^ 2 =
      (g.sign n : ℂ) * parameterMu rho (g.index n) i k w hs := by
  cases g
  · exact reciprocal_normalized rho hpos n i k l w hw ht hr
  · exact negation_normalized rho hpos n i k l w hw ht hr
  · have h := cycle_normalized rho hpos n i j k l w hw ht hr
    fin_cases n <;> simpa [Generator.sign, Generator.index, Generator.targetSide, Generator.coordinate] using h

/-- An actual chart-density isometry law. It supplies no measure or Gram conclusion. -/
def Generator.DensityInvariant (g : Generator) (rho : ∀ i k, FrameRegularity.Patch i k → ℝ) : Prop :=
  ∀ i j k l w (hw : w ∈ g.domain i j k l),
    rho i k (QuadraticGram.parameterPoint i k w (g.source_target i j k l w hw).1) =
      rho (g.targetSide i j) l (QuadraticGram.parameterPoint _ l (g.coordinate i j k l w)
        (g.source_target i j k l w hw).2.1) * ‖deriv (g.coordinate i j k l) w‖ ^ 2

theorem parameterMu_eq_beltrami (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)
    (n : Fin 3) (i : Bool) (k : Kind) (w : ℂ) (hw : w ∈ parameters k) :
    parameterMu rho n i k w hw = beltrami n rho i k (QuadraticGram.parameterPoint i k w hw) := by
  unfold parameterMu beltrami sourceField QuadraticGram.parameterPoint
  rw [(chart i k).right_inv (by rwa [chart_target])]

theorem sourceSelected_pair_parameter (C : MeasurableFrame.Cover)
    (rho : ∀ i k, FrameRegularity.Patch i k → ℝ) (hr : FrameChange.Compatible rho)
    (hpos : ∀ i k p, 0 < rho i k p) (n m : Fin 3) (i : Bool) (k : Kind)
    (w : ℂ) (hw : w ∈ parameters k) :
    sourceSelected C rho n (QuadraticGram.parameterPoint i k w hw).val *
      conj (sourceSelected C rho m (QuadraticGram.parameterPoint i k w hw).val) =
      parameterMu rho n i k w hw * conj (parameterMu rho m i k w hw) := by
  rw [parameterMu_eq_beltrami, parameterMu_eq_beltrami]
  exact sourceSelected_pair_chart C rho hr hpos n m i k _ (QuadraticGram.parameterPoint i k w hw).property

/-- Global products of actual selected fields, derived through valid local paths. -/
theorem Generator.selected_pair (g : Generator) (C : MeasurableFrame.Cover)
    (rho : ∀ i k, FrameRegularity.Patch i k → ℝ) (hr : FrameChange.Compatible rho)
    (hpos : ∀ i k p, 0 < rho i k p) (hg : g.DensityInvariant rho)
    (n m : Fin 3) (p : Space) :
    sourceSelected C rho n (g.homeomorph p) * conj (sourceSelected C rho m (g.homeomorph p)) =
      (g.sign n * g.sign m : ℂ) *
        (sourceSelected C rho (g.index n) p * conj (sourceSelected C rho (g.index m) p)) := by
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover p
  let w := chart i k p
  have hw : w ∈ parameters k := by have h := (chart i k).map_source hp; rwa [chart_target] at h
  obtain ⟨j,l,hj⟩ := g.cover i k w hw
  have ht := (g.source_target i j k l w hj).2.1
  have hs : (QuadraticGram.parameterPoint i k w hw).val = p := (chart i k).left_inv hp
  have hT : (QuadraticGram.parameterPoint (g.targetSide i j) l (g.coordinate i j k l w) ht).val = g.homeomorph p :=
    ((g.source_target i j k l w hj).2.2).trans (congrArg g.homeomorph hs)
  rw [← hT, sourceSelected_pair_parameter C rho hr hpos n m]
  have hn := g.normalized rho hpos n i j k l w hj hw ht (hg i j k l w hj)
  have hm := g.normalized rho hpos m i j k l w hj hw ht (hg i j k l w hj)
  have hd : deriv (g.coordinate i j k l) w ≠ 0 := by
    cases g <;> first
      | exact reciprocal_derivative_ne_zero i k l w hj
      | exact negation_derivative_ne_zero i k l w hj
      | exact cycle_derivative_ne_zero i j k l w hj
  have he := FormPullback.phase_wp (pullPhase (deriv (g.coordinate i j k l) w))
    (parameterMu rho n (g.targetSide i j) l (g.coordinate i j k l w) ht)
    (parameterMu rho m (g.targetSide i j) l (g.coordinate i j k l w) ht) (pullPhase_unit _ hd)
  rw [hn,hm] at he
  rw [← he, ← hs, sourceSelected_pair_parameter C rho hr hpos (g.index n) (g.index m)]
  simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

/-- Actual measure invariance now transports the real integral pairing. -/
theorem Generator.wp_action (g : Generator) (C : MeasurableFrame.Cover)
    (rho : ∀ i k, FrameRegularity.Patch i k → ℝ) (hr : FrameChange.Compatible rho)
    (hpos : ∀ i k p, 0 < rho i k p) (hg : g.DensityInvariant rho)
    (vol : Measure Space) (hv : MeasurePreserving g.homeomorph vol vol) (n m : Fin 3) :
    FormPullback.wp vol (sourceSelected C rho n) (sourceSelected C rho m) =
      (g.sign n * g.sign m) * FormPullback.wp vol (sourceSelected C rho (g.index n)) (sourceSelected C rho (g.index m)) := by
  unfold FormPullback.wp
  have hv' : MeasurePreserving g.homeomorph.toMeasurableEquiv vol vol := hv
  rw [← hv'.integral_comp' (fun p => (sourceSelected C rho n p * conj (sourceSelected C rho m p)).re)]
  calc
    _ = ∫ p, (g.sign n * g.sign m) *
        (sourceSelected C rho (g.index n) p * conj (sourceSelected C rho (g.index m) p)).re ∂vol := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun p => by
        change (sourceSelected C rho n (g.homeomorph p) * conj (sourceSelected C rho m (g.homeomorph p))).re = _
        rw [g.selected_pair C rho hr hpos hg n m p]
        simp [Complex.mul_re]
        <;> ring)
    _ = _ := integral_const_mul _ _

/-- The source Gram is scalar from the actual geometric transport assumptions,
not from matrix-invariance hypotheses. -/
theorem actual_gram_scalar (C : MeasurableFrame.Cover)
    (rho : ∀ i k, FrameRegularity.Patch i k → ℝ) (hr : FrameChange.Compatible rho)
    (hpos : ∀ i k p, 0 < rho i k p)
    (hg : ∀ g : Generator, g.DensityInvariant rho)
    (vol : Measure Space) (hv : ∀ g : Generator, MeasurePreserving g.homeomorph vol vol) :
    FormPullback.gram vol (sourceSelected C rho) =
      FormPullback.wp vol (sourceSelected C rho 0) (sourceSelected C rho 0) • (1 : Octahedral.Mat) := by
  apply Octahedral.invariant_gram
  · ext n m
    have h := Generator.wp_action .reciprocal C rho hr hpos (hg .reciprocal) vol (hv .reciprocal) n m
    simpa [Generator.sign, Generator.index, FormPullback.gram, Matrix.mul_apply,
      Matrix.diagonal_apply, mul_assoc, mul_left_comm, mul_comm] using h.symm
  · ext n m
    have h := Generator.wp_action .negation C rho hr hpos (hg .negation) vol (hv .negation) n m
    simpa [Generator.sign, Generator.index, FormPullback.gram, Matrix.mul_apply,
      Matrix.diagonal_apply, mul_assoc, mul_left_comm, mul_comm] using h.symm
  · ext n m
    have h := Generator.wp_action .cycle C rho hr hpos (hg .cycle) vol (hv .cycle) n m
    fin_cases n <;> fin_cases m <;>
      simpa [Generator.sign, Generator.index, FormPullback.gram, Octahedral.sourceCycle,
        Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.transpose_apply, Fin.sum_univ_succ] using h.symm

/-- Finite full-support volume makes the actual scalar strictly positive. -/
theorem actual_gram_scalar_positive (C : MeasurableFrame.Cover)
    (rho : ∀ i k, FrameRegularity.Patch i k → ℝ) (hr : FrameChange.Compatible rho)
    (hcont : ∀ i k, Continuous (rho i k)) (hpos : ∀ i k p, 0 < rho i k p)
    (vol : Measure Space) [IsFiniteMeasure vol] [Measure.IsOpenPosMeasure vol] :
    0 < FormPullback.wp vol (sourceSelected C rho 0) (sourceSelected C rho 0) := by
  rw [sourceSelected_single, ← QuadraticGram.coefficientForm_apply C rho hr hcont hpos]
  apply QuadraticGram.coefficientForm_positive
  intro h
  have he := congrFun h 0
  simp at he

end Bolza.GeneratorTransport
