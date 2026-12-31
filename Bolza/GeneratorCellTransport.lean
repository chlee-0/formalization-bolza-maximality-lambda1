/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.GeneratorDensityInvariant

/-! Cell-level covector law of the actual generators.

`LocalMaximalityCurveCoefficient.coefficient C rho V` evaluates V at p in the chart of the
cell of p (`MeasurableFrame.Cover`). `GeneratorDensityInvariant.coefficient_law_actual`
is the law in one generator chart pair. Here the source chart is the cell chart of p,
and the target chart is changed to the cell chart of g p.

* `change_scalar`, `local_change`: for compatible positive densities, the local coefficient in
  chart (j,l) is `FrameChange.phase i j k l p` times the one in chart (i,k).
* `cell_law_at`: for EVERY point p there is a unit c (independent of the fields) with
  `coefficient C G.rho W p = coefficient C G.rho V (g p) · c` whenever
  `dg_p (W p) = V (g p)` (`mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ)`).
* `cell_law`: ONE phase function `Space → ℂ` with unit values for all fields at once. This is
  the covector law of `FormPullback.Change` (anti = false) at the level of `coefficient`.

Not in this file: the P/Ic bridge inside `LocalMaximalityCurveH1Coefficient.raw` (`tangentEquiv`) and
`tfield`, measurability of the phase if a `Change` requires it, and the a.e. assembly with
`action_gradient` and `FormPullbackAe.form_invariant_ae`. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.GeneratorCellTransport
open Complex Topology Filter Bundle
open scoped Manifold ContDiff ComplexConjugate
open GluedCurve CurveAtlas GeneratorTransport ChartTransport GeneratorChartTransport

local notation "Ic" => 𝓘(ℝ,ℂ)

/-- Chart change of a normalized conjugate coefficient. -/
theorem change_scalar (c m : ℂ) (r r' : ℝ) (hm : m ≠ 0) (hr' : 0 ≤ r')
    (hr : r = r' * ‖m‖ ^ 2) :
    ((Real.sqrt r' / 2 : ℝ) : ℂ) * conj (m * c) =
      ((‖m‖ : ℂ) / m) * (((Real.sqrt r / 2 : ℝ) : ℂ) * conj c) := by
  have hn : ‖m‖ ≠ 0 := norm_ne_zero_iff.mpr hm
  have hsq : Real.sqrt r = Real.sqrt r' * ‖m‖ := by
    rw [hr, Real.sqrt_mul hr', Real.sqrt_sq (norm_nonneg m)]
  have hdd : (‖m‖ : ℂ) ^ 2 = conj m * m := by
    rw [← Complex.ofReal_pow, Complex.sq_norm, normSq_eq_conj_mul_self]
  rw [hsq, map_mul]
  push_cast
  field_simp
  linear_combination (-(Real.sqrt r' : ℂ) * conj c) * hdd

theorem unit_mul (a b : ℂ) (ha : normSq a = 1) (hb : normSq b = 1) : normSq (a * b) = 1 := by
  rw [map_mul, ha, hb, one_mul]

/-- The local coefficient changes by the unit `FrameChange.phase` between two charts. -/
theorem local_change (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)
    (hc : FrameChange.Compatible rho) (hpos : ∀ i k p, 0 < rho i k p)
    (i j : Bool) (k l : Kind) (p : Space) (hp : p ∈ (chart i k).source)
    (hq : p ∈ (chart j l).source) (v : TangentSpace Ic p) :
    LocalMaximalityCurveCoefficient.localCoefficient rho j l p hq v =
      FrameChange.phase i j k l p * LocalMaximalityCurveCoefficient.localCoefficient rho i k p hp v := by
  unfold LocalMaximalityCurveCoefficient.localCoefficient FrameChange.phase
  rw [FrameChange.coordinates_change i j k l p hp hq v]
  exact change_scalar _ _ _ _ (FrameChange.multiplier_ne_zero i j k l p hp hq)
    (hpos _ _ _).le (hc i j k l p hp hq)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable (G : WPNativeBolzaEvaluation.Geometry) (Cv : MeasurableFrame.Cover)

/-- The covector law at ONE point, with a unit factor independent of the fields. -/
theorem cell_law_at (g : Generator) (p : Space) :
    ∃ c : ℂ, normSq c = 1 ∧ ∀ (V W : ∀ q : Space, TangentSpace Ic q),
      mfderiv Ic Ic g.homeomorph p (W p) = V (g.homeomorph p) →
      LocalMaximalityCurveCoefficient.coefficient Cv G.rho W p =
        LocalMaximalityCurveCoefficient.coefficient Cv G.rho V (g.homeomorph p) * c := by
  obtain ⟨j1, h1⟩ := Cv.mem_cell p
  have hp : p ∈ (chart (Cv.side j1) (Cv.kind j1)).source := (Cv.cellLift j1 ⟨p, h1⟩).property
  have hwp : chart (Cv.side j1) (Cv.kind j1) p ∈ parameters (Cv.kind j1) := by
    have h := (chart (Cv.side j1) (Cv.kind j1)).map_source hp
    rwa [chart_target] at h
  obtain ⟨j', l, hw⟩ := g.cover (Cv.side j1) (Cv.kind j1) _ hwp
  obtain ⟨j2, h2⟩ := Cv.mem_cell (g.homeomorph p)
  have hq2 : g.homeomorph p ∈ (chart (Cv.side j2) (Cv.kind j2)).source :=
    (Cv.cellLift j2 ⟨g.homeomorph p, h2⟩).property
  have hgp : g.homeomorph p ∈ (chart (g.targetSide (Cv.side j1) j') l).source := by
    have h := image_mem g (Cv.side j1) j' (Cv.kind j1) l _ hw
    rwa [(chart (Cv.side j1) (Cv.kind j1)).left_inv hp] at h
  refine ⟨FrameChange.phase (Cv.side j2) (g.targetSide (Cv.side j1) j') (Cv.kind j2) l
      (g.homeomorph p) *
      pullPhase (deriv (g.coordinate (Cv.side j1) j' (Cv.kind j1) l)
        (chart (Cv.side j1) (Cv.kind j1) p)), ?_, ?_⟩
  · exact unit_mul _ _ (FrameChange.phase_unit _ _ _ _ _ hq2 hgp)
      (GeneratorChartTransport.phase_unit g _ _ _ _ _ hw)
  · intro V W hW
    rw [LocalMaximalityCurveCoefficient.coefficient_of_mem Cv G.rho W h1,
      LocalMaximalityCurveCoefficient.coefficient_of_mem Cv G.rho V h2]
    have H := GeneratorDensityInvariant.coefficient_law_actual G g (Cv.side j1) j' (Cv.kind j1) l
      (chart (Cv.side j1) (Cv.kind j1) p) hw
      (W ((chart (Cv.side j1) (Cv.kind j1)).symm (chart (Cv.side j1) (Cv.kind j1) p)))
    have gen : ∀ q : Space, q = p →
        ∀ (hq : q ∈ (chart (Cv.side j1) (Cv.kind j1)).source)
          (hgq : g.homeomorph q ∈ (chart (g.targetSide (Cv.side j1) j') l).source),
        LocalMaximalityCurveCoefficient.localCoefficient G.rho (Cv.side j1) (Cv.kind j1) q hq (W q) =
          LocalMaximalityCurveCoefficient.localCoefficient G.rho (g.targetSide (Cv.side j1) j') l
              (g.homeomorph q) hgq (mfderiv Ic Ic g.homeomorph q (W q)) *
            pullPhase (deriv (g.coordinate (Cv.side j1) j' (Cv.kind j1) l)
              (chart (Cv.side j1) (Cv.kind j1) p)) →
        LocalMaximalityCurveCoefficient.localCoefficient G.rho (Cv.side j1) (Cv.kind j1) p hp (W p) =
          LocalMaximalityCurveCoefficient.localCoefficient G.rho (g.targetSide (Cv.side j1) j') l
              (g.homeomorph p) hgp (mfderiv Ic Ic g.homeomorph p (W p)) *
            pullPhase (deriv (g.coordinate (Cv.side j1) j' (Cv.kind j1) l)
              (chart (Cv.side j1) (Cv.kind j1) p)) := by
      rintro q rfl hq hgq h
      exact h
    have H' := gen _ ((chart (Cv.side j1) (Cv.kind j1)).left_inv hp) _ _ H
    rw [hW] at H'
    rw [H', local_change G.rho G.compatible G.positive (Cv.side j2) (g.targetSide (Cv.side j1) j')
      (Cv.kind j2) l (g.homeomorph p) hq2 hgp (V (g.homeomorph p))]
    ring

/-- ONE unit phase function realizes the covector law for all fields. -/
theorem cell_law (g : Generator) :
    ∃ phase : Space → ℂ, (∀ p, normSq (phase p) = 1) ∧
      ∀ (V W : ∀ q : Space, TangentSpace Ic q) (p : Space),
        mfderiv Ic Ic g.homeomorph p (W p) = V (g.homeomorph p) →
        LocalMaximalityCurveCoefficient.coefficient Cv G.rho W p =
          LocalMaximalityCurveCoefficient.coefficient Cv G.rho V (g.homeomorph p) * phase p := by
  choose c hc1 hc2 using fun p => cell_law_at G Cv g p
  exact ⟨c, hc1, fun V W p h => hc2 p V W h⟩

end Bolza.GeneratorCellTransport

run_cmd do
  for n in [``Bolza.GeneratorCellTransport.change_scalar,
      ``Bolza.GeneratorCellTransport.local_change,
      ``Bolza.GeneratorCellTransport.cell_law_at,
      ``Bolza.GeneratorCellTransport.cell_law] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.GeneratorCellTransport.change_scalar
#print axioms Bolza.GeneratorCellTransport.local_change
#print axioms Bolza.GeneratorCellTransport.cell_law_at
#print axioms Bolza.GeneratorCellTransport.cell_law
