/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.FrameChange
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section
noncomputable section
namespace Bolza.OverlapTransport
open Complex Topology MeasureTheory
open scoped ContDiff Manifold ENNReal ComplexConjugate
open GluedCurve CurveAtlas FrameChange

/-- Actual common chart source, with inherited Borel structure. -/
abbrev Overlap (i j : Bool) (k l : Kind) :=
  {p : Space // p ∈ (chart i k).source ∧ p ∈ (chart j l).source}

variable (i j : Bool) (k l : Kind)

theorem multiplier_continuous :
    Continuous (fun p : Overlap i j k l => multiplier i j k l p.val) := by
  have hsource : ContinuousOn (fun p : Space => chart i k p)
      {p : Space | p ∈ (chart i k).source ∧ p ∈ (chart j l).source} :=
    (chart i k).continuousOn.mono (fun _ h => h.1)
  have hx : Continuous (fun p : Overlap i j k l => chart i k p.val) := hsource.domRestrict
  have hd : ContinuousOn (deriv (transition i j k l)) ((chart i k).symm.trans (chart j l)).source :=
    (AnalyticAtlas.transition_analytic i j k l).continuousOn_deriv_of_isOpen
      ((chart i k).symm.trans (chart j l)).open_source (by simp : (1 : ℕ∞ω) ≤ ω)
  rw [continuous_iff_continuousAt]
  intro p
  change ContinuousAt (fun q : Overlap i j k l =>
    deriv (transition i j k l) (chart i k q.val)) p
  have houter : ContinuousAt (deriv (transition i j k l)) (chart i k p.val) :=
    hd.continuousAt (((chart i k).symm.trans (chart j l)).open_source.mem_nhds
      (FrameChange.overlap i j k l p.val p.property.1 p.property.2))
  exact ContinuousAt.comp' (f := fun q : Overlap i j k l => chart i k q.val)
    (g := deriv (transition i j k l)) houter hx.continuousAt

theorem phase_continuous : Continuous (fun p : Overlap i j k l => phase i j k l p.val) :=
  (Complex.continuous_ofReal.comp (multiplier_continuous i j k l).norm).div
    (multiplier_continuous i j k l)
    (fun p => multiplier_ne_zero i j k l p.val p.property.1 p.property.2)

theorem phase_measurable : Measurable (fun p : Overlap i j k l => phase i j k l p.val) :=
  (phase_continuous i j k l).measurable

variable (vol : Measure (Overlap i j k l))

theorem phase_memLp [IsFiniteMeasure vol] (q : ℝ≥0∞) :
    MemLp (fun p : Overlap i j k l => phase i j k l p.val) q vol :=
  MemLp.of_bound (phase_measurable i j k l).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (fun p =>
      (phase_norm i j k l p.val p.property.1 p.property.2).le))

/-- A change of coefficient frame at the same actual points. The identity
preserves the specified overlap measure; no coordinate volume law is inferred. -/
def frameChange : FormPullback.Change vol where
  map := MeasurableEquiv.refl _
  preserving := { measurable := measurable_id, map_eq := by change Measure.map id vol = vol; exact Measure.map_id }
  phase := fun p => phase i j k l p.val
  unit := Filter.Eventually.of_forall (fun p => phase_unit i j k l p.val p.property.1 p.property.2)
  anti := false

variable {J : Type*} (s : Finset J) (a b : J → ℕ) (c : J → Fin 2)
  (rho : ∀ i k, FrameRegularity.Patch i k → ℝ) (hc : Compatible rho)
  (hpos : ∀ i k p, 0 < rho i k p)

include hc hpos in
theorem covector_actual (coef : J → ℝ) :
    (frameChange i j k l vol).covector (fun p : Overlap i j k l =>
      LocalConformalFrame.coefficient i k p.val p.property.1 s a b c coef (rho i k ⟨p.val, p.property.1⟩)) =
      fun p : Overlap i j k l => LocalConformalFrame.coefficient j l p.val p.property.2
        s a b c coef (rho j l ⟨p.val, p.property.2⟩) := by
  funext p
  change LocalConformalFrame.coefficient i k p.val p.property.1 s a b c coef
    (rho i k ⟨p.val, p.property.1⟩) * phase i j k l p.val = _
  rw [coefficient_change i j k l p.val p.property.1 p.property.2 s a b c coef _ _
    (hpos _ _ _) (hpos _ _ _) (hc _ _ _ _ _ _ _)]
  exact mul_comm _ _

/- Actual trial covectors feed the existing frame-invariance identity.
The transformed mu is specified algebraically, not identified geometrically. -/
include hc hpos in
theorem variation_actual (mu : Overlap i j k l → ℂ) (u v : J → ℝ) :
    FormPullback.variation vol ((frameChange i j k l vol).beltrami mu)
      (fun p : Overlap i j k l => LocalConformalFrame.coefficient j l p.val p.property.2
        s a b c u (rho j l ⟨p.val, p.property.2⟩))
      (fun p : Overlap i j k l => LocalConformalFrame.coefficient j l p.val p.property.2
        s a b c v (rho j l ⟨p.val, p.property.2⟩)) =
    FormPullback.variation vol mu
      (fun p : Overlap i j k l => LocalConformalFrame.coefficient i k p.val p.property.1
        s a b c u (rho i k ⟨p.val, p.property.1⟩))
      (fun p : Overlap i j k l => LocalConformalFrame.coefficient i k p.val p.property.1
        s a b c v (rho i k ⟨p.val, p.property.1⟩)) := by
  rw [← covector_actual i j k l vol s a b c rho hc hpos u,
    ← covector_actual i j k l vol s a b c rho hc hpos v]
  exact FormPullback.variation_invariant _ _ _ _

/-- Nonzero integrals on a genuine non-real overlap, rather than a zero
measure or nonintegrable-input convention. Constants here are coefficient
fields, not asserted gradients of actual trial functions. -/
theorem nonreal_model :
    ∃ (A B : Affine) (hA : A.val.2 ≠ 0) (hB : B.val.2 ≠ 0)
      (p : Overlap false true (.graph A hA) (.graph B hB)),
      phase false true (.graph A hA) (.graph B hB) p.val = -Complex.I ∧
      (let g := frameChange false true (.graph A hA) (.graph B hB) (Measure.dirac p);
       FormPullback.variation (Measure.dirac p) (g.beltrami (fun _ => 1))
         (g.covector (fun _ => 1)) (g.covector (fun _ => 1)) = -8) := by
  obtain ⟨A, B, hA, hB, p, hp, hq, _, hphase⟩ := FrameChange.nonreal_model
  refine ⟨A, B, hA, hB, ⟨p, hp, hq⟩, hphase, ?_⟩
  dsimp only
  rw [FormPullback.variation_invariant]
  simp [FormPullback.variation]

end Bolza.OverlapTransport
