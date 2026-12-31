/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.NativeQuarterSource
public import Bolza.NativeQuarterChart
public import Bolza.GeneratorBeltramiAction
import Mathlib.Tactic.Ring

/-! The actual quarter turn acts on the selected covectors and Beltrami
coefficients through one unit phase. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.NativeQuarterBeltrami

open Bundle Complex GluedCurve CurveAtlas QuadraticDifferential
open GeneratorTransport NativeQuarterSource T3NativeQuarter
open scoped Manifold ComplexConjugate

local notation "C" => 𝓘(ℝ, ℂ)
local notation "Q" => GlobalQuarter.homeomorph

variable (G : WPNativeBolzaEvaluation.Geometry)

/-- The normalized Beltrami coefficient uses the same derivative phase as the
covector in the actual quarter chart pair. -/
theorem normalized_pair (n : Fin 3) (i : Bool) (k l : Kind) (w : ℂ)
    (hw : w ∈ coordinateDomain i k l) :
    beltrami n G.rho i l ⟨Q ((chart i k).symm w), hw.2⟩ *
        conj (pullPhase (deriv (coordinateMap i k l) w)) ^ 2 =
      (sourceSign n : ℂ) *
        beltrami (sourceIndex n) G.rho i k ⟨(chart i k).symm w, (chart i k).map_target hw.1⟩ := by
  let p := (chart i k).symm w
  let u : FrameRegularity.Patch i k := ⟨p, (chart i k).map_target hw.1⟩
  let v : FrameRegularity.Patch i l := ⟨Q p, hw.2⟩
  let d := deriv (coordinateMap i k l) w
  have hr : G.rho i k u = G.rho i l v * ‖d‖ ^ 2 :=
    NativeQuarterChart.density_eq G i k l w hw
  have hd : d ≠ 0 := by
    intro h
    rw [h] at hr
    exact (ne_of_gt (G.positive i k u)) (by simpa using hr)
  have hu : sourceField (sourceIndex n) i k u = sourceCoefficient (sourceIndex n) i k w := by
    change sourceCoefficient (sourceIndex n) i k (chart i k ((chart i k).symm w)) = _
    rw [(chart i k).right_inv hw.1]
  have hv : sourceField n i l v = sourceCoefficient n i l (coordinateMap i k l w) := rfl
  change beltrami n G.rho i l v * conj (pullPhase d) ^ 2 =
    (sourceSign n : ℂ) * beltrami (sourceIndex n) G.rho i k u
  unfold beltrami
  rw [hu, hv]
  have h := normalized_transport _ _ d _ _ hd (ne_of_gt (G.positive i l v))
    (source_pullback n i k l w hw) hr
  simpa only [map_mul, Complex.conj_ofReal, mul_div_assoc] using h

set_option maxHeartbeats 2400000 in
/-- One phase on the selected cells transports both the tangent coefficient
and every source Beltrami basis coefficient under the same quarter turn. -/
theorem cell_beltrami_at (Cv : MeasurableFrame.Cover) (p : Space) :
    ∃ phase : ℂ, normSq phase = 1 ∧
      (∀ (V W : ∀ q : Space, TangentSpace C q),
        mfderiv C C Q p (W p) = V (Q p) →
        LocalMaximalityCurveCoefficient.coefficient Cv G.rho W p =
          LocalMaximalityCurveCoefficient.coefficient Cv G.rho V (Q p) * phase) ∧
      ∀ n : Fin 3, sourceSelected Cv G.rho n (Q p) * conj phase ^ 2 =
        (sourceSign n : ℂ) * sourceSelected Cv G.rho (sourceIndex n) p := by
  obtain ⟨j, hj⟩ := Cv.mem_cell p
  let i := Cv.side j
  let k := Cv.kind j
  have hp : p ∈ (chart i k).source := (Cv.cellLift j ⟨p, hj⟩).property
  let w := chart i k p
  have hs : w ∈ parameters k := by
    have h := (chart i k).map_source hp
    rwa [chart_target] at h
  have he : (chart i k).symm w = p := (chart i k).left_inv hp
  obtain ⟨l, hw⟩ := chart_cover i k w hs
  have hq : Q p ∈ (chart i l).source := by
    have h := hw.2
    rwa [he] at h
  obtain ⟨j', hj'⟩ := Cv.mem_cell (Q p)
  have hq' : Q p ∈ (chart (Cv.side j') (Cv.kind j')).source :=
    (Cv.cellLift j' ⟨Q p, hj'⟩).property
  let c := pullPhase (deriv (coordinateMap i k l) w)
  let f := FrameChange.phase (Cv.side j') i (Cv.kind j') l (Q p)
  have hc : normSq c = 1 :=
    (NativeQuarterChart.coefficient_phase G i k l w hw 0).1
  have hf : normSq f = 1 := FrameChange.phase_unit _ _ _ _ _ hq' hq
  refine ⟨f * c, GeneratorCellTransport.unit_mul _ _ hf hc, ?_, ?_⟩
  · intro V W hW
    rw [LocalMaximalityCurveCoefficient.coefficient_of_mem Cv G.rho W hj,
      LocalMaximalityCurveCoefficient.coefficient_of_mem Cv G.rho V hj']
    have move : ∀ (a : Space), a = p →
        ∀ (ha : a ∈ (chart i k).source) (hb : Q a ∈ (chart i l).source),
        LocalMaximalityCurveCoefficient.localCoefficient G.rho i k a ha (W a) =
          LocalMaximalityCurveCoefficient.localCoefficient G.rho i l (Q a) hb
            (mfderiv C C Q a (W a)) * c →
        LocalMaximalityCurveCoefficient.localCoefficient G.rho i k p hp (W p) =
          LocalMaximalityCurveCoefficient.localCoefficient G.rho i l (Q p) hq
            (mfderiv C C Q p (W p)) * c := by
      rintro a rfl ha hb h
      exact h
    have h := move _ he _ _ (NativeQuarterChart.coefficient_phase G i k l w hw
      (W ((chart i k).symm w))).2
    rw [hW] at h
    change LocalMaximalityCurveCoefficient.localCoefficient G.rho i k p hp (W p) =
      LocalMaximalityCurveCoefficient.localCoefficient G.rho (Cv.side j') (Cv.kind j')
        (Q p) hq' (V (Q p)) * (f * c)
    rw [h, GeneratorCellTransport.local_change G.rho G.compatible G.positive
      (Cv.side j') i (Cv.kind j') l (Q p) hq' hq (V (Q p))]
    dsimp only [f]
    ring
  · intro n
    have move : ∀ (a : Space), a = p →
        ∀ (ha : a ∈ (chart i k).source) (hb : Q a ∈ (chart i l).source),
        beltrami n G.rho i l ⟨Q a, hb⟩ * conj c ^ 2 =
          (sourceSign n : ℂ) * beltrami (sourceIndex n) G.rho i k ⟨a, ha⟩ →
        beltrami n G.rho i l ⟨Q p, hq⟩ * conj c ^ 2 =
          (sourceSign n : ℂ) * beltrami (sourceIndex n) G.rho i k ⟨p, hp⟩ := by
      rintro a rfl ha hb h
      exact h
    have h := move _ he _ _ (normalized_pair G n i k l w hw)
    have hcompat := beltrami_compatible n G.rho G.compatible G.positive
      (Cv.side j') i (Cv.kind j') l (Q p) hq' hq
    rw [sourceSelected, sourceSelected, BeltramiEnergy.selected_of_mem Cv _ hj',
      BeltramiEnergy.selected_of_mem Cv _ hj]
    change beltrami n G.rho (Cv.side j') (Cv.kind j') ⟨Q p, hq'⟩ *
        conj (f * c) ^ 2 = (sourceSign n : ℂ) * beltrami (sourceIndex n) G.rho i k ⟨p, hp⟩
    rw [← h, hcompat]
    dsimp only [f]
    simp only [map_mul]
    ring

end Bolza.NativeQuarterBeltrami

#print axioms Bolza.NativeQuarterBeltrami.normalized_pair
#print axioms Bolza.NativeQuarterBeltrami.cell_beltrami_at
