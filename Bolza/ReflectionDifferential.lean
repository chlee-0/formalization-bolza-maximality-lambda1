/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.GlobalReflection

@[expose] public section
noncomputable section
namespace Bolza.ReflectionDifferential
open Complex Topology
open scoped ContDiff Manifold ComplexConjugate
open GluedCurve CurveAtlas QuadraticDifferential GlobalReflection
open GlobalReciprocal (parameterVelocity regularSource regularSource_parameter)
local notation "Ic" => 𝓘(ℝ, ℂ)

/-- Exact chart domains of the actual reflected map, with both affine copies. -/
def coordinateDomain (i j : Bool) (k l : Kind) : Set ℂ :=
  {w | w ∈ (chart i k).target ∧ reflection ((chart i k).symm w) ∈ (chart j l).source}

def coordinateMap (i j : Bool) (k l : Kind) (w : ℂ) : ℂ :=
  chart j l (reflection ((chart i k).symm w))

theorem coordinateDomain_open (i j : Bool) (k l : Kind) : IsOpen (coordinateDomain i j k l) := by
  apply isOpen_iff_mem_nhds.mpr
  intro w hw
  have hc : ContinuousAt (fun z => reflection ((chart i k).symm z)) w :=
    reflection.continuous.continuousAt.comp
      ((chart i k).continuousOn_symm.continuousAt ((chart i k).open_target.mem_nhds hw.1))
  exact Filter.inter_mem ((chart i k).open_target.mem_nhds hw.1)
    (hc.eventually ((chart j l).open_source.mem_nhds hw.2))

theorem coordinate_data (i j : Bool) (k l : Kind) (w : ℂ) (hw : w ∈ coordinateDomain i j k l) :
    w ∈ parameters k ∧ ∃ b : Affine, b ∈ locus l ∧
      inclusion j b = reflection ((chart i k).symm w) ∧
      b.val = AnalyticAtlas.move i j (ambient i (parameter k w)) ∧
      (i ≠ j → (ambient i (parameter k w)).1 ≠ 0) := by
  have hw0 : w ∈ parameters k := by
    have h := hw.1
    rwa [chart_target] at h
  obtain ⟨b,hb,he⟩ := (show reflection ((chart i k).symm w) ∈ inclusion j '' locus l by
    rw [← chart_source]; exact hw.2)
  let a : Affine := ⟨parameter k w, parameter_on_curve k w hw0⟩
  have hR : reflection ((chart i k).symm w) = inclusion i (affine i a) :=
    parameter_restriction i k w hw0
  have hm := AnalyticAtlas.move_of_identification i j (affine i a) b (hR.symm.trans he.symm)
  exact ⟨hw0,b,hb,he,hm.1,hm.2⟩

theorem coordinate_formula (i j : Bool) (k l : Kind) (w : ℂ) (hw : w ∈ coordinateDomain i j k l) :
    coordinateMap i j k l w = coordinate l (AnalyticAtlas.move i j (ambient i (parameter k w))) := by
  obtain ⟨_,b,hb,he,hbval,_⟩ := coordinate_data i j k l w hw
  unfold coordinateMap
  rw [← he, chart_apply]
  exact (affine_at l ⟨b,hb⟩).trans (congrArg (coordinate l) hbval)

/-- The literal chart expression is real analytic, including branch charts. -/
theorem coordinate_analytic (i j : Bool) (k l : Kind) :
    ContDiffOn ℝ ω (coordinateMap i j k l) (coordinateDomain i j k l) := by
  have h : ContDiffOn ℝ ω (fun z => coordinate l (AnalyticAtlas.move i j (ambient i (parameter k z))))
      (coordinateDomain i j k l) := by
    intro w hw
    obtain ⟨hw0,b,hb,_,hbval,hn⟩ := coordinate_data i j k l w hw
    have hc := (analytic_coordinate l b hb).restrict_scalars ℝ
    rw [hbval] at hc
    have hp := (analytic_parameter k w hw0).restrict_scalars ℝ
    have ha : ContDiffAt ℝ ω (ambient i) (parameter k w) := (ambientLinear i).contDiff.contDiffAt
    have hm := (AnalyticAtlas.analytic_move i j (ambient i (parameter k w)) hn).restrict_scalars ℝ
    exact (hc.comp w (hm.comp w (ha.comp w hp))).contDiffWithinAt
  exact h.congr (fun w hw => coordinate_formula i j k l w hw)

/-- Genuine global real analyticity in the actual promoted atlas. -/
theorem global_analytic : ContMDiff Ic Ic ω reflection := by
  apply contMDiff_iff.mpr
  refine ⟨reflection.continuous, ?_⟩
  intro x y
  obtain ⟨i,k,he⟩ := (show chartAt ℂ x ∈ atlasSet from chart_mem_atlas ℂ x)
  obtain ⟨j,l,hf⟩ := (show chartAt ℂ y ∈ atlasSet from chart_mem_atlas ℂ y)
  have hfun : coordinateMap i j k l = fun w => chart j l (reflection ((chart i k).symm w)) := rfl
  have hset : coordinateDomain i j k l = (chart i k).target ∩
      (chart i k).symm ⁻¹' reflection ⁻¹' (chart j l).source := by ext w; rfl
  have h := coordinate_analytic i j k l
  rw [hfun,hset] at h
  simpa only [extChartAt_coe, extChartAt_coe_symm, extChartAt_source, extChartAt_target,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, Set.preimage_id_eq, Set.range_id, Set.inter_univ, he, hf,
    id_eq, Function.comp_def] using h

/-- Actual manifold differential, with no chart transport assumed as data. -/
def differential (p : Space) : TangentSpace Ic p →L[ℝ] TangentSpace Ic (reflection p) :=
  mfderiv Ic Ic reflection p

theorem has_differential (p : Space) : HasMFDerivAt Ic Ic reflection p (differential p) :=
  ((global_analytic.mdifferentiable (by simp)) p).hasMFDerivAt

/-- The actual chart differential intertwines with the actual manifold differential. -/
theorem differential_coordinates (i j : Bool) (k l : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (hq : reflection p ∈ (chart j l).source)
    (v : TangentSpace Ic p) :
    LocalConformalFrame.coordinates j l (reflection p) hq (differential p v) =
      fderiv ℝ (coordinateMap i j k l) (chart i k p) (LocalConformalFrame.coordinates i k p hp v) := by
  have he := mdifferentiable_of_mem_atlas (I := Ic) (chart_mem i k)
  have hf := mdifferentiable_of_mem_atlas (I := Ic) (chart_mem j l)
  have hR := (has_differential p).mdifferentiableAt
  have ht := (hf.mdifferentiableAt hq).comp p hR
  have h := mfderiv_comp_apply_of_eq (chart i k p) ht
    (he.mdifferentiableAt_symm ((chart i k).map_source hp)) ((chart i k).left_inv hp)
    (LocalConformalFrame.coordinates i k p hp v)
  rw [mfderiv_eq_fderiv] at h
  change fderiv ℝ (coordinateMap i j k l) (chart i k p)
    (LocalConformalFrame.coordinates i k p hp v) =
    mfderiv Ic 𝓘(ℝ, ℂ) ((chart j l) ∘ reflection) p
      ((LocalConformalFrame.coordinates i k p hp).symm (LocalConformalFrame.coordinates i k p hp v)) at h
  rw [ContinuousLinearEquiv.symm_apply_apply, mfderiv_comp_apply p (hf.mdifferentiableAt hq) hR] at h
  exact h.symm

/-- The global reflection is its own differential inverse. -/
theorem differential_square (p : Space) (v : TangentSpace Ic p) :
    (mfderiv Ic Ic (reflection ∘ reflection) p) v = v := by
  have he : reflection ∘ reflection = id := funext square
  rw [he, mfderiv_id]
  rfl

/-- Real parameter derivatives agree with the existing complex parameter velocities. -/
theorem parameter_derivative (k : Kind) (w : ℂ) (hw : w ∈ parameters k) (z : ℂ) :
    fderiv ℝ (parameter k) w z = parameterVelocity k w z := by
  have hp := (analytic_parameter k w hw).differentiableAt (by simp)
  have hx := (analytic_X k w hw).differentiableAt (by simp)
  have hy := (analytic_Y k w hw).differentiableAt (by simp)
  rw [hp.fderiv_restrictScalars ℝ]
  change fderiv ℂ (parameter k) w z = _
  have he : parameter k = fun t => (X k t,Y k t) := rfl
  rw [he, hx.fderiv_prodMk hy]
  simp [parameterVelocity, fderiv_eq_deriv_mul, mul_comm]

theorem coordinate_parameter (i : Bool) (k l : Kind) (w : ℂ) (hw : w ∈ coordinateDomain i i k l) :
    parameter l (coordinateMap i i k l w) = ambient i (parameter k w) := by
  obtain ⟨_,b,hb,he,hbval,_⟩ := coordinate_data i i k l w hw
  have ht : coordinateMap i i k l w = coordinate l b.val := by
    unfold coordinateMap
    rw [← he,chart_apply]
    exact affine_at l ⟨b,hb⟩
  rw [ht, reconstruct l b hb]
  simpa [AnalyticAtlas.move] using hbval

/-- The real chain rule derives the actual reflected parameter velocities. -/
theorem coordinate_derivative (i : Bool) (k l : Kind) (w : ℂ)
    (hw : w ∈ coordinateDomain i i k l) (z : ℂ) :
    parameterVelocity l (coordinateMap i i k l w) (fderiv ℝ (coordinateMap i i k l) w z) =
      ambientLinear i (parameterVelocity k w z) := by
  have hw0 := (coordinate_data i i k l w hw).1
  have ht : coordinateMap i i k l w ∈ parameters l := by
    have h := (chart i l).map_source hw.2
    rwa [chart_target] at h
  have hT : DifferentiableAt ℝ (coordinateMap i i k l) w :=
    (((coordinate_analytic i i k l).differentiableOn (by simp)) w hw).differentiableAt
      ((coordinateDomain_open i i k l).mem_nhds hw)
  have hP := ((analytic_parameter l _ ht).restrict_scalars ℝ).differentiableAt (by simp)
  have hQ := ((analytic_parameter k w hw0).restrict_scalars ℝ).differentiableAt (by simp)
  have he : (fun t => parameter l (coordinateMap i i k l t)) =ᶠ[𝓝 w]
      (fun t => ambient i (parameter k t)) := by
    filter_upwards [(coordinateDomain_open i i k l).mem_nhds hw] with t ht
    exact coordinate_parameter i k l t ht
  have h := (hP.hasFDerivAt.comp w hT.hasFDerivAt).unique
    (((ambient_derivative i (parameter k w)).comp w hQ.hasFDerivAt).congr_of_eventuallyEq he)
  have hv := congrArg (fun L => L z) h
  simp only [ContinuousLinearMap.comp_apply] at hv
  rw [parameter_derivative l _ ht, parameter_derivative k w hw0] at hv
  exact hv

/-- The actual real chart derivative pulls back source quadratics, including
branch points, with conjugation of the source tangent directions. -/
theorem source_pullback (n : Fin 3) (i : Bool) (k l : Kind) (w : ℂ)
    (hw : w ∈ coordinateDomain i i k l) (z t : ℂ) :
    sourceCoefficient n i l (coordinateMap i i k l w) * fderiv ℝ (coordinateMap i i k l) w z *
      fderiv ℝ (coordinateMap i i k l) w t = (sign n : ℂ) * conj (sourceCoefficient n i k w * z * t) := by
  have h := regularSource_parameter n i l (coordinateMap i i k l w)
    (fderiv ℝ (coordinateMap i i k l) w z) (fderiv ℝ (coordinateMap i i k l) w t)
  rw [coordinate_parameter i k l w hw, coordinate_derivative i k l w hw z,
    coordinate_derivative i k l w hw t, regularSource_derivative, regularSource_parameter] at h
  exact h.symm

/-- Genuine global, cover-independent pullback of the existing source tensors
along the actual manifold differential of reflection. -/
theorem sourceTensor_pullback (n : Fin 3) (C D : MeasurableFrame.Cover) (p : Space)
    (v w : TangentSpace Ic p) :
    sourceTensor n D (reflection p) (differential p v) (differential p w) =
      (sign n : ℂ) * conj (sourceTensor n C p v w) := by
  obtain ⟨i,a,rfl⟩ := inclusion_cover p
  obtain ⟨k,hk⟩ := affine_cover a
  obtain ⟨l,hl⟩ := affine_cover (affine i a)
  have hp : inclusion i a ∈ (chart i k).source := by rw [chart_source]; exact ⟨a,hk,rfl⟩
  have hq : reflection (inclusion i a) ∈ (chart i l).source := by
    rw [restriction,chart_source]; exact ⟨affine i a,hl,rfl⟩
  rw [sourceTensor_in_chart n D i l _ hq, sourceTensor_in_chart n C i k _ hp]
  change sourceField n i l ⟨reflection (inclusion i a),hq⟩ *
      LocalConformalFrame.coordinates i l _ hq (differential _ v) *
      LocalConformalFrame.coordinates i l _ hq (differential _ w) = _
  rw [differential_coordinates i i k l _ hp hq v, differential_coordinates i i k l _ hp hq w]
  have hw : chart i k (inclusion i a) ∈ coordinateDomain i i k l := by
    refine ⟨(chart i k).map_source hp, ?_⟩
    rwa [(chart i k).left_inv hp]
  have he : coordinateMap i i k l (chart i k (inclusion i a)) = chart i l (reflection (inclusion i a)) := by
    unfold coordinateMap
    rw [(chart i k).left_inv hp]
  have h := source_pullback n i k l _ hw (LocalConformalFrame.coordinates i k _ hp v)
    (LocalConformalFrame.coordinates i k _ hp w)
  rw [he] at h
  exact h

/-- The genuine mixed imaginary source value at actual infinity changes sign
under the constructed manifold differential, testing tangent conjugation. -/
theorem infinity_mixed_model :
    let z := LocalConformalFrame.coordinates true .zero infinity infinity_chart
    let v := z.symm 1
    let w := z.symm I
    sourceTensor 0 MeasurableFrame.canonicalCover (reflection infinity)
      (differential infinity v) (differential infinity w) = 4 * I := by
  dsimp only
  have hm := source_tensor_model.2.1
  have h := sourceTensor_pullback 0 MeasurableFrame.canonicalCover MeasurableFrame.canonicalCover infinity
    ((LocalConformalFrame.coordinates true .zero infinity infinity_chart).symm 1)
    ((LocalConformalFrame.coordinates true .zero infinity infinity_chart).symm I)
  rw [hm] at h
  norm_num [GlobalReflection.sign, map_ofNat] at h
  exact h

end Bolza.ReflectionDifferential
