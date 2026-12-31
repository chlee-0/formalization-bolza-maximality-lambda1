/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.H0ActualAffineDescent
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.H0PhysicalInfinity
open Complex Set Filter GluedCurve CurveAtlas
open H0QuadraticSectionsPrepared H0FiniteBranchRatios H0RatioCompatibility
open H0AffineRatioGluing H0ActualAffineDescent
open scoped Topology ContDiff

/-- The physical first-copy point exists only on the genuine punctured infinity chart. -/
def physicalPoint (w : ℂ) (hw : w∈parameters .zero) (hn : w≠0) : Affine :=
  ⟨InfinityChart.physicalParameter w,(InfinityChart.physical_on_curve w hw hn).1⟩

theorem physical_projection (w : ℂ) (hw : w∈parameters .zero) (hn : w≠0) :
    projection (physicalPoint w hw hn)=1/w^2 := rfl

theorem physical_y (w : ℂ) (hw : w∈parameters .zero) (hn : w≠0) :
    (physicalPoint w hw hn).val.2=BranchChart.unitRoot (w^2)/w^5 :=
  congrArg Prod.snd (InfinityChart.physical_laurent w hn)

theorem physical_y_nonzero (w : ℂ) (hw : w∈parameters .zero) (hn : w≠0) :
    (physicalPoint w hw hn).val.2≠0 := by
  rw [physical_y w hw hn]
  exact div_ne_zero (BranchChart.unitRoot_nonzero _) (pow_ne_zero 5 hn)

/-- The first physical point and second zero parameter are the same actual glued point. -/
theorem physical_glued (w : ℂ) (hw : w∈parameters .zero) (hn : w≠0) :
    inclusion false (physicalPoint w hw hn)=(chart true .zero).symm w := by
  let a : affineOverlap := ⟨⟨parameter .zero w,parameter_on_curve .zero w hw⟩,pow_ne_zero 2 hn⟩
  have h := glued_overlap (overlapHomeomorph.symm a)
  rw [Homeomorph.apply_symm_apply] at h
  have hp : (overlapHomeomorph.symm a).val=physicalPoint w hw hn := by
    apply Subtype.ext
    rfl
  rw [hp] at h
  rw [chart_inverse true .zero w hw]
  exact h

/-- Every selected genuine first-copy chart gives an actual cross-copy overlap. -/
theorem physical_overlap (k : Kind) (w : ℂ) (hw : w∈parameters .zero) (hn : w≠0)
    (hk : inclusion false (physicalPoint w hw hn)∈(chart false k).source) :
    w∈((chart true .zero).symm.trans (chart false k)).source := by
  refine ⟨?_,?_⟩
  · change w∈(chart true .zero).target
    rwa [chart_target]
  · change (chart true .zero).symm w∈(chart false k).source
    rw [← physical_glued w hw hn]
    exact hk

/-- The actual infinity beta has no zero on the punctured target. -/
theorem infinity_beta_nonzero (w : ℂ) (hw : w∈parameters .zero) (hn : w≠0) :
    QuadraticDifferential.coefficient 0 true .zero w≠0 := by
  rw [QuadraticDifferential.coefficient_infinity 0 w hw]
  simp only [Fin.val_zero,mul_zero,Nat.sub_zero]
  exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hn))
    (pow_ne_zero 2 (BranchChart.unitRoot_nonzero _))

/-- Genuine covariance cancels its common derivative square; no derivative premise is added. -/
theorem cross_quotient (Q : QuadraticSection) (k : Kind) (w : ℂ)
    (hw : w∈((chart true .zero).symm.trans (chart false k)).source) (hn : w≠0) :
    oddCoefficient Q false k (FrameChange.transition true false .zero k w) /
      QuadraticDifferential.coefficient 0 false k (FrameChange.transition true false .zero k w)=
    oddCoefficient Q true .zero w/QuadraticDifferential.coefficient 0 true .zero w := by
  obtain ⟨hzero,hk⟩ := transition_parameters true false .zero k w hw
  have hf : oddCoefficient Q false k (FrameChange.transition true false .zero k w)*
      deriv (FrameChange.transition true false .zero k) w^2=oddCoefficient Q true .zero w :=
    (oddPart Q).covariance true false .zero k w hw
  have hb := QuadraticDifferential.coefficient_transition 0 true false .zero k w hw
  apply (div_eq_div_iff (beta_nonzero k _ hk) (infinity_beta_nonzero w hzero hn)).2
  calc
    _ = oddCoefficient Q false k (FrameChange.transition true false .zero k w)*
        (QuadraticDifferential.coefficient 0 false k (FrameChange.transition true false .zero k w)*
          deriv (FrameChange.transition true false .zero k) w^2) := by rw [hb]
    _ = (oddCoefficient Q false k (FrameChange.transition true false .zero k w)*
          deriv (FrameChange.transition true false .zero k) w^2)*
        QuadraticDifferential.coefficient 0 false k (FrameChange.transition true false .zero k w) := by ring
    _ = _ := by rw [hf]

/-- Cross-copy parameter transport recovers the physical first-copy ordinate. -/
theorem cross_parameter (k : Kind) (w : ℂ)
    (hw : w∈((chart true .zero).symm.trans (chart false k)).source) :
    parameter k (FrameChange.transition true false .zero k w)=InfinityChart.physicalParameter w := by
  simpa [AnalyticAtlas.move,parameter,InfinityChart.physicalParameter] using
    QuadraticDifferential.transition_parameter true false .zero k w hw

/-- The actual affine scalar has the physical infinity quotient on every punctured parameter. -/
theorem affine_physical_quotient (Q : QuadraticSection) (w : ℂ)
    (hw : w∈parameters .zero) (hn : w≠0) :
    affineRatio Q (physicalPoint w hw hn)=oddCoefficient Q true .zero w /
      (QuadraticDifferential.coefficient 0 true .zero w*(physicalPoint w hw hn).val.2) := by
  let p := physicalPoint w hw hn
  let k := chosenKind p
  let z := FrameChange.transition true false .zero k w
  have hk : inclusion false p∈(chart false k).source := chosen_source p
  have hov := physical_overlap k w hw hn hk
  have hz : z∈parameters k := (transition_parameters true false .zero k w hov).2
  have hc : chart false k (inclusion false p)=z := by
    change chart false k (inclusion false (physicalPoint w hw hn))=
      chart false k ((chart true .zero).symm w)
    rw [physical_glued w hw hn]
  have hy : QuadraticDifferential.Y k z=p.val.2 := congrArg Prod.snd (cross_parameter k w hov)
  have hy0 : QuadraticDifferential.Y k z≠0 := by
    rw [hy]
    exact physical_y_nonzero w hw hn
  rw [affine_ratio_in_chart Q p k hk,hc,local_ratio_formula Q k z hz hy0,hy]
  simp only [← div_div]
  rw [cross_quotient Q k w hov hn]

/-- The positive normalization includes the physical y,not the second-copy v. -/
theorem infinity_source_product (w : ℂ) (hw : w∈parameters .zero) (hn : w≠0) :
    QuadraticDifferential.coefficient 0 true .zero w*(physicalPoint w hw hn).val.2=
      4/(w*BranchChart.unitRoot (w^2)) := by
  rw [QuadraticDifferential.coefficient_infinity 0 w hw,physical_y w hw hn]
  simp only [Fin.val_zero,mul_zero,Nat.sub_zero]
  field_simp [hn,BranchChart.unitRoot_nonzero]
  <;> ring

def infinityDenominator (w : ℂ) : ℂ := 4/BranchChart.unitRoot (w^2)
def infinityRatio (Q : QuadraticSection) (w : ℂ) : ℂ :=
  w*oddCoefficient Q true .zero w/infinityDenominator w

theorem infinity_denominator_nonzero (w : ℂ) : infinityDenominator w≠0 :=
  div_ne_zero (by norm_num) (BranchChart.unitRoot_nonzero _)

theorem infinity_denominator_analytic :
    AnalyticOnNhd ℂ infinityDenominator (parameters .zero) := by
  apply DifferentiableOn.analyticOnNhd _ (parameters .zero).isOpen
  intro w hw
  have hu : ContDiffAt ℂ ω (fun z : ℂ => BranchChart.unitRoot (z^2)) w :=
    ContDiffAt.comp (g := BranchChart.unitRoot) (f := fun z : ℂ => z^2) w
      (BranchChart.analytic_unitRoot _ hw) (contDiffAt_id.pow 2)
  exact ((contDiffAt_const.div hu (BranchChart.unitRoot_nonzero _)).differentiableAt
    (by simp)).differentiableWithinAt

theorem infinity_ratio_formula (Q : QuadraticSection) (w : ℂ) :
    infinityRatio Q w=w*BranchChart.unitRoot (w^2)*oddCoefficient Q true .zero w/4 := by
  dsimp [infinityRatio,infinityDenominator]
  field_simp [BranchChart.unitRoot_nonzero]
  <;> ring

/-- The actual chart adapter proves the reviewed positive1/4 formula. -/
theorem affine_physical_infinity (Q : QuadraticSection) (w : ℂ)
    (hw : w∈parameters .zero) (hn : w≠0) :
    affineRatio Q (physicalPoint w hw hn)=infinityRatio Q w := by
  rw [affine_physical_quotient Q w hw hn,infinity_source_product w hw hn,
    infinity_ratio_formula]
  field_simp [hn,BranchChart.unitRoot_nonzero]
  <;> ring

/-- Specialize the checked scalar infinity extension to actual arbitrary-section data. -/
theorem infinity_extension (Q : QuadraticSection) :
    AnalyticOnNhd ℂ (infinityRatio Q) (parameters .zero) ∧
    (∀ w∈parameters .zero,infinityRatio Q (-w)=infinityRatio Q w) ∧
    infinityRatio Q 0=0 ∧ deriv (infinityRatio Q) 0=0 := by
  exact H0BranchScalarDevelopment.infinity_branch_extension
    (U := (parameters .zero : Set ℂ)) BranchChart.zero_in_domain
    (oddCoefficient Q true .zero) infinityDenominator (oddCoefficient_analytic Q true .zero)
    infinity_denominator_analytic (odd_zero_chart Q true)
    (by intro w _;simp [infinityDenominator,neg_sq])
    (by intro w _;exact infinity_denominator_nonzero w)

/-- Genuine oddness gives an analytic square factor on the actual infinity target. -/
theorem infinity_square_factor (Q : QuadraticSection) :
    ∃ J : ℂ → ℂ,AnalyticOnNhd ℂ J (parameters .zero) ∧
      ∀ w∈parameters .zero,infinityRatio Q w=w^2*J w := by
  let f := oddCoefficient Q true .zero
  let J : ℂ → ℂ := fun w => dslope f 0 w/infinityDenominator w
  have hz : f 0=0 := H0BranchScalarDevelopment.odd_zero BranchChart.zero_in_domain f (odd_zero_chart Q true)
  refine ⟨J,((oddCoefficient_analytic Q true .zero).dslope 0).div
    infinity_denominator_analytic (by intro w _;exact infinity_denominator_nonzero w),?_⟩
  intro w _hw
  by_cases hn : w=0
  · subst w
    simp [infinityRatio]
  · change w*f w/infinityDenominator w=w^2*(dslope f 0 w/infinityDenominator w)
    rw [dslope_of_ne f hn]
    simp only [slope,sub_zero,hz,smul_eq_mul,vsub_eq_sub,sub_zero]
    field_simp [hn,infinity_denominator_nonzero]
    <;> ring

/-- A uniform bound holds on an entire small actual chart disk, not just a sequence. -/
theorem infinity_uniform_bound (Q : QuadraticSection) :
    ∃ C delta : ℝ,0<C ∧ 0<delta ∧ ∀ w : ℂ,‖w‖<delta →
      w∈parameters .zero ∧ ‖infinityRatio Q w‖≤C*‖w‖^2 := by
  obtain ⟨J,hJ,hfactor⟩ := infinity_square_factor Q
  have h0 : (0 : ℂ)∈parameters .zero := BranchChart.zero_in_domain
  obtain ⟨eta,heta,hclose⟩ := Metric.continuousAt_iff.mp (hJ 0 h0).continuousAt 1 (by norm_num)
  obtain ⟨rho,hrho,hball⟩ := Metric.mem_nhds_iff.mp ((parameters .zero).isOpen.mem_nhds h0)
  refine ⟨‖J 0‖+1,min eta rho,by positivity,lt_min heta hrho,?_⟩
  intro w hw
  have hweta : ‖w‖<eta := lt_of_lt_of_le hw (min_le_left _ _)
  have hwrho : ‖w‖<rho := lt_of_lt_of_le hw (min_le_right _ _)
  have ht : w∈parameters .zero := hball (by simpa only [Metric.mem_ball,dist_zero_right] using hwrho)
  have hc : ‖J w-J 0‖<1 := by
    simpa only [dist_eq_norm,dist_zero_right] using hclose (by simpa only [dist_zero_right] using hweta)
  have hb : ‖J w‖≤‖J 0‖+1 := by
    calc
      ‖J w‖=‖(J w-J 0)+J 0‖ := by congr 1;ring
      _ ≤ ‖J w-J 0‖+‖J 0‖ := norm_add_le _ _
      _ ≤ ‖J 0‖+1 := by linarith
  refine ⟨ht,?_⟩
  calc
    ‖infinityRatio Q w‖=‖w‖^2*‖J w‖ := by rw [hfactor w ht,norm_mul,norm_pow]
    _ ≤ ‖w‖^2*(‖J 0‖+1) := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ = (‖J 0‖+1)*‖w‖^2 := mul_comm _ _

/-- The unique actual entire descent has the physical punctured infinity representation. -/
theorem unique_entire_infinity (Q : QuadraticSection) :
    ∃! F : ℂ → ℂ,Differentiable ℂ F ∧
      (∀ p : Affine,F (projection p)=affineRatio Q p) ∧
      ∀ w∈parameters .zero,w≠0 →
        F (1/w^2)=w*BranchChart.unitRoot (w^2)*oddCoefficient Q true .zero w/4 := by
  obtain ⟨F,⟨hF,hdesc⟩,hunique⟩ := H0ActualAffineDescent.unique_entire Q
  refine ⟨F,⟨hF,hdesc,?_⟩,?_⟩
  · intro w hw hn
    have h := (hdesc (physicalPoint w hw hn)).trans (affine_physical_infinity Q w hw hn)
    rw [physical_projection w hw hn,infinity_ratio_formula Q w] at h
    exact h
  · intro G hG
    exact hunique G ⟨hG.1,hG.2.1⟩

/-- A genuine nonzero infinity parameter checks both source factors and the scalar adapter. -/
theorem physical_infinity_model (Q : QuadraticSection) :
    (1/2 : ℂ)∈parameters .zero ∧
    ∃ (hw : (1/2 : ℂ)∈parameters .zero) (hn : (1/2 : ℂ)≠0),
      QuadraticDifferential.coefficient 0 true .zero (1/2)*
        (physicalPoint (1/2) hw hn).val.2≠0 ∧
      affineRatio Q (physicalPoint (1/2) hw hn)=infinityRatio Q (1/2) := by
  have hw : (1/2 : ℂ)∈parameters .zero := BranchChart.nonzero_model.1
  have hn : (1/2 : ℂ)≠0 := by norm_num
  exact ⟨hw,hw,hn,mul_ne_zero (infinity_beta_nonzero _ hw hn) (physical_y_nonzero _ hw hn),
    affine_physical_infinity Q _ hw hn⟩
end Bolza.H0PhysicalInfinity

run_cmd do
  for n in [
      ``Bolza.H0PhysicalInfinity.physicalPoint,
      ``Bolza.H0PhysicalInfinity.physical_projection,
      ``Bolza.H0PhysicalInfinity.physical_y,
      ``Bolza.H0PhysicalInfinity.physical_y_nonzero,
      ``Bolza.H0PhysicalInfinity.physical_glued,
      ``Bolza.H0PhysicalInfinity.physical_overlap,
      ``Bolza.H0PhysicalInfinity.infinity_beta_nonzero,
      ``Bolza.H0PhysicalInfinity.cross_quotient,
      ``Bolza.H0PhysicalInfinity.cross_parameter,
      ``Bolza.H0PhysicalInfinity.affine_physical_quotient,
      ``Bolza.H0PhysicalInfinity.infinity_source_product,
      ``Bolza.H0PhysicalInfinity.infinityDenominator,
      ``Bolza.H0PhysicalInfinity.infinityRatio,
      ``Bolza.H0PhysicalInfinity.infinity_denominator_nonzero,
      ``Bolza.H0PhysicalInfinity.infinity_denominator_analytic,
      ``Bolza.H0PhysicalInfinity.infinity_ratio_formula,
      ``Bolza.H0PhysicalInfinity.affine_physical_infinity,
      ``Bolza.H0PhysicalInfinity.infinity_extension,
      ``Bolza.H0PhysicalInfinity.infinity_square_factor,
      ``Bolza.H0PhysicalInfinity.infinity_uniform_bound,
      ``Bolza.H0PhysicalInfinity.unique_entire_infinity,
      ``Bolza.H0PhysicalInfinity.physical_infinity_model,
      ``Bolza.H0BranchScalarDevelopment.infinity_branch_extension,
      ``Bolza.H0BranchScalarDevelopment.odd_zero,
      ``Bolza.H0ActualAffineDescent.unique_entire,
      ``Bolza.H0ActualAffineDescent.projection,
      ``Bolza.H0AffineRatioGluing.affine_ratio_in_chart,
      ``Bolza.H0AffineRatioGluing.chosen_source,
      ``Bolza.H0RatioCompatibility.local_ratio_formula,
      ``Bolza.H0RatioCompatibility.beta_nonzero,
      ``Bolza.H0FiniteBranchRatios.oddCoefficient_analytic,
      ``Bolza.CurveAtlas.affine_cover,
      ``Bolza.CurveAtlas.chart_source,
      ``Bolza.CurveAtlas.chart_target,
      ``Bolza.CurveAtlas.chart_inverse,
      ``Bolza.FrameChange.overlap,
      ``Bolza.GlobalReciprocal.square_restriction,
      ``Bolza.GluedCurve.inclusion_injective,
      ``Bolza.BranchChart.unitRoot_nonzero,
      ``Bolza.FiniteBranch.unitRoot_nonzero,
      ``Bolza.BranchChart.zero_in_domain,
      ``Bolza.FiniteBranch.zero_in_domain,
      ``Bolza.H0QuadraticSectionsPrepared.transition_differentiable,
      ``Bolza.H0QuadraticSectionsPrepared.transition_parameters,
      ``Bolza.H0QuadraticSectionsPrepared.deck_point,
      ``Bolza.H0QuadraticSectionsPrepared.deck_parameters,
      ``Bolza.H0QuadraticSectionsPrepared.QuadraticSection,
      ``Bolza.InfinityChart.physical_on_curve,
      ``Bolza.InfinityChart.physical_laurent,
      ``Bolza.InfinityChart.physical_transition,
      ``Bolza.GluedCurve.glued_overlap,
      ``Bolza.QuadraticDifferential.coefficient_infinity,
      ``Bolza.QuadraticDifferential.transition_parameter] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in body"

#print Bolza.H0PhysicalInfinity.physicalPoint
#print axioms Bolza.H0PhysicalInfinity.physicalPoint
#print Bolza.H0PhysicalInfinity.physical_projection
#print axioms Bolza.H0PhysicalInfinity.physical_projection
#print Bolza.H0PhysicalInfinity.physical_y
#print axioms Bolza.H0PhysicalInfinity.physical_y
#print Bolza.H0PhysicalInfinity.physical_y_nonzero
#print axioms Bolza.H0PhysicalInfinity.physical_y_nonzero
#print Bolza.H0PhysicalInfinity.physical_glued
#print axioms Bolza.H0PhysicalInfinity.physical_glued
#print Bolza.H0PhysicalInfinity.physical_overlap
#print axioms Bolza.H0PhysicalInfinity.physical_overlap
#print Bolza.H0PhysicalInfinity.infinity_beta_nonzero
#print axioms Bolza.H0PhysicalInfinity.infinity_beta_nonzero
#print Bolza.H0PhysicalInfinity.cross_quotient
#print axioms Bolza.H0PhysicalInfinity.cross_quotient
#print Bolza.H0PhysicalInfinity.cross_parameter
#print axioms Bolza.H0PhysicalInfinity.cross_parameter
#print Bolza.H0PhysicalInfinity.affine_physical_quotient
#print axioms Bolza.H0PhysicalInfinity.affine_physical_quotient
#print Bolza.H0PhysicalInfinity.infinity_source_product
#print axioms Bolza.H0PhysicalInfinity.infinity_source_product
#print Bolza.H0PhysicalInfinity.infinityDenominator
#print axioms Bolza.H0PhysicalInfinity.infinityDenominator
#print Bolza.H0PhysicalInfinity.infinityRatio
#print axioms Bolza.H0PhysicalInfinity.infinityRatio
#print Bolza.H0PhysicalInfinity.infinity_denominator_nonzero
#print axioms Bolza.H0PhysicalInfinity.infinity_denominator_nonzero
#print Bolza.H0PhysicalInfinity.infinity_denominator_analytic
#print axioms Bolza.H0PhysicalInfinity.infinity_denominator_analytic
#print Bolza.H0PhysicalInfinity.infinity_ratio_formula
#print axioms Bolza.H0PhysicalInfinity.infinity_ratio_formula
#print Bolza.H0PhysicalInfinity.affine_physical_infinity
#print axioms Bolza.H0PhysicalInfinity.affine_physical_infinity
#print Bolza.H0PhysicalInfinity.infinity_extension
#print axioms Bolza.H0PhysicalInfinity.infinity_extension
#print Bolza.H0PhysicalInfinity.infinity_square_factor
#print axioms Bolza.H0PhysicalInfinity.infinity_square_factor
#print Bolza.H0PhysicalInfinity.infinity_uniform_bound
#print axioms Bolza.H0PhysicalInfinity.infinity_uniform_bound
#print Bolza.H0PhysicalInfinity.unique_entire_infinity
#print axioms Bolza.H0PhysicalInfinity.unique_entire_infinity
#print Bolza.H0PhysicalInfinity.physical_infinity_model
#print axioms Bolza.H0PhysicalInfinity.physical_infinity_model
#print Bolza.H0BranchScalarDevelopment.infinity_branch_extension
#print axioms Bolza.H0BranchScalarDevelopment.infinity_branch_extension
#print Bolza.H0BranchScalarDevelopment.odd_zero
#print axioms Bolza.H0BranchScalarDevelopment.odd_zero
#print Bolza.H0ActualAffineDescent.unique_entire
#print axioms Bolza.H0ActualAffineDescent.unique_entire
#print Bolza.H0ActualAffineDescent.projection
#print axioms Bolza.H0ActualAffineDescent.projection
#print Bolza.H0AffineRatioGluing.affine_ratio_in_chart
#print axioms Bolza.H0AffineRatioGluing.affine_ratio_in_chart
#print Bolza.H0AffineRatioGluing.chosen_source
#print axioms Bolza.H0AffineRatioGluing.chosen_source
#print Bolza.H0RatioCompatibility.local_ratio_formula
#print axioms Bolza.H0RatioCompatibility.local_ratio_formula
#print Bolza.H0RatioCompatibility.beta_nonzero
#print axioms Bolza.H0RatioCompatibility.beta_nonzero
#print Bolza.H0FiniteBranchRatios.oddCoefficient_analytic
#print axioms Bolza.H0FiniteBranchRatios.oddCoefficient_analytic
#print Bolza.CurveAtlas.affine_cover
#print axioms Bolza.CurveAtlas.affine_cover
#print Bolza.CurveAtlas.chart_source
#print axioms Bolza.CurveAtlas.chart_source
#print Bolza.CurveAtlas.chart_target
#print axioms Bolza.CurveAtlas.chart_target
#print Bolza.CurveAtlas.chart_inverse
#print axioms Bolza.CurveAtlas.chart_inverse
#print Bolza.FrameChange.overlap
#print axioms Bolza.FrameChange.overlap
#print Bolza.GlobalReciprocal.square_restriction
#print axioms Bolza.GlobalReciprocal.square_restriction
#print Bolza.GluedCurve.inclusion_injective
#print axioms Bolza.GluedCurve.inclusion_injective
#print Bolza.BranchChart.unitRoot_nonzero
#print axioms Bolza.BranchChart.unitRoot_nonzero
#print Bolza.FiniteBranch.unitRoot_nonzero
#print axioms Bolza.FiniteBranch.unitRoot_nonzero
#print Bolza.BranchChart.zero_in_domain
#print axioms Bolza.BranchChart.zero_in_domain
#print Bolza.FiniteBranch.zero_in_domain
#print axioms Bolza.FiniteBranch.zero_in_domain
#print Bolza.H0QuadraticSectionsPrepared.transition_differentiable
#print axioms Bolza.H0QuadraticSectionsPrepared.transition_differentiable
#print Bolza.H0QuadraticSectionsPrepared.transition_parameters
#print axioms Bolza.H0QuadraticSectionsPrepared.transition_parameters
#print Bolza.H0QuadraticSectionsPrepared.deck_point
#print axioms Bolza.H0QuadraticSectionsPrepared.deck_point
#print Bolza.H0QuadraticSectionsPrepared.deck_parameters
#print axioms Bolza.H0QuadraticSectionsPrepared.deck_parameters
#print Bolza.H0QuadraticSectionsPrepared.QuadraticSection
#print axioms Bolza.H0QuadraticSectionsPrepared.QuadraticSection
#print Bolza.InfinityChart.physical_on_curve
#print axioms Bolza.InfinityChart.physical_on_curve
#print Bolza.InfinityChart.physical_laurent
#print axioms Bolza.InfinityChart.physical_laurent
#print Bolza.InfinityChart.physical_transition
#print axioms Bolza.InfinityChart.physical_transition
#print Bolza.GluedCurve.glued_overlap
#print axioms Bolza.GluedCurve.glued_overlap
#print Bolza.QuadraticDifferential.coefficient_infinity
#print axioms Bolza.QuadraticDifferential.coefficient_infinity
#print Bolza.QuadraticDifferential.transition_parameter
#print axioms Bolza.QuadraticDifferential.transition_parameter
