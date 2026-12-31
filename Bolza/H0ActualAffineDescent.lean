/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.H0AffineRatioGluing
public import Bolza.H0AffineDescent
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.H0ActualAffineDescent
open Complex Set Filter GluedCurve CurveAtlas GlobalReciprocal
open H0QuadraticSectionsPrepared H0FiniteBranchRatios H0RatioCompatibility H0AffineRatioGluing
open scoped Topology ContDiff

/-- The actual hyperelliptic projection on the first affine curve. -/
def projection (p : Affine) : ℂ := p.val.1

/-- Only existence uses a scalar root choice; no regularity of that choice is asserted. -/
theorem projection_surjective : Function.Surjective projection := by
  intro x
  let y : ℂ := (x^5-x)^(2⁻¹ : ℂ)
  have hy : y^2=x^5-x := Complex.cpow_nat_inv_pow _ (by decide : (2 : ℕ)≠0)
  exact ⟨⟨(x,y),hy⟩,rfl⟩

/-- The actual fiber contains exactly a point and its hyperelliptic flip. -/
theorem fiber_eq_or_flip (p q : Affine) (h : projection p=projection q) :
    p=q ∨ p=flip q := by
  have hx : p.val.1=q.val.1 := h
  have hy : p.val.2^2=q.val.2^2 := by
    rw [p.property,q.property,hx]
  have hm : (p.val.2-q.val.2)*(p.val.2+q.val.2)=0 := by linear_combination hy
  rcases mul_eq_zero.mp hm with hd | hs
  · left
    exact Subtype.ext (Prod.ext hx (sub_eq_zero.mp hd))
  · right
    apply Subtype.ext
    change p.val=(q.val.1,-q.val.2)
    exact Prod.ext hx (by linear_combination hs)

theorem projection_fiber_iff (p q : Affine) :
    projection p=projection q ↔ p=q ∨ p=flip q := by
  constructor
  · exact fiber_eq_or_flip p q
  · rintro (rfl | rfl) <;> rfl

/-- Fiber constancy is derived from the proved actual deck law. -/
theorem affine_ratio_fiber (Q : QuadraticSection) (p q : Affine)
    (h : projection p=projection q) : affineRatio Q p=affineRatio Q q := by
  rcases fiber_eq_or_flip p q h with rfl | rfl
  · rfl
  · exact affine_ratio_deck Q q

/-- A genuine unramified actual fiber has two different points with equal scalar values. -/
theorem fiber_model : ∃ p q : Affine,projection p=2 ∧ projection q=2 ∧
    p≠q ∧ q=flip p ∧ ∀ Q : QuadraticSection,affineRatio Q p=affineRatio Q q := by
  let y : ℂ := (30 : ℂ)^(2⁻¹ : ℂ)
  have hy : y^2=30 := Complex.cpow_nat_inv_pow _ (by decide : (2 : ℕ)≠0)
  have hn : y≠0 := by
    intro h
    rw [h] at hy
    norm_num at hy
  let p : Affine := ⟨(2,y),by change y^2=(2 : ℂ)^5-2;norm_num [hy]⟩
  refine ⟨p,flip p,rfl,rfl,?_,rfl,?_⟩
  · intro h
    have he : y = -y := congrArg (fun a : Affine => a.val.2) h
    exact hn (by linear_combination (1/2 : ℂ)*he)
  · intro Q
    exact (affine_ratio_deck Q p).symm

/-- The five actual finite branch values. -/
def branchValues : Finset ℂ := by
  classical
  exact {0,1,-1,I,-I}

theorem mem_branchValues (r : ℂ) : r∈branchValues ↔ r=0 ∨ r^4=1 := by
  classical
  have hi4 : I^4=1 := by
    calc
      _ = (I^2)^2 := by ring
      _ = 1 := by rw [I_sq];norm_num
  constructor
  · intro h
    simp only [branchValues,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with h | h | h | h | h <;> subst r <;> norm_num [neg_pow,I_sq,hi4]
  · rintro (rfl | hr)
    · simp [branchValues]
    · have hm : (r-1)*(r+1)*(r-I)*(r+I)=0 := by
        calc
          _ = (r^2-1)*(r^2-I^2) := by ring
          _ = r^4-1 := by rw [I_sq];ring
          _ = 0 := sub_eq_zero.mpr hr
      rcases mul_eq_zero.mp hm with h | h
      · rcases mul_eq_zero.mp h with h | h
        · rcases mul_eq_zero.mp h with h | h
          · have he : r=1 := sub_eq_zero.mp h
            simp [branchValues,he]
          · have he : r=(-1 : ℂ) := by linear_combination h
            simp [branchValues,he]
        · have he : r=I := sub_eq_zero.mp h
          simp [branchValues,he]
      · have he : r= -I := by linear_combination h
        simp [branchValues,he]

theorem polynomial_nonzero (z : ℂ) (hz : z∉branchValues) : z^5-z≠0 := by
  intro h
  have hm : z*(z^4-1)=0 := by linear_combination h
  apply hz
  rw [mem_branchValues]
  rcases mul_eq_zero.mp hm with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h)

/-- Totalize an actual parameterization only outside its genuine open domain. -/
def parameterLift (k : Kind) (w : ℂ) : Affine := by
  classical
  exact if hw : w∈parameters k then ⟨parameter k w,parameter_on_curve k w hw⟩
    else ⟨(0,0),by norm_num [InfinityChart.curve]⟩

theorem parameterLift_eq (k : Kind) (w : ℂ) (hw : w∈parameters k) :
    parameterLift k w=⟨parameter k w,parameter_on_curve k w hw⟩ := by
  simp only [parameterLift,dif_pos hw]

/-- All local regularity comes from the genuine chart formula, not the fallback. -/
theorem lift_ratio_eventually (Q : QuadraticSection) (k : Kind) (w : ℂ)
    (hw : w∈parameters k) :
    (fun z => affineRatio Q (parameterLift k z)) =ᶠ[𝓝 w] localRatio Q k := by
  filter_upwards [(parameters k).isOpen.mem_nhds hw] with z hz
  rw [parameterLift_eq k z hz]
  exact affine_ratio_parameter Q k z hz

theorem lift_ratio_differentiable (Q : QuadraticSection) (k : Kind) (w : ℂ)
    (hw : w∈parameters k) :
    DifferentiableAt ℂ (fun z => affineRatio Q (parameterLift k z)) w := by
  exact ((local_ratio_analytic Q k w hw).differentiableAt).congr_of_eventuallyEq
    (lift_ratio_eventually Q k w hw)

/-- Actual graph charts supply the regular local lifts required by scalar descent. -/
theorem regular_lifts (Q : QuadraticSection) (z : ℂ) (hz : z∉branchValues) :
    ∃ s : ℂ → Affine,(∀ᶠ u in 𝓝 z,projection (s u)=u) ∧
      DifferentiableAt ℂ (fun u => affineRatio Q (s u)) z := by
  obtain ⟨p,hp⟩ := projection_surjective z
  have he : p.val.2^2=z^5-z := by
    have hc : p.val.2^2=projection p^5-projection p := p.property
    rwa [hp] at hc
  have hy : p.val.2≠0 := by
    intro h
    apply polynomial_nonzero z hz
    rw [← he,h]
    norm_num
  let k : Kind := .graph p hy
  have hk : z∈parameters k := by
    change z∈UnbranchedChart.baseDomain p.val.2
    rw [← hp]
    exact UnbranchedChart.center_in_domain _ _ p.property hy
  refine ⟨parameterLift k,?_,lift_ratio_differentiable Q k z hk⟩
  filter_upwards [(parameters k).isOpen.mem_nhds hk] with u hu
  rw [parameterLift_eq k u hu]
  rfl

/-- Actual zero/root square charts supply the branch-center lifts required by descent. -/
theorem square_lifts (Q : QuadraticSection) (r : ℂ) (hr : r∈branchValues) :
    ∃ (b : ℂ → Affine) (delta : ℝ),0<delta ∧
      ContinuousAt (fun w => affineRatio Q (b w)) 0 ∧
      ∀ w : ℂ,‖w‖<delta → projection (b w)=r+w^2 := by
  rcases (mem_branchValues r).mp hr with rfl | hr
  · have h0 : (0 : ℂ)∈parameters .zero := BranchChart.zero_in_domain
    obtain ⟨delta,hd,hball⟩ := Metric.mem_nhds_iff.mp ((parameters .zero).isOpen.mem_nhds h0)
    refine ⟨parameterLift .zero,delta,hd,(lift_ratio_differentiable Q .zero 0 h0).continuousAt,?_⟩
    intro w hw
    have ht : w∈parameters .zero := hball (by simpa only [Metric.mem_ball,dist_zero_right] using hw)
    rw [parameterLift_eq .zero w ht]
    simp [projection,parameter,BranchChart.parametrization]
  · have h0 : (0 : ℂ)∈parameters (.root r hr) := FiniteBranch.zero_in_domain r hr
    obtain ⟨delta,hd,hball⟩ := Metric.mem_nhds_iff.mp ((parameters (.root r hr)).isOpen.mem_nhds h0)
    refine ⟨parameterLift (.root r hr),delta,hd,
      (lift_ratio_differentiable Q (.root r hr) 0 h0).continuousAt,?_⟩
    intro w hw
    have ht : w∈parameters (.root r hr) := hball (by simpa only [Metric.mem_ball,dist_zero_right] using hw)
    rw [parameterLift_eq (.root r hr) w ht]
    rfl

/-- The actual odd affine scalar descends uniquely to an entire function of x. -/
theorem unique_entire (Q : QuadraticSection) :
    ∃! F : ℂ → ℂ,Differentiable ℂ F ∧
      ∀ p : Affine,F (projection p)=affineRatio Q p := by
  exact H0AffineDescentDevelopment.unique_entire_descent projection projection_surjective
    (affineRatio Q) (affine_ratio_fiber Q) branchValues (regular_lifts Q) (square_lifts Q)

/-- The actual entire descent retains both exact finite branch-center normalizations. -/
theorem entire_center_model (Q : QuadraticSection) :
    ∃ F : ℂ → ℂ,Differentiable ℂ F ∧
      (∀ p : Affine,F (projection p)=affineRatio Q p) ∧
      F 0=deriv (oddCoefficient Q false .zero) 0/(-4*I) ∧
      F 1=deriv (oddCoefficient Q false (.root 1 (by norm_num))) 0/2 := by
  obtain ⟨F,⟨hF,hdesc⟩,_⟩ := unique_entire Q
  refine ⟨F,hF,hdesc,?_,?_⟩
  · exact (hdesc ⟨(0,0),by norm_num [InfinityChart.curve]⟩).trans (affine_center_model Q).1
  · exact (hdesc ⟨(1,0),by norm_num [InfinityChart.curve]⟩).trans (affine_center_model Q).2.2
end Bolza.H0ActualAffineDescent

run_cmd do
  for n in [
      ``Bolza.H0ActualAffineDescent.projection,
      ``Bolza.H0ActualAffineDescent.projection_surjective,
      ``Bolza.H0ActualAffineDescent.fiber_eq_or_flip,
      ``Bolza.H0ActualAffineDescent.projection_fiber_iff,
      ``Bolza.H0ActualAffineDescent.affine_ratio_fiber,
      ``Bolza.H0ActualAffineDescent.fiber_model,
      ``Bolza.H0ActualAffineDescent.branchValues,
      ``Bolza.H0ActualAffineDescent.mem_branchValues,
      ``Bolza.H0ActualAffineDescent.polynomial_nonzero,
      ``Bolza.H0ActualAffineDescent.parameterLift,
      ``Bolza.H0ActualAffineDescent.parameterLift_eq,
      ``Bolza.H0ActualAffineDescent.lift_ratio_eventually,
      ``Bolza.H0ActualAffineDescent.lift_ratio_differentiable,
      ``Bolza.H0ActualAffineDescent.regular_lifts,
      ``Bolza.H0ActualAffineDescent.square_lifts,
      ``Bolza.H0ActualAffineDescent.unique_entire,
      ``Bolza.H0ActualAffineDescent.entire_center_model,
      ``Bolza.H0AffineDescentDevelopment.continuousAt_square_factor,
      ``Bolza.H0AffineDescentDevelopment.entire_of_square_charts,
      ``Bolza.H0AffineDescentDevelopment.unique_entire_descent,
      ``Bolza.H0AffineDescentDevelopment.square_model,
      ``Bolza.H0AffineRatioGluing.affine_ratio_parameter,
      ``Bolza.H0AffineRatioGluing.affine_ratio_deck,
      ``Bolza.H0AffineRatioGluing.affine_center_model,
      ``Bolza.H0RatioCompatibility.local_ratio_analytic,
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
      ``Bolza.H0QuadraticSectionsPrepared.QuadraticSection] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in body"

#print Bolza.H0ActualAffineDescent.projection
#print axioms Bolza.H0ActualAffineDescent.projection
#print Bolza.H0ActualAffineDescent.projection_surjective
#print axioms Bolza.H0ActualAffineDescent.projection_surjective
#print Bolza.H0ActualAffineDescent.fiber_eq_or_flip
#print axioms Bolza.H0ActualAffineDescent.fiber_eq_or_flip
#print Bolza.H0ActualAffineDescent.projection_fiber_iff
#print axioms Bolza.H0ActualAffineDescent.projection_fiber_iff
#print Bolza.H0ActualAffineDescent.affine_ratio_fiber
#print axioms Bolza.H0ActualAffineDescent.affine_ratio_fiber
#print Bolza.H0ActualAffineDescent.fiber_model
#print axioms Bolza.H0ActualAffineDescent.fiber_model
#print Bolza.H0ActualAffineDescent.branchValues
#print axioms Bolza.H0ActualAffineDescent.branchValues
#print Bolza.H0ActualAffineDescent.mem_branchValues
#print axioms Bolza.H0ActualAffineDescent.mem_branchValues
#print Bolza.H0ActualAffineDescent.polynomial_nonzero
#print axioms Bolza.H0ActualAffineDescent.polynomial_nonzero
#print Bolza.H0ActualAffineDescent.parameterLift
#print axioms Bolza.H0ActualAffineDescent.parameterLift
#print Bolza.H0ActualAffineDescent.parameterLift_eq
#print axioms Bolza.H0ActualAffineDescent.parameterLift_eq
#print Bolza.H0ActualAffineDescent.lift_ratio_eventually
#print axioms Bolza.H0ActualAffineDescent.lift_ratio_eventually
#print Bolza.H0ActualAffineDescent.lift_ratio_differentiable
#print axioms Bolza.H0ActualAffineDescent.lift_ratio_differentiable
#print Bolza.H0ActualAffineDescent.regular_lifts
#print axioms Bolza.H0ActualAffineDescent.regular_lifts
#print Bolza.H0ActualAffineDescent.square_lifts
#print axioms Bolza.H0ActualAffineDescent.square_lifts
#print Bolza.H0ActualAffineDescent.unique_entire
#print axioms Bolza.H0ActualAffineDescent.unique_entire
#print Bolza.H0ActualAffineDescent.entire_center_model
#print axioms Bolza.H0ActualAffineDescent.entire_center_model
#print Bolza.H0AffineDescentDevelopment.continuousAt_square_factor
#print axioms Bolza.H0AffineDescentDevelopment.continuousAt_square_factor
#print Bolza.H0AffineDescentDevelopment.entire_of_square_charts
#print axioms Bolza.H0AffineDescentDevelopment.entire_of_square_charts
#print Bolza.H0AffineDescentDevelopment.unique_entire_descent
#print axioms Bolza.H0AffineDescentDevelopment.unique_entire_descent
#print Bolza.H0AffineDescentDevelopment.square_model
#print axioms Bolza.H0AffineDescentDevelopment.square_model
#print Bolza.H0AffineRatioGluing.affine_ratio_parameter
#print axioms Bolza.H0AffineRatioGluing.affine_ratio_parameter
#print Bolza.H0AffineRatioGluing.affine_ratio_deck
#print axioms Bolza.H0AffineRatioGluing.affine_ratio_deck
#print Bolza.H0AffineRatioGluing.affine_center_model
#print axioms Bolza.H0AffineRatioGluing.affine_center_model
#print Bolza.H0RatioCompatibility.local_ratio_analytic
#print axioms Bolza.H0RatioCompatibility.local_ratio_analytic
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
