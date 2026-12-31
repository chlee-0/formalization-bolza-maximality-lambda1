/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.NativeMemberAhlforsWeill
public import Bolza.NativeMemberBeltramiChart

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeMemberComparisonChart

open Complex Filter GluedCurve Set WPNativeBeltramiDifferential WPNativeBolzaEvaluation
open scoped ComplexConjugate Topology UpperHalfPlane

set_option maxHeartbeats 2000000 in
/-- The local comparison chart uses the preferred coefficient of the
same native member as the selected MRMT solution. -/
theorem exists_member_chart (G : Geometry) (x y : Fin 3 → ℝ) (hSB : S_B)
    (hsmall : T3NativeAnalyticInputsBoundEq.bound x y < 1) (z₀ : ℍ) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ,
      (z₀ : ℂ) ∈ e.source ∧ AnalyticAt ℝ e (z₀ : ℂ) ∧
      AnalyticAt ℝ e.symm (e (z₀ : ℂ)) ∧
      ∀ᶠ z in 𝓝 (z₀ : ℂ), (antiPart (fderiv ℝ e z) =
        NativeMemberCoverBers.memberCoefficient G x y hSB z * linearPart (fderiv ℝ e z)) ∧
        0 < realDet (fderiv ℝ e z) := by
  let Q := fun w : ℂ => (-2 : ℂ) * NativeMemberAhlforsWeill.reflectedQuadratic G x y w
  let μ := NativeMemberCoverBers.memberCoefficient G x y hSB
  have hLower : conj (z₀ : ℂ) ∈ {w : ℂ | w.im < 0} := by
    change (conj (z₀ : ℂ)).im < 0
    simpa [Complex.conj_im] using neg_neg_of_pos z₀.im_pos
  have hQ : AnalyticAt ℂ Q (conj (z₀ : ℂ)) :=
    analyticAt_const.mul
      (NativeMemberAhlforsWeill.reflected_quadratic_analytic G x y _ hLower)
  have hUpper : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hMatch : ∀ᶠ z in 𝓝 (z₀ : ℂ), Q (conj z) * ((z.im ^ 2 : ℝ) : ℂ) = μ z := by
    filter_upwards [hUpper.mem_nhds z₀.im_pos] with z hz
    change Q (conj z) * ((z.im ^ 2 : ℝ) : ℂ) = μ (⟨z, hz⟩ : ℍ)
    unfold μ
    rw [NativeMemberAhlforsWeill.member_coefficient_eq]
    dsimp [Q]
    ring
  have hSmall : ∀ᶠ z in 𝓝 (z₀ : ℂ), ‖Q (conj z) * ((z.im ^ 2 : ℝ) : ℂ)‖ < 1 := by
    filter_upwards [hMatch] with z hz
    rw [hz]
    letI := normedGroup hSB G
    letI := normedSpace hSB G
    apply lt_of_le_of_lt _ (NativeMemberCoverBers.member_mrmt_small G x y hSB hsmall)
    unfold μ NativeMemberCoverBers.memberCoefficient
    exact WPNativePlanarBeltramiRepresentatives.native_preferred_bound
      MeasurableFrame.canonicalCover G.rho G.compatible G.positive G.measurable G.metric
      G.assembled G.group G.disjoint G.analytic G.projection G.quotient G.projection_eq
      G.localDiffeo G.pullback systole systole_pos (c1_systole_lower hSB G)
      G.signBase G.signPositive
      (T3QuadraticDictionary.field G (T3NativeWPUnits.normalizedDirection G x y)) z
  obtain ⟨e, hSource, hForward, hInverse, hEquation⟩ :=
    NativeMemberBeltramiChart.exists_harmonic_chart Q (z₀ : ℂ) hQ hSmall
  refine ⟨e, hSource, hForward, hInverse, ?_⟩
  filter_upwards [hEquation, hMatch] with z hz hm
  simpa only [hm] using hz

/-- Restrict the comparison germ to an open patch where the forward
analyticity and both differential identities hold at every source point. -/
theorem exists_member_chart_patch (G : Geometry) (x y : Fin 3 → ℝ) (hSB : S_B)
    (hsmall : T3NativeAnalyticInputsBoundEq.bound x y < 1) (z₀ : ℍ) :
    ∃ ψ : OpenPartialHomeomorph ℂ ℂ,
      (z₀ : ℂ) ∈ ψ.source ∧ ψ.source ⊆ {w : ℂ | 0 < w.im} ∧
      AnalyticOnNhd ℝ ψ ψ.source ∧ AnalyticAt ℝ ψ.symm (ψ (z₀ : ℂ)) ∧
      ∀ w ∈ ψ.source, (antiPart (fderiv ℝ ψ w) =
        NativeMemberCoverBers.memberCoefficient G x y hSB w * linearPart (fderiv ℝ ψ w)) ∧
        0 < realDet (fderiv ℝ ψ w) := by
  obtain ⟨e, hCenter, hForward, hInverse, hEquation⟩ :=
    exists_member_chart G x y hSB hsmall z₀
  have hUpper : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  obtain ⟨s, hs, hsOpen, h₀s⟩ := eventually_nhds_iff.mp
    ((hForward.eventually_analyticAt.and hEquation).and (hUpper.mem_nhds z₀.im_pos))
  let ψ := e.restrOpen s hsOpen
  have hSource : ψ.source = e.source ∩ s := e.restrOpen_source s hsOpen
  refine ⟨ψ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hSource]
    exact ⟨hCenter, h₀s⟩
  · intro w hw
    rw [hSource] at hw
    exact (hs w hw.2).2
  · intro w hw
    rw [hSource] at hw
    simpa only [ψ, OpenPartialHomeomorph.coe_restrOpen] using (hs w hw.2).1.1
  · simpa only [ψ, OpenPartialHomeomorph.coe_restrOpen, OpenPartialHomeomorph.coe_restrOpen_symm]
      using hInverse
  · intro w hw
    rw [hSource] at hw
    simpa only [ψ, OpenPartialHomeomorph.coe_restrOpen] using (hs w hw.2).1.2

end Bolza.NativeMemberComparisonChart

#print axioms Bolza.NativeMemberComparisonChart.exists_member_chart
#print axioms Bolza.NativeMemberComparisonChart.exists_member_chart_patch
