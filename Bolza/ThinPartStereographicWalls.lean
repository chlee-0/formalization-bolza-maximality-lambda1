/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartCoordinateChambers

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartStereographicWalls
open Set Topology MeasureTheory
open scoped ENNReal
open ThinPartCoordinateChambers

/-- Literal stereographic coordinates, with the same north-branch sign as BranchTrial.
The cold curve cone is not imported by this geometric lemma. -/
def stereo (z : ℂ) : V := ![2*z.re/(1+Complex.normSq z),
  2*z.im/(1+Complex.normSq z),(1-Complex.normSq z)/(1+Complex.normSq z)]

theorem denominator_pos (z : ℂ) : 0<1+Complex.normSq z := by
  have h := Complex.normSq_nonneg z
  linarith

theorem stereo_continuous : Continuous stereo := by
  apply continuous_pi
  intro i
  have hd : ∀ z : ℂ,1+Complex.normSq z≠0 := fun z => (denominator_pos z).ne'
  fin_cases i <;> simp only [stereo]
  · exact (continuous_const.mul Complex.continuous_re).div (continuous_const.add Complex.continuous_normSq) hd
  · exact (continuous_const.mul Complex.continuous_im).div (continuous_const.add Complex.continuous_normSq) hd
  · exact (continuous_const.sub Complex.continuous_normSq).div (continuous_const.add Complex.continuous_normSq) hd

/-- Every genuine real affine line in the complex plane is area null. -/
theorem line_null (a b d : ℝ) (hab : a≠0 ∨ b≠0) :
    (volume : Measure ℂ) {z | a*z.re+b*z.im+d=0}=0 := by
  by_cases hb : b=0
  · have ha : a≠0 := hab.resolve_right (not_not.mpr hb)
    apply measure_mono_null _ (ThinPartBisectorMeasure.complex_vertical_null (-d/a))
    intro z hz
    change z.re= -d/a
    apply (eq_div_iff ha).mpr
    dsimp at hz
    simp only [hb,zero_mul,add_zero] at hz
    nlinarith
  · have H : (volume : Measure (ℝ × ℝ)) {p | a*p.1+b*p.2+d=0}=0 := by
      change ((volume : Measure ℝ).prod (volume : Measure ℝ)) _=0
      apply Measure.measure_prod_null_of_ae_null (isClosed_eq (by fun_prop) continuous_const).measurableSet
      apply ae_of_all
      intro u
      apply measure_mono_null _ (measure_singleton (-(a*u+d)/b))
      intro v hv
      change v= -(a*u+d)/b
      apply (eq_div_iff hb).mpr
      dsimp at hv
      linarith
    have he := Complex.volume_preserving_equiv_real_prod.measure_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding {p : ℝ × ℝ | a*p.1+b*p.2+d=0}
    rw [H] at he
    exact he

/-- Completing the square puts every genuine circular quadratic on one actual circle.
Negative formal radius squares cause no exceptional case: the locus is then empty. -/
theorem circular_null (a b c d : ℝ) (ha : a≠0) :
    (volume : Measure ℂ) {z | a*Complex.normSq z+b*z.re+c*z.im+d=0}=0 := by
  let q : ℂ := ⟨-b/(2*a),-c/(2*a)⟩
  let R : ℝ := (b/(2*a))^2+(c/(2*a))^2-d/a
  apply measure_mono_null _ (Measure.addHaar_sphere (volume : Measure ℂ) q (Real.sqrt R))
  intro z hz
  have he : dist z q^2=R := by
    rw [Complex.dist_eq,Complex.sq_norm]
    dsimp [q,R]
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at *
    dsimp at hz
    field_simp [ha]
    linear_combination 4*a*hz
  have hr : 0≤R := he ▸ sq_nonneg (dist z q)
  change dist z q=Real.sqrt R
  apply (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt hr]
  exact he

/-- A nonzero sphere-linear functional pulls back to a null line or circle. -/
theorem linear_wall_null (a b c : ℝ) (h : a≠0 ∨ b≠0 ∨ c≠0) :
    (volume : Measure ℂ) {z | a*stereo z 0+b*stereo z 1+c*stereo z 2=0}=0 := by
  have sub : {z : ℂ | a*stereo z 0+b*stereo z 1+c*stereo z 2=0} ⊆
      {z | (-c)*Complex.normSq z+(2*a)*z.re+(2*b)*z.im+c=0} := by
    intro z hz
    dsimp [stereo] at hz ⊢
    have hd := (denominator_pos z).ne'
    field_simp [hd] at hz
    nlinarith
  by_cases hc : c=0
  · have hab : 2*a≠0 ∨ 2*b≠0 := by rcases h with h | h | h <;> simp_all
    apply measure_mono_null sub
    simpa [hc] using line_null (2*a) (2*b) 0 hab
  · exact measure_mono_null sub (circular_null (-c) (2*a) (2*b) c (neg_ne_zero.mpr hc))

theorem zero_wall_null (i : Fin 3) : (volume : Measure ℂ) {z | stereo z i=0}=0 := by
  fin_cases i
  · simpa using linear_wall_null 1 0 0 (by simp)
  · simpa using linear_wall_null 0 1 0 (by simp)
  · simpa using linear_wall_null 0 0 1 (by simp)

theorem signed_wall_null (i j : Fin 3) (hij : i≠j) (s : ℝ) :
    (volume : Measure ℂ) {z | stereo z i=s*stereo z j}=0 := by
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals
    first
    | (apply measure_mono_null _ (linear_wall_null 1 (-s) 0 (by simp)); intro z hz; dsimp at hz ⊢; linarith)
    | (apply measure_mono_null _ (linear_wall_null 1 0 (-s) (by simp)); intro z hz; dsimp at hz ⊢; linarith)
    | (apply measure_mono_null _ (linear_wall_null (-s) 1 0 (by simp)); intro z hz; dsimp at hz ⊢; linarith)
    | (apply measure_mono_null _ (linear_wall_null 0 1 (-s) (by simp)); intro z hz; dsimp at hz ⊢; linarith)
    | (apply measure_mono_null _ (linear_wall_null (-s) 0 1 (by simp)); intro z hz; dsimp at hz ⊢; linarith)
    | (apply measure_mono_null _ (linear_wall_null 0 (-s) 1 (by simp)); intro z hz; dsimp at hz ⊢; linarith)

/-- Coordinate zero walls follow from nullity of genuine nonzero linear functionals. -/
theorem coordinate_zero_null {X : Type*} [MeasurableSpace X] (μ : Measure X) (J : X → V)
    (hl : ∀ a b c : ℝ,a≠0 ∨ b≠0 ∨ c≠0 → μ {x | a*J x 0+b*J x 1+c*J x 2=0}=0)
    (i : Fin 3) : μ {x | J x i=0}=0 := by
  fin_cases i
  · simpa using hl 1 0 0 (by simp)
  · simpa using hl 0 1 0 (by simp)
  · simpa using hl 0 0 1 (by simp)

/-- Equal and opposite coordinate walls are particular nonzero linear functionals. -/
theorem coordinate_signed_null {X : Type*} [MeasurableSpace X] (μ : Measure X) (J : X → V)
    (hl : ∀ a b c : ℝ,a≠0 ∨ b≠0 ∨ c≠0 → μ {x | a*J x 0+b*J x 1+c*J x 2=0}=0)
    (i j : Fin 3) (hij : i≠j) (s : ℝ) : μ {x | J x i=s*J x j}=0 := by
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals
    first
    | (apply measure_mono_null _ (hl 1 (-s) 0 (by simp)); intro x hx; dsimp at hx ⊢; linarith)
    | (apply measure_mono_null _ (hl 1 0 (-s) (by simp)); intro x hx; dsimp at hx ⊢; linarith)
    | (apply measure_mono_null _ (hl (-s) 1 0 (by simp)); intro x hx; dsimp at hx ⊢; linarith)
    | (apply measure_mono_null _ (hl 0 1 (-s) (by simp)); intro x hx; dsimp at hx ⊢; linarith)
    | (apply measure_mono_null _ (hl (-s) 0 1 (by simp)); intro x hx; dsimp at hx ⊢; linarith)
    | (apply measure_mono_null _ (hl 0 (-s) 1 (by simp)); intro x hx; dsimp at hx ⊢; linarith)

/-- Nonvacuous: the stereographic image really has radius one at every point. -/
theorem stereo_unit (z : ℂ) : radiusSq (stereo z)=1 := by
  have hd := (denominator_pos z).ne'
  simp [radiusSq,Fin.sum_univ_succ,stereo,Complex.normSq_apply]
  field_simp
  ring

/-- All explicit walls are simultaneously avoided for the actual complex area measure. -/
theorem stereo_regular_ae : ∀ᵐ z ∂(volume : Measure ℂ),stereo z∈regular := by
  apply regular_pull_ae volume stereo zero_wall_null
  · intro i j hij
    simpa using signed_wall_null i j hij 1
  · intro i j hij
    simpa using signed_wall_null i j hij (-1)

/-- The same nullity holds for every actual density, without treating ambient sphere
Lebesgue nullity as a surface-volume assertion. -/
theorem weighted_regular_ae (w : ℂ → ℝ≥0∞) :
    ∀ᵐ z ∂(volume.withDensity w),stereo z∈regular := by
  rw [ae_iff] at *
  exact withDensity_absolutelyContinuous volume w stereo_regular_ae

/-- A genuine finite stereographic point lies away from every wall. -/
theorem stereo_model : stereo ⟨1/3,1/2⟩∈regular := by
  norm_num [regular,Function.Injective,Fin.forall_fin_succ,stereo,Complex.normSq_apply]

end Bolza.ThinPartStereographicWalls
