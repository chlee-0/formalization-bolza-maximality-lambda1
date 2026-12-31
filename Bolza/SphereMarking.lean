/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.BranchProjection
public import Mathlib.Topology.Compactification.OnePoint.Sphere

@[expose] public section
noncomputable section
namespace Bolza.SphereMarking
open Complex Topology Metric
open scoped RealInnerProductSpace ENNReal
open GluedCurve HyperellipticQuotient

abbrev Ambient := EuclideanSpace ℝ (Fin 3)
abbrev Sphere := Metric.sphere (0 : Ambient) 1

def axis (j : Fin 3) : Ambient := EuclideanSpace.single j 1

/-- The pole agrees with the existing convention Z=(1-|z|²)/(1+|z|²). -/
def pole : Ambient := -axis 2

theorem pole_norm : ‖pole‖ = 1 := by simp [pole, axis]

abbrev Plane := (ℝ ∙ pole)ᗮ

theorem plane_iff (v : Ambient) : v ∈ Plane ↔ v 2 = 0 := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp [pole, axis, EuclideanSpace.inner_single_left]

def equator (z : ℂ) : Ambient := WithLp.toLp 2 ![z.re, z.im, 0]

theorem equator_norm (z : ℂ) : ‖equator z‖ = ‖z‖ := by
  have he : ‖equator z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Complex.sq_norm]
    simp [equator, Fin.sum_univ_succ, Complex.normSq]
    <;> ring
  nlinarith [norm_nonneg (equator z), norm_nonneg z]

/-- Explicit complex-to-equatorial-plane coordinates, with literal inverse. -/
def planeEquiv : ℂ ≃ₗ[ℝ] Plane where
  toFun z := ⟨equator z, (plane_iff _).2 rfl⟩
  invFun v := (v.val 0 : ℂ) + I * (v.val 1 : ℂ)
  left_inv z := by apply Complex.ext <;> simp [equator, Complex.mul_re, Complex.mul_im]
  right_inv v := by
    apply Subtype.ext
    ext j
    have hv := (plane_iff v.val).1 v.property
    fin_cases j <;> simp [equator, Complex.mul_re, Complex.mul_im, hv]
  map_add' z w := by
    apply Subtype.ext
    ext j
    fin_cases j <;> simp [equator]
  map_smul' r z := by
    apply Subtype.ext
    ext j
    fin_cases j <;> simp [equator, Complex.real_smul]

def planeIsometry : ℂ ≃ₗᵢ[ℝ] Plane where
  toLinearEquiv := planeEquiv
  norm_map' z := equator_norm z

/-- Mathlib's stereographic plane coordinate is twice the normalized complex
coordinate. This scale is separate from the isometry above. -/
def scaledPlane : ℂ ≃ₜ Plane where
  toFun z := (2 : ℝ) • planeIsometry z
  invFun v := planeIsometry.symm ((1 / 2 : ℝ) • v)
  left_inv z := by
    change planeIsometry.symm ((1 / 2 : ℝ) • ((2 : ℝ) • planeIsometry z)) = z
    rw [smul_smul]
    norm_num
  right_inv v := by
    change (2 : ℝ) • planeIsometry (planeIsometry.symm ((1 / 2 : ℝ) • v)) = v
    rw [LinearIsometryEquiv.apply_symm_apply, smul_smul]
    norm_num
  continuous_toFun := planeIsometry.continuous.const_smul (2 : ℝ)
  continuous_invFun := planeIsometry.symm.continuous.comp (continuous_id.const_smul (1 / 2 : ℝ))

/-- An explicitly marked stereographic homeomorphism; no arbitrary
finite-dimensional linear equivalence is selected. -/
def lineHomeomorph : OnePoint ℂ ≃ₜ Sphere :=
  scaledPlane.onePointCongr.trans (onePointHyperplaneHomeoUnitSphere pole_norm)

theorem line_infinity : (lineHomeomorph OnePoint.infty : Ambient) = pole := rfl

set_option backward.isDefEq.respectTransparency false in
theorem line_coe (z : ℂ) : (lineHomeomorph (z : OnePoint ℂ) : Ambient) =
    stereoInvFunAux pole ((2 : ℝ) • equator z) := rfl

/-- The actual sphere coordinates coincide with the previously used source
stereographic functions, including their Z sign and all factors of two. -/
theorem line_formula (z : ℂ) : (lineHomeomorph (z : OnePoint ℂ) : Ambient) =
    WithLp.toLp 2 ![BranchTrial.sphereX z, BranchTrial.sphereY z, BranchTrial.sphereZ z] := by
  have hn : ‖(2 : ℝ) • equator z‖ ^ 2 = 4 * normSq z := by
    rw [norm_smul, equator_norm, mul_pow, Complex.sq_norm]
    norm_num
  have hn0 := BranchTrial.normSq_nonneg z
  have hd : (1 + normSq z : ℝ) ≠ 0 := by linarith
  have hd4 : (4 * normSq z + 4 : ℝ) ≠ 0 := by linarith
  rw [line_coe, stereoInvFunAux, hn]
  ext j
  fin_cases j <;>
    simp [equator, pole, axis, BranchTrial.sphereX, BranchTrial.sphereY, BranchTrial.sphereZ,
      PiLp.single_apply, Pi.single_apply] <;>
    field_simp [hd, hd4] <;> try field_simp [hd]
  all_goals ring

/-- The quotient is now homeomorphic to the explicitly marked real unit sphere. -/
def quotientHomeomorph : Base ≃ₜ Sphere := BranchProjection.quotientHomeomorph.trans lineHomeomorph

/-- Actual sphere-valued branch projection of the glued curve. -/
def surface (p : Space) : Sphere := lineHomeomorph (BranchProjection.branch p)

theorem surface_continuous : Continuous surface := lineHomeomorph.continuous.comp BranchProjection.branch_continuous

theorem surface_quotient (p : Space) : surface p = quotientHomeomorph (projection p) := rfl

theorem surface_first (a : Affine) : (surface (inclusion false a) : Ambient) =
    WithLp.toLp 2 ![BranchTrial.sphereX a.val.1, BranchTrial.sphereY a.val.1, BranchTrial.sphereZ a.val.1] := by
  unfold surface
  rw [BranchProjection.branch_first, line_formula]
  rfl

theorem surface_infinity : (surface infinity : Ambient) = -axis 2 := by
  unfold surface
  rw [BranchProjection.branch_infinity, line_infinity]
  rfl

/-- All six marks are exact vectors in genuine Euclidean three-space. -/
theorem six_marks :
    (lineHomeomorph ((0 : ℂ) : OnePoint ℂ) : Ambient) = axis 2 ∧
    (lineHomeomorph OnePoint.infty : Ambient) = -axis 2 ∧
    (lineHomeomorph ((1 : ℂ) : OnePoint ℂ) : Ambient) = axis 0 ∧
    (lineHomeomorph ((-1 : ℂ) : OnePoint ℂ) : Ambient) = -axis 0 ∧
    (lineHomeomorph (I : OnePoint ℂ) : Ambient) = axis 1 ∧
    (lineHomeomorph ((-I : ℂ) : OnePoint ℂ) : Ambient) = -axis 1 := by
  refine ⟨?_, line_infinity, ?_, ?_, ?_, ?_⟩
  all_goals rw [line_formula]; ext j; fin_cases j <;>
    norm_num [axis, BranchTrial.sphereX, BranchTrial.sphereY, BranchTrial.sphereZ,
      Complex.normSq, PiLp.single_apply, Pi.single_apply]

/-- Fibers of the actual marked sphere projection are the actual deck orbits. -/
theorem surface_fiber (p : Space) : surface ⁻¹' {surface p} = {p, GlobalReciprocal.hyperelliptic p} := by
  rw [← projection_fiber p]
  ext q
  change quotientHomeomorph (projection q) = quotientHomeomorph (projection p) ↔ projection q = projection p
  exact quotientHomeomorph.injective.eq_iff

/-- Singleton fibers are exactly the octahedral axis vertices. -/
theorem singleton_axis_values (p : Space) :
    surface ⁻¹' {surface p} = {p} ↔ ∃ j : Fin 3, (surface p : Ambient) = axis j ∨ (surface p : Ambient) = -axis j := by
  have hf : surface ⁻¹' {surface p} = projection ⁻¹' {projection p} := by rw [surface_fiber, projection_fiber]
  rw [hf, BranchProjection.singleton_six_values]
  constructor
  · rintro (h | h | h | h | h | h)
    · exact ⟨2, Or.inr (by unfold surface; rw [h]; exact six_marks.2.1)⟩
    · exact ⟨2, Or.inl (by unfold surface; rw [h]; exact six_marks.1)⟩
    · exact ⟨0, Or.inl (by unfold surface; rw [h]; exact six_marks.2.2.1)⟩
    · exact ⟨0, Or.inr (by unfold surface; rw [h]; exact six_marks.2.2.2.1)⟩
    · exact ⟨1, Or.inl (by unfold surface; rw [h]; exact six_marks.2.2.2.2.1)⟩
    · exact ⟨1, Or.inr (by unfold surface; rw [h]; exact six_marks.2.2.2.2.2)⟩
  · rintro ⟨j, h | h⟩
    all_goals fin_cases j
    all_goals first
      | have he : surface p = lineHomeomorph ((0 : ℂ) : OnePoint ℂ) := Subtype.ext (h.trans six_marks.1.symm)
        exact Or.inr (Or.inl (lineHomeomorph.injective he))
      | have he : surface p = lineHomeomorph OnePoint.infty := Subtype.ext (h.trans six_marks.2.1.symm)
        exact Or.inl (lineHomeomorph.injective he)
      | have he : surface p = lineHomeomorph ((1 : ℂ) : OnePoint ℂ) := Subtype.ext (h.trans six_marks.2.2.1.symm)
        exact Or.inr (Or.inr (Or.inl (lineHomeomorph.injective he)))
      | have he : surface p = lineHomeomorph ((-1 : ℂ) : OnePoint ℂ) := Subtype.ext (h.trans six_marks.2.2.2.1.symm)
        exact Or.inr (Or.inr (Or.inr (Or.inl (lineHomeomorph.injective he))))
      | have he : surface p = lineHomeomorph (I : OnePoint ℂ) := Subtype.ext (h.trans six_marks.2.2.2.2.1.symm)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (lineHomeomorph.injective he)))))
      | have he : surface p = lineHomeomorph ((-I : ℂ) : OnePoint ℂ) := Subtype.ext (h.trans six_marks.2.2.2.2.2.symm)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (lineHomeomorph.injective he)))))

theorem surface_surjective : Function.Surjective surface := by
  intro q
  obtain ⟨r, rfl⟩ := quotientHomeomorph.surjective q
  obtain ⟨p, rfl⟩ := projection_surjective r
  exact ⟨p, rfl⟩

theorem surface_open : IsOpenMap surface := quotientHomeomorph.isOpenMap.comp projection_open

/-- Literal invariant functions on the actual unit sphere. -/
def sigma4 (q : Sphere) : ℝ := q.val 0 ^ 4 + q.val 1 ^ 4 + q.val 2 ^ 4

def sigma6 (q : Sphere) : ℝ := q.val 0 ^ 2 * q.val 1 ^ 2 * q.val 2 ^ 2

def beta (q : Sphere) : ℝ := Real.sqrt ((1 - q.val 0 ^ 2) * (1 - q.val 1 ^ 2) * (1 - q.val 2 ^ 2))

def trial {J : Type*} (s : Finset J) (coef : J → ℝ) (a b : J → ℕ) (c : J → Fin 2) (q : Sphere) : ℝ :=
  ∑ j ∈ s, coef j * ((3 * sigma4 q - 2) ^ a j * (54 * sigma6 q - 1) ^ b j * beta q ^ (c j : ℕ))

theorem trial_line {J : Type*} (s : Finset J) (coef : J → ℝ) (a b : J → ℕ) (c : J → Fin 2) (z : ℂ) :
    trial s coef a b c (lineHomeomorph (z : OnePoint ℂ)) = BranchChart.affineTrial s coef a b c (z, 0) := by
  simp [trial, sigma4, sigma6, beta, line_formula, BranchChart.affineTrial,
    BranchTrial.sigma4, BranchTrial.sigma6, BranchTrial.betaSphere]

theorem trial_infinity {J : Type*} (s : Finset J) (coef : J → ℝ) (a b : J → ℕ) (c : J → Fin 2) :
    trial s coef a b c (lineHomeomorph OnePoint.infty) = BranchChart.affineTrial s coef a b c (0, 0) := by
  norm_num [trial, sigma4, sigma6, beta, line_infinity, pole, axis, BranchChart.affineTrial,
    BranchTrial.sigma4, BranchTrial.sigma6, BranchTrial.betaSphere,
    BranchTrial.sphereX, BranchTrial.sphereY, BranchTrial.sphereZ, Complex.normSq]

/-- The actual globally analytic curve trials are the pullbacks of these
literal sphere functions. No smoothness of beta on the base is assumed. -/
theorem actual_trial {J : Type*} (s : Finset J) (coef : J → ℝ) (a b : J → ℕ) (c : J → Fin 2) (p : Space) :
    GlobalTrial.trial s coef a b c p = trial s coef a b c (surface p) := by
  rcases point_cases p with ⟨a', rfl⟩ | rfl
  · rw [GlobalTrial.restriction]
    unfold surface
    rw [BranchProjection.branch_first, trial_line]
    rfl
  · rw [GlobalTrial.at_infinity]
    unfold surface
    rw [BranchProjection.branch_infinity, trial_infinity]

theorem invariants_continuous : Continuous sigma4 ∧ Continuous sigma6 ∧ Continuous beta := by
  have h0 : Continuous (fun q : Sphere => q.val 0) := (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) 0).comp continuous_subtypeVal
  have h1 : Continuous (fun q : Sphere => q.val 1) := (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) 1).comp continuous_subtypeVal
  have h2 : Continuous (fun q : Sphere => q.val 2) := (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) 2).comp continuous_subtypeVal
  exact ⟨((h0.pow 4).add (h1.pow 4)).add (h2.pow 4),
    ((h0.pow 2).mul (h1.pow 2)).mul (h2.pow 2),
    Real.continuous_sqrt.comp (((continuous_const.sub (h0.pow 2)).mul
      (continuous_const.sub (h1.pow 2))).mul (continuous_const.sub (h2.pow 2)))⟩

theorem trial_continuous {J : Type*} (s : Finset J) (coef : J → ℝ) (a b : J → ℕ) (c : J → Fin 2) :
    Continuous (trial s coef a b c) := by
  have hx : Continuous (fun q : Sphere => 3 * sigma4 q - 2) :=
    (continuous_const.mul invariants_continuous.1).sub continuous_const
  have hy : Continuous (fun q : Sphere => 54 * sigma6 q - 1) :=
    (continuous_const.mul invariants_continuous.2.1).sub continuous_const
  apply continuous_finsetSum _
  intro j hj
  exact continuous_const.mul (((hx.pow (a j)).mul (hy.pow (b j))).mul
    (invariants_continuous.2.2.pow (c j : ℕ)))

instance : MeasurableSpace Sphere := borel Sphere
instance : BorelSpace Sphere := ⟨rfl⟩

theorem surface_measurable : Measurable surface := surface_continuous.measurable

/-- The explicit branch-volume adapter transports through the actual marked
sphere homeomorphism; no physical area measure is constructed by this law. -/
theorem surface_pushforward (vol : MeasureTheory.Measure Space)
    (lineVol : MeasureTheory.Measure (OnePoint ℂ))
    (hvol : MeasureTheory.Measure.map BranchProjection.branch vol = (2 : ℝ≥0∞) • lineVol) :
    MeasureTheory.Measure.map surface vol =
      (2 : ℝ≥0∞) • MeasureTheory.Measure.map lineHomeomorph lineVol := by
  have hs : surface = lineHomeomorph ∘ BranchProjection.branch := rfl
  rw [hs, ← MeasureTheory.Measure.map_map lineHomeomorph.continuous.measurable BranchProjection.branch_measurable,
    hvol, MeasureTheory.Measure.map_smul _ lineHomeomorph.continuous.measurable.aemeasurable]

end Bolza.SphereMarking
