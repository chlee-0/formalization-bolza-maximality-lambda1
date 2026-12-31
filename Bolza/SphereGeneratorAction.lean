/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SphereMarking

@[expose] public section
noncomputable section
namespace Bolza.SphereGeneratorAction
open Complex Topology Metric
open SphereMarking GluedCurve
open scoped RealInnerProductSpace
abbrev Generator := GeneratorTransport.Generator

/-- Actual ambient coordinate actions in the literal [X,Y,Z] order. -/
def ambient (g : Generator) (v : Ambient) : Ambient := match g with
  | .reciprocal => WithLp.toLp 2 ![v 0, -v 1, -v 2]
  | .negation => WithLp.toLp 2 ![-v 0, -v 1, v 2]
  | .cycle => WithLp.toLp 2 ![v 2, v 0, v 1]

def inverseAmbient (g : Generator) (v : Ambient) : Ambient := match g with
  | .reciprocal => ambient .reciprocal v
  | .negation => ambient .negation v
  | .cycle => WithLp.toLp 2 ![v 1, v 2, v 0]

def linearEquiv (g : Generator) : Ambient ≃ₗ[ℝ] Ambient where
  toFun := ambient g
  invFun := inverseAmbient g
  left_inv v := by cases g <;> ext j <;> fin_cases j <;> simp [ambient, inverseAmbient]
  right_inv v := by cases g <;> ext j <;> fin_cases j <;> simp [ambient, inverseAmbient]
  map_add' u v := by cases g <;> ext j <;> fin_cases j <;> simp [ambient, add_comm]
  map_smul' r v := by cases g <;> ext j <;> fin_cases j <;> simp [ambient]

theorem ambient_norm (g : Generator) (v : Ambient) : ‖ambient g v‖ = ‖v‖ := by
  have he : ‖ambient g v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    cases g <;> simp [ambient, Fin.sum_univ_succ]; ring
  nlinarith [norm_nonneg (ambient g v), norm_nonneg v]

/-- Round ambient isometries, with no hyperbolic metric assertion. -/
def rotation (g : Generator) : Ambient ≃ₗᵢ[ℝ] Ambient where
  toLinearEquiv := linearEquiv g
  norm_map' := ambient_norm g

def sphereAction (g : Generator) : Sphere ≃ₜ Sphere where
  toFun q := ⟨rotation g q.val, by simpa only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map] using q.property⟩
  invFun q := ⟨(rotation g).symm q.val, by simpa only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map] using q.property⟩
  left_inv q := by apply Subtype.ext; exact (rotation g).symm_apply_apply q.val
  right_inv q := by apply Subtype.ext; exact (rotation g).apply_symm_apply q.val
  continuous_toFun := ((rotation g).continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((rotation g).symm.continuous.comp continuous_subtypeVal).subtype_mk _

theorem sphereAction_isometry (g : Generator) : Isometry (sphereAction g) := by
  intro q r
  change edist (rotation g q.val) (rotation g r.val) = edist q.val r.val
  exact (rotation g).isometry q.val r.val

/-- Homogeneous stereographic formulas, valid only when the denominator is nonzero. -/
theorem sphere_ratio (u v : ℂ) (hv : v ≠ 0) :
    BranchTrial.sphereX (u / v) = 2 * (u.re * v.re + u.im * v.im) / (normSq v + normSq u) ∧
    BranchTrial.sphereY (u / v) = 2 * (u.im * v.re - u.re * v.im) / (normSq v + normSq u) ∧
    BranchTrial.sphereZ (u / v) = (normSq v - normSq u) / (normSq v + normSq u) := by
  have hvn : normSq v ≠ 0 := fun h => hv (Complex.normSq_eq_zero.mp h)
  have hs : normSq v + normSq u ≠ 0 := by
    have h1 := BranchTrial.normSq_nonneg v
    have h2 := BranchTrial.normSq_nonneg u
    have hp : 0 < normSq v := lt_of_le_of_ne h1 (Ne.symm hvn)
    linarith
  simp only [BranchTrial.sphereX, BranchTrial.sphereY, BranchTrial.sphereZ, div_re, div_im, normSq_div]
  constructor
  · field_simp [hvn, hs]
  constructor
  · field_simp [hvn, hs]
  · field_simp [hvn, hs]

theorem sphere_negation (z : ℂ) :
    BranchTrial.sphereX (-z) = -BranchTrial.sphereX z ∧
    BranchTrial.sphereY (-z) = -BranchTrial.sphereY z ∧
    BranchTrial.sphereZ (-z) = BranchTrial.sphereZ z := by
  simp [BranchTrial.sphereX, BranchTrial.sphereY, BranchTrial.sphereZ, neg_div]

theorem sphere_cycle (z : ℂ) (hz : z + I ≠ 0) :
    BranchTrial.sphereX ((-z + I) / (z + I)) = BranchTrial.sphereZ z ∧
    BranchTrial.sphereY ((-z + I) / (z + I)) = BranchTrial.sphereX z ∧
    BranchTrial.sphereZ ((-z + I) / (z + I)) = BranchTrial.sphereY z := by
  have h := sphere_ratio (-z + I) (z + I) hz
  have he : normSq (z + I) + normSq (-z + I) = 2 * (1 + normSq z) := by
    simp [Complex.normSq, add_re, add_im, neg_re, neg_im]
    ring
  have hd : (1 + normSq z : ℝ) ≠ 0 := by have := BranchTrial.normSq_nonneg z; linarith
  rw [h.1, h.2.1, h.2.2, he]
  simp only [BranchTrial.sphereX, BranchTrial.sphereY, BranchTrial.sphereZ,
    add_re, add_im, neg_re, neg_im, I_re, I_im, normSq_apply]
  constructor
  · field_simp [hd]; ring
  constructor
  · field_simp [hd]; ring
  · field_simp [hd]; ring

/-- Actual reciprocal action, including both branch endpoints. -/
theorem reciprocal_surface (p : Space) :
    (surface (GlobalReciprocal.reciprocal p) : Ambient) = ambient .reciprocal (surface p) := by
  rcases point_cases p with ⟨a, rfl⟩ | rfl
  · rw [GlobalReciprocal.restriction_first]
    unfold surface
    rw [BranchProjection.branch_second, BranchProjection.branch_first]
    change (lineHomeomorph (if a.val.1 = 0 then OnePoint.infty else ((1 / a.val.1 : ℂ) : OnePoint ℂ)) : Ambient) = _
    by_cases hx : a.val.1 = 0
    · rw [ite_eq_left hx, line_infinity, line_formula]
      change pole = ambient .reciprocal (WithLp.toLp 2 ![BranchTrial.sphereX a.val.1, BranchTrial.sphereY a.val.1, BranchTrial.sphereZ a.val.1])
      rw [hx]
      ext j
      fin_cases j <;> norm_num [ambient, pole, axis, BranchTrial.sphereX, BranchTrial.sphereY, BranchTrial.sphereZ, Complex.normSq]
    · rw [ite_eq_right hx, line_formula, line_formula]
      obtain ⟨hX,hY,hZ⟩ := InfinityChart.sphere_inversion a.val.1 hx
      ext j
      fin_cases j
      · simpa [ambient, BranchProjection.affineX] using hX
      · simpa [ambient, BranchProjection.affineX] using hY
      · simpa [ambient, BranchProjection.affineX] using hZ
  · rw [GlobalReciprocal.exchanges_origin_infinity.2, surface_infinity]
    rw [GlobalReciprocal.origin, surface_first]
    ext j
    fin_cases j <;> norm_num [ambient, axis, BranchTrial.sphereX, BranchTrial.sphereY, BranchTrial.sphereZ, Complex.normSq]

/-- Actual negation action with its copywise y phases retained upstream. -/
theorem negation_surface (p : Space) :
    (surface (GlobalNegation.negation p) : Ambient) = ambient .negation (surface p) := by
  rcases point_cases p with ⟨a, rfl⟩ | rfl
  · rw [GlobalNegation.restriction, surface_first, surface_first]
    obtain ⟨hX,hY,hZ⟩ := sphere_negation a.val.1
    ext j
    fin_cases j <;> simpa [GlobalNegation.affine, GlobalNegation.ambient, ambient] using (by first | exact hX | exact hY | exact hZ)
  · rw [GlobalNegation.fixes_branch_ends.2, surface_infinity]
    ext j
    fin_cases j <;> simp [ambient, axis]

/-- Actual pole point identification uses the curve equation, not a rational limit. -/
theorem cycle_pole (a : Affine) (ha : a.val.1 + I = 0) : a = GlobalCycle.minusI := by
  have hx : a.val.1 = -I := eq_neg_of_add_eq_zero_left ha
  have hy : a.val.2 = 0 := by
    have hc : a.val.2 ^ 2 = 0 := by rw [a.property, hx]; norm_num [neg_pow, pow_succ, I_mul_I]
    exact sq_eq_zero_iff.mp hc
  exact Subtype.ext (Prod.ext hx hy)

/-- Actual three-cycle action, using its regular patch and genuine exceptional orbit. -/
theorem cycle_surface (p : Space) :
    (surface (GlobalCycle.cycle p) : Ambient) = ambient .cycle (surface p) := by
  rcases point_cases p with ⟨a, rfl⟩ | rfl
  · by_cases ha : a.val.1 + I = 0
    · rw [cycle_pole a ha, GlobalCycle.exceptional_orbit.2.2, surface_infinity, surface_first]
      ext j
      fin_cases j <;> norm_num [GlobalCycle.minusI, ambient, axis,
        BranchTrial.sphereX, BranchTrial.sphereY, BranchTrial.sphereZ, Complex.normSq]
    · have hp : a ∈ GlobalCycle.patch false false := ha
      rw [GlobalCycle.restriction_patch false false a hp, surface_first, surface_first]
      obtain ⟨hX,hY,hZ⟩ := sphere_cycle a.val.1 ha
      ext j
      fin_cases j <;> simpa [GlobalCycle.localAffine, GlobalCycle.ambient, GlobalCycle.numerator,
        GlobalCycle.denominator, GlobalCycle.n, GlobalCycle.d, ambient] using (by first | exact hX | exact hY | exact hZ)
  · rw [GlobalCycle.exceptional_orbit.1, surface_first, surface_infinity]
    ext j
    fin_cases j <;> norm_num [GlobalCycle.minusOne, ambient, axis,
      BranchTrial.sphereX, BranchTrial.sphereY, BranchTrial.sphereZ, Complex.normSq]

/-- Actual global generators intertwine with the constructed round sphere actions. -/
theorem actual_action (g : Generator) (p : Space) :
    surface (g.homeomorph p) = sphereAction g (surface p) := by
  apply Subtype.ext
  cases g
  · exact reciprocal_surface p
  · exact negation_surface p
  · exact cycle_surface p

/-- Source coordinate order [Z,X,Y], without identifying these functions as an eigenspace. -/
def coordinates (p : Space) : Octahedral.Triple := ![(surface p).val 2, (surface p).val 0, (surface p).val 1]

def matrix : Generator → Octahedral.Mat
  | .reciprocal => Octahedral.turnX
  | .negation => Octahedral.turnZ
  | .cycle => Octahedral.cycle

theorem coordinate_matrix (g : Generator) (p : Space) :
    coordinates (g.homeomorph p) = Matrix.mulVec (matrix g) (coordinates p) := by
  have he := congrArg (fun q : Sphere => q.val) (actual_action g p)
  change (surface (g.homeomorph p) : Ambient) = ambient g (surface p) at he
  unfold coordinates
  rw [he]
  cases g <;> ext j <;> fin_cases j <;>
    simp [matrix, ambient, Octahedral.turnX, Octahedral.turnZ, Octahedral.cycle, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- The literal sphere invariants are preserved by the three checked rotations. -/
theorem invariants_action (g : Generator) (q : Sphere) :
    sigma4 (sphereAction g q) = sigma4 q ∧
    sigma6 (sphereAction g q) = sigma6 q ∧
    beta (sphereAction g q) = beta q := by
  have he : (sphereAction g q : Ambient) = ambient g q := rfl
  unfold sigma4 sigma6 beta
  rw [he]
  cases g <;> simp [ambient, mul_comm, mul_left_comm, mul_assoc, add_comm, add_left_comm, add_assoc] <;> ring

/-- Invariance for every specified finite source trial, without selecting numerical coefficients. -/
theorem trial_action {J : Type*} (s : Finset J) (coef : J → ℝ)
    (a b : J → ℕ) (c : J → Fin 2) (g : Generator) (q : Sphere) :
    trial s coef a b c (sphereAction g q) = trial s coef a b c q := by
  obtain ⟨h4,h6,hb⟩ := invariants_action g q
  simp only [trial, h4, h6, hb]

/-- The existing globally analytic curve trial is invariant under the actual lifts. -/
theorem actual_trial_invariant {J : Type*} (s : Finset J) (coef : J → ℝ)
    (a b : J → ℕ) (c : J → Fin 2) (g : Generator) (p : Space) :
    GlobalTrial.trial s coef a b c (g.homeomorph p) = GlobalTrial.trial s coef a b c p := by
  rw [actual_trial, actual_trial, actual_action, trial_action]

/-- Genuine branch test: the actual cycle transports the marked infinity vertex
through its full exceptional orbit, retaining the prescribed [X,Y,Z] order. -/
theorem cycle_infinity_mark :
    (surface (GlobalCycle.cycle infinity) : Ambient) = -axis 0 ∧
    (surface (GlobalCycle.cycle (GlobalCycle.cycle infinity)) : Ambient) = -axis 1 := by
  constructor
  · rw [cycle_surface, surface_infinity]
    ext j
    fin_cases j <;> simp [ambient, axis]
  · rw [cycle_surface, cycle_surface, surface_infinity]
    ext j
    fin_cases j <;> simp [ambient, axis]

end Bolza.SphereGeneratorAction
