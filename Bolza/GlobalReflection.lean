/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SphereGeneratorAction

@[expose] public section
noncomputable section
namespace Bolza.GlobalReflection
open Complex CategoryTheory CategoryTheory.Limits Topology
open scoped ContDiff ComplexConjugate
open GluedCurve CurveAtlas QuadraticDifferential
open GlobalReciprocal (regularSource sourceWeight parameterVelocity regularSource_parameter)

/-- Conjugation of the actual phased overlap forces an inverse-copy sign. -/
def ambient (i : Bool) (p : ℂ × ℂ) : ℂ × ℂ :=
  (conj p.1, if i then -conj p.2 else conj p.2)

theorem on_curve (i : Bool) (p : Affine) : InfinityChart.curve (ambient i p.val) := by
  have hc := congrArg conj p.property
  change conj (p.val.2 ^ 2) = conj (p.val.1 ^ 5 - p.val.1) at hc
  cases i <;> simpa [InfinityChart.curve, ambient, map_pow, map_sub] using hc

def affine (i : Bool) (p : Affine) : Affine := ⟨ambient i p.val, on_curve i p⟩

theorem ambient_continuous (i : Bool) : Continuous (ambient i) := by
  cases i
  · exact (Complex.continuous_conj.comp continuous_fst).prodMk (Complex.continuous_conj.comp continuous_snd)
  · exact (Complex.continuous_conj.comp continuous_fst).prodMk (Complex.continuous_conj.comp continuous_snd).neg

/-- Actual real-linear ambient tangent action; conjugation is not complex linear. -/
def ambientLinear (i : Bool) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) where
  toFun := ambient i
  map_add' p q := by cases i <;> ext <;> simp [ambient, map_add, add_comm]
  map_smul' a p := by cases i <;> ext <;> simp [ambient, Complex.real_smul]
  cont := ambient_continuous i

theorem ambient_derivative (i : Bool) (p : ℂ × ℂ) : HasFDerivAt (ambient i) (ambientLinear i) p :=
  (ambientLinear i).hasFDerivAt

theorem continuous_affine (i : Bool) : Continuous (affine i) :=
  ((ambient_continuous i).comp continuous_subtypeVal).subtype_mk _

def affineOverlapMap (i : Bool) (p : affineOverlap) : affineOverlap :=
  ⟨affine i p.val, by
    change conj p.val.val.1 ≠ 0
    intro h
    apply p.property
    have hc := congrArg conj h
    simpa using hc⟩

theorem overlap_forward (p : affineOverlap) :
    overlapHomeomorph (affineOverlapMap false p) = affineOverlapMap true (overlapHomeomorph p) := by
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · change 1 / conj p.val.val.1 = conj (1 / p.val.val.1)
    simp
  · change I * conj p.val.val.2 / (conj p.val.val.1) ^ 3 =
      -conj (I * p.val.val.2 / p.val.val.1 ^ 3)
    simp [neg_div]


theorem overlap_backward (p : affineOverlap) :
    overlapHomeomorph.symm (affineOverlapMap true p) = affineOverlapMap false (overlapHomeomorph.symm p) := by
  apply overlapHomeomorph.injective
  rw [Homeomorph.apply_symm_apply, overlap_forward, Homeomorph.apply_symm_apply]

def piece (i : Bool) : C(Affine, Space) :=
  ⟨fun p => inclusion i (affine i p), (inclusion_openEmbedding i).continuous.comp (continuous_affine i)⟩

def morphism (i : Bool) : data.U i ⟶ TopCat.of Space := TopCat.ofHom (piece i)

set_option backward.isDefEq.respectTransparency false in
theorem compatible (q : Bool × Bool) :
    data.diagram.fst q ≫ morphism q.1 = data.diagram.snd q ≫ morphism q.2 := by
  obtain ⟨i,j⟩ := q
  cases i <;> cases j
  · ext p; rfl
  · ext p
    change inclusion false (affine false p.val) = inclusion true (affine true (overlapHomeomorph p).val)
    have h := glued_overlap (affineOverlapMap false p)
    rw [overlap_forward] at h
    exact h
  · ext p
    change inclusion true (affine true p.val) = inclusion false (affine false (overlapHomeomorph.symm p).val)
    have h := glued_overlap (overlapHomeomorph.symm (affineOverlapMap true p))
    rw [Homeomorph.apply_symm_apply, overlap_backward] at h
    exact h.symm
  · ext p; rfl

def descended : data.glued ⟶ TopCat.of Space :=
  Multicoequalizer.desc data.diagram (TopCat.of Space) morphism compatible

/-- The actual involutive conjugation lift on the glued compact curve. -/
def reflection : C(Space, Space) := descended.hom

set_option backward.isDefEq.respectTransparency false in
theorem restriction (i : Bool) (p : Affine) : reflection (inclusion i p) = inclusion i (affine i p) := by
  have h := Multicoequalizer.π_desc data.diagram (TopCat.of Space) morphism compatible i
  exact ConcreteCategory.congr_hom h p

theorem affine_square (i : Bool) (p : Affine) : affine i (affine i p) = p := by
  apply Subtype.ext
  cases i <;> simp [affine, ambient]

theorem square (p : Space) : reflection (reflection p) = p := by
  obtain ⟨i,a,rfl⟩ := inclusion_cover p
  rw [restriction, restriction, affine_square]

def homeomorph : Space ≃ₜ Space where
  toFun := reflection
  invFun := reflection
  left_inv := square
  right_inv := square
  continuous_toFun := reflection.continuous
  continuous_invFun := reflection.continuous

theorem fixes_branch_ends : reflection GlobalReciprocal.origin = GlobalReciprocal.origin ∧ reflection infinity = infinity := by
  constructor
  · rw [GlobalReciprocal.origin, restriction]
    congr 1
    apply Subtype.ext
    simp [affine, ambient]
  · unfold infinity
    rw [restriction]
    congr 1
    apply Subtype.ext
    simp [affine, ambient]

/-- The reflection respects the actual hyperelliptic fibers. -/
theorem deck_commutes (p : Space) : reflection (GlobalReciprocal.hyperelliptic p) =
    GlobalReciprocal.hyperelliptic (reflection p) := by
  obtain ⟨i,a,rfl⟩ := inclusion_cover p
  rw [GlobalReciprocal.square_restriction, restriction, restriction, GlobalReciprocal.square_restriction]
  congr 1
  apply Subtype.ext
  cases i <;> simp [affine, ambient, GlobalReciprocal.flip]

/-- The real source triple has character (+,-,+), of trace +1. -/
def sign : Fin 3 → ℝ := ![1,-1,1]

theorem sourceWeight_action (n : Fin 3) (i : Bool) (x : ℂ) :
    sourceWeight n i (conj x) = (sign n : ℂ) * conj (sourceWeight n i x) := by
  cases i <;> fin_cases n <;> norm_num [sourceWeight, weight, sign, map_ofNat] <;> ring

/-- Regular source residues retain the inverse-copy sign even at branch points. -/
theorem residue_action (i : Bool) (p u : ℂ × ℂ) :
    residue (ambient i p).1 (ambient i p).2 (ambient i u).1 (ambient i u).2 =
      (if i then -1 else 1) * conj (residue p.1 p.2 u.1 u.2) := by
  cases i <;> simp [ambient, residue, bezoutA, bezoutC, map_add, map_mul, map_div, map_pow, map_ofNat] <;> ring

/-- Actual polynomial quadratic representatives transform without puncturing
the curve; both inverse-copy signs cancel in the quadratic product. -/
theorem regularSource_action (n : Fin 3) (i : Bool) (p u v : ℂ × ℂ) :
    regularSource n i (ambient i p) (ambient i u) (ambient i v) =
      (sign n : ℂ) * conj (regularSource n i p u v) := by
  unfold regularSource
  rw [residue_action, residue_action]
  change sourceWeight n i (conj p.1) * _ * _ = _
  rw [sourceWeight_action]
  cases i <;> simp [map_mul] <;> ring

/-- These directions are derivatives of the actual ambient reflection,
not an assumed complex-linear map. -/
theorem regularSource_derivative (n : Fin 3) (i : Bool) (p u v : ℂ × ℂ) :
    regularSource n i (ambient i p) (ambientLinear i u) (ambientLinear i v) =
      (sign n : ℂ) * conj (regularSource n i p u v) := regularSource_action n i p u v

/-- The actual reflection of an inverse chart has this ambient curve point. -/
theorem parameter_restriction (i : Bool) (k : Kind) (w : ℂ) (hw : w ∈ parameters k) :
    reflection ((chart i k).symm w) =
      inclusion i (affine i ⟨parameter k w, parameter_on_curve k w hw⟩) := by
  rw [chart_inverse i k w hw, restriction]

/-- Source action on the actual inverse-chart parameter velocities, including
branch origins; no holomorphic derivative of conjugation is asserted. -/
theorem parameter_source_action (n : Fin 3) (i : Bool) (k : Kind) (w z t : ℂ) :
    regularSource n i (ambient i (parameter k w))
      (ambientLinear i (parameterVelocity k w z)) (ambientLinear i (parameterVelocity k w t)) =
        (sign n : ℂ) * conj (sourceCoefficient n i k w * z * t) := by
  rw [regularSource_derivative, regularSource_parameter]

/-- The rational base coefficients agree with the same source characters,
including their chosen zero values at poles. -/
theorem rational_action (n : Fin 3) (z : ℂ) :
    CurveInversion.v n (conj z) = (sign n : ℂ) * conj (CurveInversion.v n z) := by
  fin_cases n <;> simp [CurveInversion.v, CurveInversion.q, sign, map_ofNat] <;> ring

/-- The actual marked sphere reflection is (X,-Y,Z). -/
def sphereAmbient (v : SphereMarking.Ambient) : SphereMarking.Ambient :=
  WithLp.toLp 2 ![v 0,-v 1,v 2]

def sphereLinear : SphereMarking.Ambient ≃ₗ[ℝ] SphereMarking.Ambient where
  toFun := sphereAmbient
  invFun := sphereAmbient
  left_inv v := by ext j; fin_cases j <;> simp [sphereAmbient]
  right_inv v := by ext j; fin_cases j <;> simp [sphereAmbient]
  map_add' u v := by ext j; fin_cases j <;> simp [sphereAmbient, add_comm]
  map_smul' a v := by ext j; fin_cases j <;> simp [sphereAmbient]

theorem sphere_norm (v : SphereMarking.Ambient) : ‖sphereAmbient v‖ = ‖v‖ := by
  have h : ‖sphereAmbient v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp [sphereAmbient, Fin.sum_univ_succ]
  nlinarith [norm_nonneg (sphereAmbient v), norm_nonneg v]

def sphereIsometry : SphereMarking.Ambient ≃ₗᵢ[ℝ] SphereMarking.Ambient where
  toLinearEquiv := sphereLinear
  norm_map' := sphere_norm

def sphereAction : SphereMarking.Sphere ≃ₜ SphereMarking.Sphere where
  toFun q := ⟨sphereIsometry q.val, by simpa only [Function.comp_apply, mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map] using q.property⟩
  invFun q := ⟨sphereIsometry q.val, by simpa only [Function.comp_apply, mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map] using q.property⟩
  left_inv q := by apply Subtype.ext; exact sphereLinear.left_inv q.val
  right_inv q := by apply Subtype.ext; exact sphereLinear.right_inv q.val
  continuous_toFun := (sphereIsometry.continuous.comp continuous_subtypeVal).subtype_mk
    (fun q => by simpa only [Function.comp_apply, mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map] using q.property)
  continuous_invFun := (sphereIsometry.continuous.comp continuous_subtypeVal).subtype_mk
    (fun q => by simpa only [Function.comp_apply, mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map] using q.property)

theorem sphere_formula (z : ℂ) :
    BranchTrial.sphereX (conj z) = BranchTrial.sphereX z ∧
    BranchTrial.sphereY (conj z) = -BranchTrial.sphereY z ∧
    BranchTrial.sphereZ (conj z) = BranchTrial.sphereZ z := by
  simp [BranchTrial.sphereX, BranchTrial.sphereY, BranchTrial.sphereZ, neg_div]

theorem sphere_surface (p : Space) :
    (SphereMarking.surface (reflection p) : SphereMarking.Ambient) =
      sphereAmbient (SphereMarking.surface p) := by
  rcases point_cases p with ⟨a,rfl⟩ | rfl
  · rw [restriction, SphereMarking.surface_first, SphereMarking.surface_first]
    have h := sphere_formula a.val.1
    ext j
    fin_cases j
    · simpa [affine, ambient, sphereAmbient] using h.1
    · simpa [affine, ambient, sphereAmbient] using h.2.1
    · simpa [affine, ambient, sphereAmbient] using h.2.2
  · rw [fixes_branch_ends.2, SphereMarking.surface_infinity]
    ext j
    fin_cases j <;> simp [sphereAmbient, SphereMarking.axis]

theorem actual_sphere_action (p : Space) : SphereMarking.surface (reflection p) =
    sphereAction (SphereMarking.surface p) := Subtype.ext (sphere_surface p)

theorem sphere_invariants (q : SphereMarking.Sphere) :
    SphereMarking.sigma4 (sphereAction q) = SphereMarking.sigma4 q ∧
    SphereMarking.sigma6 (sphereAction q) = SphereMarking.sigma6 q ∧
    SphereMarking.beta (sphereAction q) = SphereMarking.beta q := by
  have he : (sphereAction q : SphereMarking.Ambient) = sphereAmbient q := rfl
  unfold SphereMarking.sigma4 SphereMarking.sigma6 SphereMarking.beta
  rw [he]
  simp [sphereAmbient] <;> ring

theorem actual_trial_invariant {J : Type*} (s : Finset J) (coef : J → ℝ)
    (a b : J → ℕ) (c : J → Fin 2) (p : Space) :
    GlobalTrial.trial s coef a b c (reflection p) = GlobalTrial.trial s coef a b c p := by
  rw [SphereMarking.actual_trial, SphereMarking.actual_trial, actual_sphere_action]
  obtain ⟨h4,h6,hb⟩ := sphere_invariants (SphereMarking.surface p)
  simp only [SphereMarking.trial, h4, h6, hb]

/-- A genuine nontrivial reflected branch point: i and -i are distinct. -/
theorem nonidentity : ∃ p : Space, reflection p ≠ p := by
  let a : Affine := ⟨(I,0), by norm_num [InfinityChart.curve]⟩
  refine ⟨inclusion false a, ?_⟩
  rw [restriction]
  intro h
  have he := congrArg (fun a : Affine => a.val.1) (inclusion_injective false h)
  change conj I = I at he
  have hi := congrArg Complex.im he
  norm_num at hi

/-- Conjugation extended continuously to the actual one-point base. -/
def lineAction : OnePoint ℂ ≃ₜ OnePoint ℂ := Complex.conjCLE.toHomeomorph.onePointCongr

theorem lineAction_coe (z : ℂ) : lineAction (z : OnePoint ℂ) = ((conj z : ℂ) : OnePoint ℂ) := rfl

theorem lineAction_infty : lineAction OnePoint.infty = OnePoint.infty := rfl

theorem branch_action (p : Space) : BranchProjection.branch (reflection p) = lineAction (BranchProjection.branch p) := by
  rcases point_cases p with ⟨a,rfl⟩ | rfl
  · rw [restriction, BranchProjection.branch_first, BranchProjection.branch_first, lineAction_coe]
    rfl
  · rw [fixes_branch_ends.2, BranchProjection.branch_infinity, lineAction_infty]

end Bolza.GlobalReflection
