/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.GlobalReflection
public import Bolza.SphereGeneratorAction

/-! The quarter turn x ↦ i x on the actual glued curve y² = x⁵ − x.

In the first affine copy the lift is `(x, y) ↦ (i x, ζ y)` with `ζ = (1 + i)/√2`, `ζ² = i`.
In the second copy (coordinates `(1/x, i y/x³)`) it is `(u, v) ↦ (−i u, i ζ v)`. The two
pieces agree on the actual overlap, so they descend to `quarter : C(Space, Space)`.

* `quarter_fourth`: the fourth power is the actual hyperelliptic involution.
* `hyperelliptic_commutes`; `homeomorph` with inverse `hyperelliptic ∘ quarter³`.
* `fixes_infinity`.
* `sphere_surface`: on the sphere marking, `(X, Y, Z) ↦ (−Y, X, Z)`.
* `coordinate_law`: on `SphereGeneratorAction.coordinates` (order Z, X, Y),
  `(c₀, c₁, c₂) ↦ (c₀, −c₂, c₁)`: an odd signed permutation, which the existing generators
  (reciprocal, negation, cycle, reflection, antipodal) do not produce.

Topological and coordinate facts only. Analyticity, the native lift, metric and volume laws,
and the 48-chamber reduction are separate steps. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.GlobalQuarter
open Complex CategoryTheory CategoryTheory.Limits Topology
open GluedCurve

/-- A square root of `I`. -/
def zeta : ℂ := (1 + I) / ((Real.sqrt 2 : ℝ) : ℂ)

theorem zeta_sq : zeta ^ 2 = I := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  unfold zeta
  rw [div_pow, h2, add_sq, I_sq]
  ring

/-- Coefficient of x in copy i. -/
def xfac (i : Bool) : ℂ := if i then -I else I
/-- Coefficient of y in copy i. -/
def yfac (i : Bool) : ℂ := if i then I * zeta else zeta

theorem xfac_ne (i : Bool) : xfac i ≠ 0 := by
  cases i <;> simp [xfac, I_ne_zero]

theorem yfac_sq (i : Bool) : yfac i ^ 2 = xfac i := by
  cases i
  · simp [yfac, xfac, zeta_sq]
  · simp [yfac, xfac, mul_pow, zeta_sq]

theorem xfac_pow_five (i : Bool) : xfac i ^ 5 = xfac i := by
  cases i
  · simp only [xfac, Bool.false_eq_true, ↓reduceIte]
    linear_combination (I ^ 3 - I) * I_sq
  · simp only [xfac, ↓reduceIte]
    linear_combination -(I ^ 3 - I) * I_sq

theorem xfac_mul_self (i : Bool) : xfac i * xfac i = -1 := by
  cases i <;> simp [xfac, I_mul_I]

def ambient (i : Bool) (p : ℂ × ℂ) : ℂ × ℂ := (xfac i * p.1, yfac i * p.2)

theorem on_curve (i : Bool) (p : Affine) : InfinityChart.curve (ambient i p.val) := by
  change (yfac i * p.val.2) ^ 2 = (xfac i * p.val.1) ^ 5 - xfac i * p.val.1
  have hc : p.val.2 ^ 2 = p.val.1 ^ 5 - p.val.1 := p.property
  rw [mul_pow, hc, yfac_sq, mul_pow, xfac_pow_five]
  ring

def affine (i : Bool) (p : Affine) : Affine := ⟨ambient i p.val, on_curve i p⟩

theorem continuous_affine (i : Bool) : Continuous (affine i) :=
  ((continuous_const.mul (continuous_fst.comp continuous_subtypeVal)).prodMk
    (continuous_const.mul (continuous_snd.comp continuous_subtypeVal))).subtype_mk _

def affineOverlapMap (i : Bool) (p : affineOverlap) : affineOverlap :=
  ⟨affine i p.val, mul_ne_zero (xfac_ne i) p.property⟩

theorem overlap_second (x y : ℂ) :
    I * (zeta * y) / (I * x) ^ 3 = (I * zeta) * (I * y / x ^ 3) := by
  have hI3 : (I * x) ^ 3 = -(I * x ^ 3) := by
    rw [mul_pow, pow_succ, I_sq]
    ring
  rw [hI3, div_neg, mul_div_mul_left _ _ I_ne_zero]
  have h : I * zeta * (I * y / x ^ 3) = (I * I) * (zeta * y / x ^ 3) := by ring
  rw [h, I_mul_I, neg_one_mul]

theorem overlap_forward (p : affineOverlap) :
    overlapHomeomorph (affineOverlapMap false p) = affineOverlapMap true (overlapHomeomorph p) := by
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · change 1 / (I * p.val.val.1) = -I * (1 / p.val.val.1)
    rw [one_div, one_div, mul_inv, Complex.inv_I]
  · change I * (zeta * p.val.val.2) / (I * p.val.val.1) ^ 3 =
      (I * zeta) * (I * p.val.val.2 / p.val.val.1 ^ 3)
    exact overlap_second _ _

theorem overlap_backward (p : affineOverlap) :
    overlapHomeomorph.symm (affineOverlapMap true p) =
      affineOverlapMap false (overlapHomeomorph.symm p) := by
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

/-- The actual global lift of x ↦ i x on the glued compact curve. -/
def quarter : C(Space, Space) := descended.hom

set_option backward.isDefEq.respectTransparency false in
theorem restriction (i : Bool) (p : Affine) : quarter (inclusion i p) = inclusion i (affine i p) := by
  have h := Multicoequalizer.π_desc data.diagram (TopCat.of Space) morphism compatible i
  exact ConcreteCategory.congr_hom h p

theorem affine_fourth (i : Bool) (p : Affine) :
    affine i (affine i (affine i (affine i p))) = GlobalReciprocal.flip p := by
  apply Subtype.ext
  apply Prod.ext
  · change xfac i * (xfac i * (xfac i * (xfac i * p.val.1))) = p.val.1
    have h : xfac i * (xfac i * (xfac i * (xfac i * p.val.1))) =
        (xfac i * xfac i) * (xfac i * xfac i) * p.val.1 := by ring
    rw [h, xfac_mul_self]
    ring
  · change yfac i * (yfac i * (yfac i * (yfac i * p.val.2))) = -p.val.2
    have hy : yfac i * yfac i = xfac i := by rw [← pow_two]; exact yfac_sq i
    have h : yfac i * (yfac i * (yfac i * (yfac i * p.val.2))) =
        (yfac i * yfac i) * (yfac i * yfac i) * p.val.2 := by ring
    rw [h, hy, xfac_mul_self]
    ring

theorem quarter_fourth (p : Space) :
    quarter (quarter (quarter (quarter p))) = GlobalReciprocal.hyperelliptic p := by
  obtain ⟨i,a,rfl⟩ := inclusion_cover p
  rw [restriction, restriction, restriction, restriction, affine_fourth,
    GlobalReciprocal.square_restriction]

theorem affine_flip (i : Bool) (p : Affine) :
    affine i (GlobalReciprocal.flip p) = GlobalReciprocal.flip (affine i p) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · change yfac i * -p.val.2 = -(yfac i * p.val.2)
    ring

theorem hyperelliptic_commutes (p : Space) :
    quarter (GlobalReciprocal.hyperelliptic p) = GlobalReciprocal.hyperelliptic (quarter p) := by
  obtain ⟨i,a,rfl⟩ := inclusion_cover p
  rw [GlobalReciprocal.square_restriction, restriction, restriction,
    GlobalReciprocal.square_restriction, affine_flip]

theorem hyperelliptic_hyperelliptic (p : Space) :
    GlobalReciprocal.hyperelliptic (GlobalReciprocal.hyperelliptic p) = p :=
  GlobalReciprocal.fourth p

def homeomorph : Space ≃ₜ Space where
  toFun := quarter
  invFun := fun p => GlobalReciprocal.hyperelliptic (quarter (quarter (quarter p)))
  left_inv p := by
    show GlobalReciprocal.hyperelliptic (quarter (quarter (quarter (quarter p)))) = p
    rw [quarter_fourth]
    exact hyperelliptic_hyperelliptic p
  right_inv p := by
    show quarter (GlobalReciprocal.hyperelliptic (quarter (quarter (quarter p)))) = p
    rw [hyperelliptic_commutes, quarter_fourth]
    exact hyperelliptic_hyperelliptic p
  continuous_toFun := quarter.continuous
  continuous_invFun := GlobalReciprocal.hyperelliptic.continuous.comp
    (quarter.continuous.comp (quarter.continuous.comp quarter.continuous))

theorem fixes_infinity : quarter infinity = infinity := by
  unfold infinity
  rw [restriction]
  congr 1
  apply Subtype.ext
  simp [affine, ambient]

/-- The quarter turn of the sphere marking. -/
def sphereAmbient (v : SphereMarking.Ambient) : SphereMarking.Ambient :=
  WithLp.toLp 2 ![-v 1, v 0, v 2]

theorem sphere_formula (z : ℂ) :
    BranchTrial.sphereX (I * z) = -BranchTrial.sphereY z ∧
    BranchTrial.sphereY (I * z) = BranchTrial.sphereX z ∧
    BranchTrial.sphereZ (I * z) = BranchTrial.sphereZ z := by
  simp [BranchTrial.sphereX, BranchTrial.sphereY, BranchTrial.sphereZ, Complex.normSq_mul,
    neg_div]

theorem sphere_surface (p : Space) :
    (SphereMarking.surface (quarter p) : SphereMarking.Ambient) =
      sphereAmbient (SphereMarking.surface p) := by
  rcases point_cases p with ⟨a,rfl⟩ | rfl
  · rw [restriction, SphereMarking.surface_first, SphereMarking.surface_first]
    have h := sphere_formula a.val.1
    ext j
    fin_cases j
    · simpa [affine, ambient, xfac, sphereAmbient] using h.1
    · simpa [affine, ambient, xfac, sphereAmbient] using h.2.1
    · simpa [affine, ambient, xfac, sphereAmbient] using h.2.2
  · rw [fixes_infinity, SphereMarking.surface_infinity]
    ext j
    fin_cases j <;> simp [sphereAmbient, SphereMarking.axis]

/-- On the trial coordinates (order Z, X, Y) the quarter turn is `(c₀, c₁, c₂) ↦ (c₀, −c₂, c₁)`. -/
theorem coordinate_law (p : Space) :
    SphereGeneratorAction.coordinates (quarter p) =
      ![SphereGeneratorAction.coordinates p 0, -SphereGeneratorAction.coordinates p 2,
        SphereGeneratorAction.coordinates p 1] := by
  unfold SphereGeneratorAction.coordinates
  rw [sphere_surface]
  ext n
  fin_cases n <;> simp [sphereAmbient]

end Bolza.GlobalQuarter

run_cmd do
  for n in [``Bolza.GlobalQuarter.zeta_sq, ``Bolza.GlobalQuarter.yfac_sq,
      ``Bolza.GlobalQuarter.xfac_pow_five, ``Bolza.GlobalQuarter.on_curve,
      ``Bolza.GlobalQuarter.overlap_forward, ``Bolza.GlobalQuarter.compatible,
      ``Bolza.GlobalQuarter.quarter, ``Bolza.GlobalQuarter.restriction,
      ``Bolza.GlobalQuarter.quarter_fourth, ``Bolza.GlobalQuarter.hyperelliptic_commutes,
      ``Bolza.GlobalQuarter.homeomorph, ``Bolza.GlobalQuarter.fixes_infinity,
      ``Bolza.GlobalQuarter.sphere_surface, ``Bolza.GlobalQuarter.coordinate_law] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.GlobalQuarter.zeta_sq
#print axioms Bolza.GlobalQuarter.yfac_sq
#print axioms Bolza.GlobalQuarter.xfac_pow_five
#print axioms Bolza.GlobalQuarter.on_curve
#print axioms Bolza.GlobalQuarter.overlap_forward
#print axioms Bolza.GlobalQuarter.compatible
#print axioms Bolza.GlobalQuarter.quarter
#print axioms Bolza.GlobalQuarter.restriction
#print axioms Bolza.GlobalQuarter.quarter_fourth
#print axioms Bolza.GlobalQuarter.hyperelliptic_commutes
#print axioms Bolza.GlobalQuarter.homeomorph
#print axioms Bolza.GlobalQuarter.fixes_infinity
#print axioms Bolza.GlobalQuarter.sphere_surface
#print axioms Bolza.GlobalQuarter.coordinate_law
