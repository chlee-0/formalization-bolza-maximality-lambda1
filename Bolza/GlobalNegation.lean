/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.GlobalReciprocal

@[expose] public section
noncomputable section
namespace Bolza.GlobalNegation
open Complex CategoryTheory CategoryTheory.Limits Topology
open scoped ContDiff
open GluedCurve CurveAtlas QuadraticDifferential
open GlobalReciprocal (regularSource sourceWeight parameterVelocity regularSource_parameter)

/-- Opposite copy phases are forced by the actual +i and -i infinity gluing. -/
def phase (i : Bool) : ℂ := if i then -I else I

theorem phase_square (i : Bool) : phase i ^ 2 = -1 := by cases i <;> norm_num [phase]

def ambient (i : Bool) (p : ℂ × ℂ) : ℂ × ℂ := (-p.1, phase i * p.2)

theorem on_curve (i : Bool) (p : Affine) : InfinityChart.curve (ambient i p.val) := by
  change (phase i * p.val.2) ^ 2 = (-p.val.1) ^ 5 - (-p.val.1)
  rw [mul_pow, phase_square]
  have hc : p.val.2 ^ 2 = p.val.1 ^ 5 - p.val.1 := p.property
  rw [hc]
  ring

def affine (i : Bool) (p : Affine) : Affine := ⟨ambient i p.val, on_curve i p⟩

theorem ambient_analytic (i : Bool) (p : ℂ × ℂ) : ContDiffAt ℂ ω (ambient i) p :=
  contDiffAt_fst.neg.prodMk (contDiffAt_const.mul contDiffAt_snd)

theorem continuous_affine (i : Bool) : Continuous (affine i) :=
  ((continuous_fst.comp continuous_subtypeVal).neg.prodMk
    (continuous_const.mul (continuous_snd.comp continuous_subtypeVal))).subtype_mk _

def affineOverlapMap (i : Bool) (p : affineOverlap) : affineOverlap :=
  ⟨affine i p.val, neg_ne_zero.mpr p.property⟩

theorem overlap_forward (p : affineOverlap) :
    overlapHomeomorph (affineOverlapMap false p) = affineOverlapMap true (overlapHomeomorph p) := by
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · change 1 / (-p.val.val.1) = -(1 / p.val.val.1)
    simp
  · change I * (I * p.val.val.2) / (-p.val.val.1) ^ 3 =
      (-I) * (I * p.val.val.2 / p.val.val.1 ^ 3)
    field_simp [p.property]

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

/-- The actual global lift of x -> -x on the glued compact curve. -/
def negation : C(Space, Space) := descended.hom

set_option backward.isDefEq.respectTransparency false in
theorem restriction (i : Bool) (p : Affine) : negation (inclusion i p) = inclusion i (affine i p) := by
  have h := Multicoequalizer.π_desc data.diagram (TopCat.of Space) morphism compatible i
  exact ConcreteCategory.congr_hom h p

theorem affine_square (i : Bool) (p : Affine) : affine i (affine i p) = GlobalReciprocal.flip p := by
  apply Subtype.ext
  apply Prod.ext
  · simp [affine, ambient, GlobalReciprocal.flip]
  · change phase i * (phase i * p.val.2) = -p.val.2
    rw [← mul_assoc, ← pow_two, phase_square]
    ring

theorem square (p : Space) : negation (negation p) = GlobalReciprocal.hyperelliptic p := by
  obtain ⟨i,a,rfl⟩ := inclusion_cover p
  rw [restriction, restriction, affine_square, GlobalReciprocal.square_restriction]

theorem fourth (p : Space) : negation (negation (negation (negation p))) = p := by
  rw [square, square]
  exact GlobalReciprocal.fourth p

def homeomorph : Space ≃ₜ Space where
  toFun := negation
  invFun := fun p => negation (negation (negation p))
  left_inv := fourth
  right_inv := fourth
  continuous_toFun := negation.continuous
  continuous_invFun := negation.continuous.comp (negation.continuous.comp negation.continuous)

theorem fixes_branch_ends : negation GlobalReciprocal.origin = GlobalReciprocal.origin ∧ negation infinity = infinity := by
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

theorem square_ne_identity : ∃ p : Space, negation (negation p) ≠ p := by
  obtain ⟨p,hp⟩ := GlobalReciprocal.square_ne_identity
  exact ⟨p, by rwa [square]⟩

/-- The two global lifts commute only up to the actual hyperelliptic sign. -/
theorem reciprocal_relation (p : Space) :
    GlobalReciprocal.reciprocal (negation p) =
      GlobalReciprocal.hyperelliptic (negation (GlobalReciprocal.reciprocal p)) := by
  obtain ⟨i,a,rfl⟩ := inclusion_cover p
  cases i
  · rw [restriction, GlobalReciprocal.restriction_first, GlobalReciprocal.restriction_first,
      restriction, GlobalReciprocal.square_restriction]
    apply congrArg (inclusion true)
    apply Subtype.ext
    simp [affine, ambient, phase, GlobalReciprocal.flip]
  · rw [restriction, GlobalReciprocal.restriction_second, GlobalReciprocal.restriction_second,
      restriction, GlobalReciprocal.square_restriction]
    apply congrArg (inclusion false)
    apply Subtype.ext
    simp [affine, ambient, phase, GlobalReciprocal.flip]

/-- The regular dx/y residue transforms without any division by y, including
actual branch tangent representatives. -/
theorem residue_action (i : Bool) (p u : ℂ × ℂ) :
    residue (-p.1) (phase i * p.2) (-u.1) (phase i * u.2) = phase i * residue p.1 p.2 u.1 u.2 := by
  unfold residue bezoutA bezoutC
  ring

theorem sourceWeight_action (n : Fin 3) (i : Bool) (x : ℂ) :
    -sourceWeight n i (-x) = (Octahedral.charZ n : ℂ) * sourceWeight n i x := by
  cases i <;> fin_cases n <;> norm_num [sourceWeight, weight, Octahedral.charZ]

theorem regularSource_action (n : Fin 3) (i : Bool) (p u v : ℂ × ℂ) :
    regularSource n i (ambient i p) (ambient i u) (ambient i v) =
      (Octahedral.charZ n : ℂ) * regularSource n i p u v := by
  have he : regularSource n i (ambient i p) (ambient i u) (ambient i v) =
      sourceWeight n i (-p.1) * phase i ^ 2 * residue p.1 p.2 u.1 u.2 * residue p.1 p.2 v.1 v.2 := by
    dsimp only [regularSource, ambient]
    rw [residue_action i p u, residue_action i p v]
    ring
  rw [he, phase_square]
  calc
    _ = (-sourceWeight n i (-p.1)) * residue p.1 p.2 u.1 u.2 * residue p.1 p.2 v.1 v.2 := by ring
    _ = _ := by rw [sourceWeight_action]; unfold regularSource; ring

/-- Source target plus actual target membership, retaining the precise domain. -/
def coordinateDomain (i : Bool) (k l : Kind) : Set ℂ :=
  {w | w ∈ (chart i k).target ∧ negation ((chart i k).symm w) ∈ (chart i l).source}

def coordinateMap (i : Bool) (k l : Kind) (w : ℂ) : ℂ :=
  chart i l (negation ((chart i k).symm w))

theorem coordinateDomain_open (i : Bool) (k l : Kind) : IsOpen (coordinateDomain i k l) := by
  apply isOpen_iff_mem_nhds.mpr
  intro w hw
  have hc : ContinuousAt (fun z => negation ((chart i k).symm z)) w :=
    negation.continuous.continuousAt.comp
      ((chart i k).continuousOn_symm.continuousAt ((chart i k).open_target.mem_nhds hw.1))
  exact Filter.inter_mem ((chart i k).open_target.mem_nhds hw.1)
    (hc.eventually ((chart i l).open_source.mem_nhds hw.2))

theorem coordinate_data (i : Bool) (k l : Kind) (w : ℂ) (hw : w ∈ coordinateDomain i k l) :
    w ∈ parameters k ∧ ∃ b : Affine, b ∈ locus l ∧
      inclusion i b = negation ((chart i k).symm w) ∧
      b.val = ambient i (parameter k w) := by
  have hw0 : w ∈ parameters k := by
    have h := hw.1
    change w ∈ (chart i k).target at h
    rwa [chart_target] at h
  obtain ⟨b, hb, he⟩ := (show negation ((chart i k).symm w) ∈ inclusion i '' locus l by
    rw [← chart_source]; exact hw.2)
  let a : Affine := ⟨parameter k w, parameter_on_curve k w hw0⟩
  have hR : negation ((chart i k).symm w) = inclusion i (affine i a) := by
    rw [chart_inverse i k w hw0]
    exact restriction i a
  have hab := inclusion_injective i (he.trans hR)
  exact ⟨hw0, b, hb, he, congrArg Subtype.val hab⟩

theorem coordinate_formula (i : Bool) (k l : Kind) (w : ℂ) (hw : w ∈ coordinateDomain i k l) :
    coordinateMap i k l w = coordinate l (ambient i (parameter k w)) := by
  obtain ⟨_, b, hb, he, hv⟩ := coordinate_data i k l w hw
  unfold coordinateMap
  rw [← he, chart_apply]
  exact (affine_at l ⟨b, hb⟩).trans (congrArg (coordinate l) hv)

/-- Actual analytic coordinate expression on its exact open domain. -/
theorem coordinate_analytic (i : Bool) (k l : Kind) :
    ContDiffOn ℂ ω (coordinateMap i k l) (coordinateDomain i k l) := by
  have h : ContDiffOn ℂ ω (fun z => coordinate l (ambient i (parameter k z)))
      (coordinateDomain i k l) := by
    intro w hw
    obtain ⟨hw0, b, hb, _, hv⟩ := coordinate_data i k l w hw
    have hc := analytic_coordinate l b hb
    rw [hv] at hc
    exact (ContDiffAt.comp (g := coordinate l) (f := fun z => ambient i (parameter k z)) w hc
      (ContDiffAt.comp (g := ambient i) (f := parameter k) w
        (ambient_analytic i (parameter k w)) (analytic_parameter k w hw0))).contDiffWithinAt
  exact h.congr (fun w hw => coordinate_formula i k l w hw)

theorem coordinate_parameter (i : Bool) (k l : Kind) (w : ℂ) (hw : w ∈ coordinateDomain i k l) :
    parameter l (coordinateMap i k l w) = ambient i (parameter k w) := by
  obtain ⟨_, b, hb, he, hv⟩ := coordinate_data i k l w hw
  have ht : coordinateMap i k l w = coordinate l b.val := by
    unfold coordinateMap
    rw [← he, chart_apply]
    exact affine_at l ⟨b, hb⟩
  rw [ht, reconstruct l b hb, hv]

theorem coordinate_derivatives (i : Bool) (k l : Kind) (w : ℂ) (hw : w ∈ coordinateDomain i k l) :
    parameterVelocity l (coordinateMap i k l w) (deriv (coordinateMap i k l) w) =
      ambient i (parameterVelocity k w 1) := by
  let T := coordinateMap i k l
  have hd : DifferentiableAt ℂ T w :=
    (((coordinate_analytic i k l).differentiableOn (by simp)) w hw).differentiableAt
      ((coordinateDomain_open i k l).mem_nhds hw)
  have ht : T w ∈ parameters l := by
    have h := (chart i l).map_source hw.2
    rwa [chart_target] at h
  have hx := ((analytic_X k w (coordinate_data i k l w hw).1).differentiableAt (by simp)).hasDerivAt
  have hy := ((analytic_Y k w (coordinate_data i k l w hw).1).differentiableAt (by simp)).hasDerivAt
  have hlx := (((analytic_X l (T w) ht).differentiableAt (by simp)).hasDerivAt).comp w hd.hasDerivAt
  have hly := (((analytic_Y l (T w) ht).differentiableAt (by simp)).hasDerivAt).comp w hd.hasDerivAt
  have hE : (fun z => parameter l (T z)) =ᶠ[𝓝 w]
      (fun z => ambient i (parameter k z)) := by
    filter_upwards [(coordinateDomain_open i k l).mem_nhds hw] with z hz
    exact coordinate_parameter i k l z hz
  have hX : (fun z => X l (T z)) =ᶠ[𝓝 w] (fun z => -X k z) := by
    filter_upwards [hE] with z hz
    exact congrArg Prod.fst hz
  have hY : (fun z => Y l (T z)) =ᶠ[𝓝 w] (fun z => phase i * Y k z) := by
    filter_upwards [hE] with z hz
    exact congrArg Prod.snd hz
  have hex := hlx.unique (hx.neg.congr_of_eventuallyEq hX)
  have hey := hly.unique ((hy.const_mul (phase i)).congr_of_eventuallyEq hY)
  apply Prod.ext
  · simpa [parameterVelocity, ambient] using hex
  · simpa [parameterVelocity, ambient] using hey

/-- The actual source pullback character with the actual derivative of the
global negation map in analytic chart coordinates, including branch points. -/
theorem source_pullback (n : Fin 3) (i : Bool) (k l : Kind) (w : ℂ)
    (hw : w ∈ coordinateDomain i k l) :
    sourceCoefficient n i l (coordinateMap i k l w) * deriv (coordinateMap i k l) w ^ 2 =
      (Octahedral.charZ n : ℂ) * sourceCoefficient n i k w := by
  have h := regularSource_parameter n i l (coordinateMap i k l w)
    (deriv (coordinateMap i k l) w) (deriv (coordinateMap i k l) w)
  rw [coordinate_parameter i k l w hw, coordinate_derivatives i k l w hw,
    regularSource_action, regularSource_parameter] at h
  simpa only [mul_one, pow_two, mul_assoc] using h.symm

/-- A genuine branch-chart model: the two actual derivatives are +i and -i. -/
theorem zero_coordinate_model (i : Bool) :
    0 ∈ coordinateDomain i .zero .zero ∧ coordinateMap i .zero .zero 0 = 0 ∧
      deriv (coordinateMap i .zero .zero) 0 = phase i := by
  have hw : (0 : ℂ) ∈ coordinateDomain i .zero .zero := by
    constructor
    · rw [chart_target]
      exact BranchChart.zero_in_domain
    · rw [chart_inverse i .zero 0 BranchChart.zero_in_domain, restriction, chart_source]
      refine ⟨affine i ⟨parameter .zero 0, parameter_on_curve .zero 0 BranchChart.zero_in_domain⟩, ?_, rfl⟩
      change (-(0 : ℂ) ^ 2) ∈ BranchChart.baseDomain
      simp [BranchChart.baseDomain]
  have hz : coordinateMap i .zero .zero 0 = 0 := by
    rw [coordinate_formula i .zero .zero 0 hw]
    simp [ambient, parameter, coordinate, BranchChart.parametrization, BranchChart.coordinate]
  refine ⟨hw, hz, ?_⟩
  have ha := alpha_dy .zero 0 BranchChart.zero_in_domain
  rw [alpha_zero 0 BranchChart.zero_in_domain] at ha
  change (-2 * I / BranchChart.unitRoot (0 ^ 2)) * (5 * (0 ^ 2) ^ 4 - 1) =
    2 * deriv (Y .zero) 0 at ha
  norm_num [BranchChart.unitRoot_zero] at ha
  have hy : deriv (Y .zero) 0 = I := ha.symm
  have h := congrArg Prod.snd (coordinate_derivatives i .zero .zero 0 hw)
  change deriv (Y .zero) (coordinateMap i .zero .zero 0) * deriv (coordinateMap i .zero .zero) 0 =
    phase i * (deriv (Y .zero) 0 * 1) at h
  rw [hz, hy, mul_one] at h
  apply mul_left_cancel₀ I_ne_zero
  exact h.trans (mul_comm _ _)

/-- Actual noncommutation, detected using the previously constructed genuine
nonbranch point and the actual homeomorphism inverses. -/
theorem noncommuting_model : ∃ p : Space,
    GlobalReciprocal.reciprocal (negation p) ≠ negation (GlobalReciprocal.reciprocal p) := by
  obtain ⟨q,hq⟩ := GlobalReciprocal.square_ne_identity
  let p := GlobalReciprocal.homeomorph.symm (homeomorph.symm q)
  have hp : negation (GlobalReciprocal.reciprocal p) = q := by
    change homeomorph (GlobalReciprocal.homeomorph (GlobalReciprocal.homeomorph.symm (homeomorph.symm q))) = q
    rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  refine ⟨p, ?_⟩
  intro h
  rw [reciprocal_relation, hp] at h
  exact hq h

end Bolza.GlobalNegation
