/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.QuadraticDifferential

@[expose] public section
noncomputable section
namespace Bolza.GlobalReciprocal
open Complex CategoryTheory CategoryTheory.Limits Topology
open scoped ContDiff
open GluedCurve CurveAtlas QuadraticDifferential

/-- Actual affine hyperelliptic involution, including the branch divisor. -/
def flip (p : Affine) : Affine := ⟨(p.val.1, -p.val.2), by
  change (-p.val.2) ^ 2 = p.val.1 ^ 5 - p.val.1
  simpa only [InfinityChart.curve, neg_sq] using p.property⟩

theorem flip_flip (p : Affine) : flip (flip p) = p := by
  apply Subtype.ext
  simp [flip]

theorem continuous_flip : Continuous flip :=
  ((continuous_fst.comp continuous_subtypeVal).prodMk
    (continuous_snd.comp continuous_subtypeVal).neg).subtype_mk _

def flipOverlap (p : affineOverlap) : affineOverlap := ⟨flip p.val, p.property⟩

theorem overlap_square (p : affineOverlap) :
    overlapHomeomorph (overlapHomeomorph p) = flipOverlap p := by
  apply Subtype.ext
  apply Subtype.ext
  exact CurveInversion.phased_lift_square p.val.val.1 p.val.val.2 p.property

theorem flip_backward (p : affineOverlap) :
    flipOverlap (overlapHomeomorph.symm p) = overlapHomeomorph p := by
  rw [← overlap_square, Homeomorph.apply_symm_apply]

/-- Reciprocal +i lift: swap copies, applying the hyperelliptic sign on the
first-copy input. The inverse gluing uses -i. -/
def piece (i : Bool) : C(Affine, Space) := if i then
  ⟨inclusion false, (inclusion_openEmbedding false).continuous⟩ else
  ⟨fun p => inclusion true (flip p), (inclusion_openEmbedding true).continuous.comp continuous_flip⟩

def morphism (i : Bool) : data.U i ⟶ TopCat.of Space := TopCat.ofHom (piece i)

set_option backward.isDefEq.respectTransparency false in
theorem compatible (q : Bool × Bool) :
    data.diagram.fst q ≫ morphism q.1 = data.diagram.snd q ≫ morphism q.2 := by
  obtain ⟨i, j⟩ := q
  cases i <;> cases j
  · ext p; rfl
  · ext p
    change inclusion true (flip p.val) = inclusion false (overlapHomeomorph p).val
    have h := glued_overlap (overlapHomeomorph p)
    rw [overlap_square] at h
    exact h.symm
  · ext p
    change inclusion false p.val = inclusion true (flip (overlapHomeomorph.symm p).val)
    have h := glued_overlap p
    have he := congrArg (fun a : affineOverlap => inclusion true a.val) (flip_backward p)
    exact h.trans he.symm
  · ext p; rfl

def descended : data.glued ⟶ TopCat.of Space :=
  Multicoequalizer.desc data.diagram (TopCat.of Space) morphism compatible

/-- A continuous actual compact-curve map, not just a rational affine formula. -/
def reciprocal : C(Space, Space) := descended.hom

set_option backward.isDefEq.respectTransparency false in
theorem restriction (i : Bool) (p : Affine) : reciprocal (inclusion i p) = piece i p := by
  have h := Multicoequalizer.π_desc data.diagram (TopCat.of Space) morphism compatible i
  exact ConcreteCategory.congr_hom h p

theorem restriction_first (p : Affine) :
    reciprocal (inclusion false p) = inclusion true (flip p) := by rw [restriction]; rfl

theorem restriction_second (p : Affine) :
    reciprocal (inclusion true p) = inclusion false p := by rw [restriction]; rfl

/-- On the actual nonzero first-copy locus this is precisely the corrected +i lift. -/
theorem affine_formula (p : affineOverlap) :
    reciprocal (inclusion false p.val) = inclusion false (overlapHomeomorph p).val := by
  rw [restriction_first]
  have h := glued_overlap (overlapHomeomorph p)
  rw [overlap_square] at h
  exact h.symm

def hyperelliptic : C(Space, Space) := reciprocal.comp reciprocal

theorem square_restriction (i : Bool) (p : Affine) :
    hyperelliptic (inclusion i p) = inclusion i (flip p) := by
  cases i <;> change reciprocal (reciprocal _) = _
  · rw [restriction_first, restriction_second]
  · rw [restriction_second, restriction_first]

theorem fourth (p : Space) : reciprocal (reciprocal (reciprocal (reciprocal p))) = p := by
  obtain ⟨i, a, rfl⟩ := inclusion_cover p
  change hyperelliptic (hyperelliptic (inclusion i a)) = inclusion i a
  rw [square_restriction, square_restriction, flip_flip]

/-- The reciprocal lift is an actual homeomorphism of the glued compact curve. -/
def homeomorph : Space ≃ₜ Space where
  toFun := reciprocal
  invFun := fun p => reciprocal (reciprocal (reciprocal p))
  left_inv := fourth
  right_inv := fourth
  continuous_toFun := reciprocal.continuous
  continuous_invFun := reciprocal.continuous.comp (reciprocal.continuous.comp reciprocal.continuous)

def origin : Space := inclusion false ⟨(0, 0), by norm_num [InfinityChart.curve]⟩

theorem exchanges_origin_infinity : reciprocal origin = infinity ∧ reciprocal infinity = origin := by
  constructor
  · rw [origin, restriction_first]
    unfold infinity
    congr 1
    apply Subtype.ext
    simp [flip]
  · exact restriction_second _

/-- The square is genuinely nontrivial at an actual nonbranch curve point. -/
theorem square_ne_identity : ∃ p : Space, hyperelliptic p ≠ p := by
  obtain ⟨p, hx, _⟩ := GluedCurve.overlap_model
  refine ⟨inclusion false p.val, ?_⟩
  rw [square_restriction]
  intro h
  have hy := congrArg (fun a : Affine => a.val.2) (inclusion_injective false h)
  change -p.val.val.2 = p.val.val.2 at hy
  have hz : p.val.val.2 = 0 := by linear_combination -hy / 2
  have hc := p.val.property
  change p.val.val.2 ^ 2 = p.val.val.1 ^ 5 - p.val.val.1 at hc
  norm_num [hx, hz] at hc

/-- Regular source weight in either actual affine copy. -/
def sourceWeight (n : Fin 3) (i : Bool) (x : ℂ) : ℂ :=
  ![weight 0 i x - weight 2 i x, I * (weight 0 i x + weight 2 i x), 2 * weight 1 i x] n

/-- Polynomial affine representative of the actual source quadratic on
ambient tangent representatives. No division by y is used. -/
def regularSource (n : Fin 3) (i : Bool) (p u v : ℂ × ℂ) : ℂ :=
  sourceWeight n i p.1 * residue p.1 p.2 u.1 u.2 * residue p.1 p.2 v.1 v.2

def ambientFlip (p : ℂ × ℂ) : ℂ × ℂ := (p.1, -p.2)

theorem residue_flip (p u : ℂ × ℂ) :
    residue p.1 (-p.2) u.1 (-u.2) = -residue p.1 p.2 u.1 u.2 := by
  unfold residue
  ring

theorem regularSource_flip (n : Fin 3) (i : Bool) (p u v : ℂ × ℂ) :
    regularSource n i (ambientFlip p) (ambientFlip u) (ambientFlip v) = regularSource n i p u v := by
  dsimp only [regularSource, ambientFlip]
  rw [residue_flip p u, residue_flip p v]
  ring

theorem sourceWeight_swap (n : Fin 3) (i : Bool) (x : ℂ) :
    sourceWeight n (!i) x = (Octahedral.charX n : ℂ) * sourceWeight n i x := by
  cases i <;> fin_cases n <;> norm_num [sourceWeight, weight, Octahedral.charX] <;> ring

/-- The actual reciprocal map has these polynomial representatives between
the copies. This formula stays defined at zero and infinity. -/
def ambientReciprocal (i : Bool) (p : ℂ × ℂ) : ℂ × ℂ := if i then p else ambientFlip p

theorem regularSource_reciprocal (n : Fin 3) (i : Bool) (p u v : ℂ × ℂ) :
    regularSource n (!i) (ambientReciprocal i p) (ambientReciprocal i u) (ambientReciprocal i v) =
      (Octahedral.charX n : ℂ) * regularSource n i p u v := by
  cases i
  · change regularSource n true (ambientFlip p) (ambientFlip u) (ambientFlip v) = _
    rw [regularSource_flip]
    unfold regularSource
    have h := sourceWeight_swap n false p.1
    change sourceWeight n true p.1 = _ at h
    rw [h]
    ring
  · change regularSource n false p u v = _
    unfold regularSource
    have h := sourceWeight_swap n true p.1
    change sourceWeight n false p.1 = _ at h
    rw [h]
    ring

theorem residue_scale (p u : ℂ × ℂ) (z : ℂ) :
    residue p.1 p.2 (u.1 * z) (u.2 * z) = residue p.1 p.2 u.1 u.2 * z := by
  unfold residue
  ring

/-- These are derivatives of the actual analytic parameter functions. -/
def parameterVelocity (k : Kind) (w z : ℂ) : ℂ × ℂ := (deriv (X k) w * z, deriv (Y k) w * z)

/-- The regular polynomial representative is exactly the previously checked
actual analytic source coefficient on chart parameter tangent vectors. -/
theorem regularSource_parameter (n : Fin 3) (i : Bool) (k : Kind) (w z t : ℂ) :
    regularSource n i (parameter k w) (parameterVelocity k w z) (parameterVelocity k w t) =
      sourceCoefficient n i k w * z * t := by
  have he (r : ℂ) : residue (X k w) (Y k w) (deriv (X k) w * r) (deriv (Y k) w * r) = alpha k w * r :=
    residue_scale (parameter k w) (deriv (X k) w, deriv (Y k) w) r
  change sourceWeight n i (X k w) * residue (X k w) (Y k w) _ _ * residue (X k w) (Y k w) _ _ = _
  dsimp only [parameterVelocity]
  rw [he, he]
  fin_cases n <;> simp [sourceWeight, sourceCoefficient, coefficient] <;> ring

/-- The actual copywise affine representative used by the global map. -/
def affineReciprocal (i : Bool) (p : Affine) : Affine := if i then p else flip p

theorem affineReciprocal_val (i : Bool) (p : Affine) :
    (affineReciprocal i p).val = ambientReciprocal i p.val := by cases i <;> rfl

theorem restriction_copies (i : Bool) (p : Affine) :
    reciprocal (inclusion i p) = inclusion (!i) (affineReciprocal i p) := by
  cases i
  · exact restriction_first p
  · exact restriction_second p

theorem ambient_analytic (i : Bool) (p : ℂ × ℂ) : ContDiffAt ℂ ω (ambientReciprocal i) p := by
  cases i
  · exact contDiffAt_fst.prodMk contDiffAt_snd.neg
  · exact contDiffAt_id

/-- Source target plus actual target membership, retaining the precise domain. -/
def coordinateDomain (i : Bool) (k l : Kind) : Set ℂ :=
  {w | w ∈ (chart i k).target ∧ reciprocal ((chart i k).symm w) ∈ (chart (!i) l).source}

def coordinateMap (i : Bool) (k l : Kind) (w : ℂ) : ℂ :=
  chart (!i) l (reciprocal ((chart i k).symm w))

theorem coordinateDomain_open (i : Bool) (k l : Kind) : IsOpen (coordinateDomain i k l) := by
  apply isOpen_iff_mem_nhds.mpr
  intro w hw
  have hc : ContinuousAt (fun z => reciprocal ((chart i k).symm z)) w :=
    reciprocal.continuous.continuousAt.comp
      ((chart i k).continuousOn_symm.continuousAt ((chart i k).open_target.mem_nhds hw.1))
  exact Filter.inter_mem ((chart i k).open_target.mem_nhds hw.1)
    (hc.eventually ((chart (!i) l).open_source.mem_nhds hw.2))

theorem coordinate_data (i : Bool) (k l : Kind) (w : ℂ) (hw : w ∈ coordinateDomain i k l) :
    w ∈ parameters k ∧ ∃ b : Affine, b ∈ locus l ∧
      inclusion (!i) b = reciprocal ((chart i k).symm w) ∧
      b.val = ambientReciprocal i (parameter k w) := by
  have hw0 : w ∈ parameters k := by
    have h := hw.1
    change w ∈ (chart i k).target at h
    rwa [chart_target] at h
  obtain ⟨b, hb, he⟩ := (show reciprocal ((chart i k).symm w) ∈ inclusion (!i) '' locus l by
    rw [← chart_source]; exact hw.2)
  let a : Affine := ⟨parameter k w, parameter_on_curve k w hw0⟩
  have hR : reciprocal ((chart i k).symm w) = inclusion (!i) (affineReciprocal i a) := by
    rw [chart_inverse i k w hw0]
    exact restriction_copies i a
  have hab := inclusion_injective (!i) (he.trans hR)
  exact ⟨hw0, b, hb, he, (congrArg Subtype.val hab).trans (affineReciprocal_val i a)⟩

theorem coordinate_formula (i : Bool) (k l : Kind) (w : ℂ) (hw : w ∈ coordinateDomain i k l) :
    coordinateMap i k l w = coordinate l (ambientReciprocal i (parameter k w)) := by
  obtain ⟨_, b, hb, he, hv⟩ := coordinate_data i k l w hw
  unfold coordinateMap
  rw [← he, chart_apply]
  exact (affine_at l ⟨b, hb⟩).trans (congrArg (coordinate l) hv)

/-- Actual analytic coordinate expression on its exact open domain. -/
theorem coordinate_analytic (i : Bool) (k l : Kind) :
    ContDiffOn ℂ ω (coordinateMap i k l) (coordinateDomain i k l) := by
  have h : ContDiffOn ℂ ω (fun z => coordinate l (ambientReciprocal i (parameter k z)))
      (coordinateDomain i k l) := by
    intro w hw
    obtain ⟨hw0, b, hb, _, hv⟩ := coordinate_data i k l w hw
    have hc := analytic_coordinate l b hb
    rw [hv] at hc
    exact (ContDiffAt.comp (g := coordinate l) (f := fun z => ambientReciprocal i (parameter k z)) w hc
      (ContDiffAt.comp (g := ambientReciprocal i) (f := parameter k) w
        (ambient_analytic i (parameter k w)) (analytic_parameter k w hw0))).contDiffWithinAt
  exact h.congr (fun w hw => coordinate_formula i k l w hw)

theorem coordinate_parameter (i : Bool) (k l : Kind) (w : ℂ) (hw : w ∈ coordinateDomain i k l) :
    parameter l (coordinateMap i k l w) = ambientReciprocal i (parameter k w) := by
  obtain ⟨_, b, hb, he, hv⟩ := coordinate_data i k l w hw
  have ht : coordinateMap i k l w = coordinate l b.val := by
    unfold coordinateMap
    rw [← he, chart_apply]
    exact affine_at l ⟨b, hb⟩
  rw [ht, reconstruct l b hb, hv]

theorem coordinate_derivatives (i : Bool) (k l : Kind) (w : ℂ) (hw : w ∈ coordinateDomain i k l) :
    parameterVelocity l (coordinateMap i k l w) (deriv (coordinateMap i k l) w) =
      ambientReciprocal i (parameterVelocity k w 1) := by
  let T := coordinateMap i k l
  have hd : DifferentiableAt ℂ T w :=
    (((coordinate_analytic i k l).differentiableOn (by simp)) w hw).differentiableAt
      ((coordinateDomain_open i k l).mem_nhds hw)
  have ht : T w ∈ parameters l := by
    have h := (chart (!i) l).map_source hw.2
    rwa [chart_target] at h
  have hx := ((analytic_X k w (coordinate_data i k l w hw).1).differentiableAt (by simp)).hasDerivAt
  have hy := ((analytic_Y k w (coordinate_data i k l w hw).1).differentiableAt (by simp)).hasDerivAt
  have hlx := (((analytic_X l (T w) ht).differentiableAt (by simp)).hasDerivAt).comp w hd.hasDerivAt
  have hly := (((analytic_Y l (T w) ht).differentiableAt (by simp)).hasDerivAt).comp w hd.hasDerivAt
  have hE : (fun z => parameter l (T z)) =ᶠ[𝓝 w]
      (fun z => ambientReciprocal i (parameter k z)) := by
    filter_upwards [(coordinateDomain_open i k l).mem_nhds hw] with z hz
    exact coordinate_parameter i k l z hz
  have hX : (fun z => X l (T z)) =ᶠ[𝓝 w] X k := by
    filter_upwards [hE] with z hz
    cases i <;> simpa [X, ambientReciprocal, ambientFlip] using congrArg Prod.fst hz
  have hex := hlx.unique (hx.congr_of_eventuallyEq hX)
  apply Prod.ext
  · cases i <;> simpa [parameterVelocity, ambientReciprocal, ambientFlip] using hex
  · cases i
    · have hY : (fun z => Y l (T z)) =ᶠ[𝓝 w] (fun z => -Y k z) := by
        filter_upwards [hE] with z hz
        simpa [Y, ambientReciprocal, ambientFlip] using congrArg Prod.snd hz
      have hey := hly.unique (hy.neg.congr_of_eventuallyEq hY)
      simpa [parameterVelocity, ambientReciprocal, ambientFlip] using hey
    · have hY : (fun z => Y l (T z)) =ᶠ[𝓝 w] Y k := by
        filter_upwards [hE] with z hz
        simpa [Y, ambientReciprocal] using congrArg Prod.snd hz
      have hey := hly.unique (hy.congr_of_eventuallyEq hY)
      simpa [parameterVelocity, ambientReciprocal] using hey

/-- The actual source pullback character with the actual derivative of the
global reciprocal map in analytic chart coordinates, including branch points. -/
theorem source_pullback (n : Fin 3) (i : Bool) (k l : Kind) (w : ℂ)
    (hw : w ∈ coordinateDomain i k l) :
    sourceCoefficient n (!i) l (coordinateMap i k l w) * deriv (coordinateMap i k l) w ^ 2 =
      (Octahedral.charX n : ℂ) * sourceCoefficient n i k w := by
  have h := regularSource_parameter n (!i) l (coordinateMap i k l w)
    (deriv (coordinateMap i k l) w) (deriv (coordinateMap i k l) w)
  rw [coordinate_parameter i k l w hw, coordinate_derivatives i k l w hw,
    regularSource_reciprocal, regularSource_parameter] at h
  simpa only [mul_one, pow_two, mul_assoc] using h.symm

/-- In the genuine zero/infinity branch charts the reciprocal coordinate
is minus the parameter, retaining the correct hyperelliptic phase. -/
theorem zero_coordinate_formula (w : ℂ) (hw : w ∈ coordinateDomain false .zero .zero) :
    coordinateMap false .zero .zero w = -w := by
  rw [coordinate_formula false .zero .zero w hw]
  change -(I * w * BranchChart.unitRoot (w ^ 2)) / (I * BranchChart.unitRoot (w ^ 2)) = -w
  field_simp [I_ne_zero, BranchChart.unitRoot_nonzero]

/-- A genuine global zero-to-infinity chart model with its actual derivative. -/
theorem zero_coordinate_model :
    0 ∈ coordinateDomain false .zero .zero ∧ coordinateMap false .zero .zero 0 = 0 ∧
      deriv (coordinateMap false .zero .zero) 0 = -1 := by
  have hw : (0 : ℂ) ∈ coordinateDomain false .zero .zero := by
    constructor
    · rw [chart_target]
      exact BranchChart.zero_in_domain
    · have he : reciprocal ((chart false .zero).symm 0) = infinity := by
        rw [chart_inverse false .zero 0 BranchChart.zero_in_domain, restriction_first]
        unfold infinity
        congr 1
        apply Subtype.ext
        simp [flip, parameter, BranchChart.parametrization]
      rw [he]
      exact infinity_chart
  refine ⟨hw, ?_, ?_⟩
  · simpa using zero_coordinate_formula 0 hw
  · have he : (fun w : ℂ => -w) =ᶠ[𝓝 (0 : ℂ)] coordinateMap false .zero .zero := by
      filter_upwards [(coordinateDomain_open false .zero .zero).mem_nhds hw] with w hw'
      exact (zero_coordinate_formula w hw').symm
    exact ((hasDerivAt_id (0 : ℂ)).neg.congr_of_eventuallyEq he.symm).deriv

/-- In particular the source law is evaluated on actual nonzero branch
coefficients, not only where y is nonzero. -/
theorem branch_source_model :
    regularSource 0 true (ambientReciprocal false (parameter .zero 0))
      (ambientReciprocal false (parameterVelocity .zero 0 1))
      (ambientReciprocal false (parameterVelocity .zero 0 1)) = -4 := by
  have h := regularSource_reciprocal 0 false (parameter .zero 0)
    (parameterVelocity .zero 0 1) (parameterVelocity .zero 0 1)
  change regularSource 0 true _ _ _ = _ at h
  rw [h, regularSource_parameter]
  have h2 := coefficient_zero 2 0 BranchChart.zero_in_domain
  norm_num [BranchChart.unitRoot_zero] at h2
  norm_num [Octahedral.charX, sourceCoefficient, QuadraticDifferential.branch_models.1, h2]

end Bolza.GlobalReciprocal
