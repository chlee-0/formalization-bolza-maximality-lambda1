/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotient
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

@[expose] public section
noncomputable section
namespace Bolza.BranchProjection
open Complex Topology Filter MeasureTheory
open scoped ENNReal ComplexConjugate
open GluedCurve CurveAtlas
open HyperellipticQuotient

/-- The actual affine base coordinate. -/
def affineX (p : Affine) : ℂ := p.val.1

theorem affineX_continuous : Continuous affineX := continuous_fst.comp continuous_subtypeVal

/-- The actual curve equation bounds both coordinates above a bounded x set. -/
theorem bounded_y (p : Affine) (R : ℝ) (hR : 1 ≤ R) (hx : ‖affineX p‖ ≤ R) :
    ‖p.val.2‖ ≤ R ^ 5 + R + 1 := by
  have hc : ‖p.val.2‖ ^ 2 = ‖p.val.1 ^ 5 - p.val.1‖ := by
    rw [← p.property, norm_pow]
  have ht := norm_sub_le (p.val.1 ^ 5) p.val.1
  rw [norm_pow] at ht
  have hp := pow_le_pow_left₀ (norm_nonneg (affineX p)) hx 5
  have hRp : 0 ≤ R := by linarith
  have hR5 : 0 ≤ R ^ 5 := pow_nonneg hRp _
  change ‖p.val.1‖ ≤ R at hx
  change ‖p.val.1‖ ^ 5 ≤ R ^ 5 at hp
  nlinarith [norm_nonneg p.val.2]

/-- Properness of the actual affine projection: compact preimages are proved,
not inferred just from finite fibers. -/
theorem affineX_compact_preimage (K : Set ℂ) (hK : IsCompact K) :
    IsCompact (affineX ⁻¹' K) := by
  obtain ⟨R₀, hR₀⟩ := (hK.image continuous_norm).bddAbove
  let R := max 1 R₀
  have hR : 1 ≤ R := le_max_left _ _
  have hx (p : Affine) (hp : affineX p ∈ K) : ‖affineX p‖ ≤ R :=
    (hR₀ ⟨affineX p, hp, rfl⟩).trans (le_max_right _ _)
  have him : (Subtype.val '' (affineX ⁻¹' K) : Set (ℂ × ℂ)) =
      {p | InfinityChart.curve p ∧ p.1 ∈ K} := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨q.property, hq⟩
    · rintro ⟨hp, hx⟩; exact ⟨⟨p, hp⟩, hx, rfl⟩
  rw [Subtype.isCompact_iff, him]
  have hb := (isCompact_closedBall (0 : ℂ) R).prod
    (isCompact_closedBall (0 : ℂ) (R ^ 5 + R + 1))
  apply hb.of_isClosed_subset (CurveTopology.curve_closed.inter (hK.isClosed.preimage continuous_fst))
  intro p hp
  have hxp : ‖affineX ⟨p, hp.1⟩‖ ≤ R := hx ⟨p, hp.1⟩ hp.2
  have hyp := bounded_y ⟨p, hp.1⟩ R hR hxp
  exact ⟨by simpa only [affineX, Metric.mem_closedBall, dist_zero_right] using hxp,
    by simpa only [Metric.mem_closedBall, dist_zero_right] using hyp⟩

theorem affineX_tendsto : Tendsto affineX (coclosedCompact Affine) (coclosedCompact ℂ) := by
  rw [coclosedCompact_eq_cocompact, coclosedCompact_eq_cocompact]
  exact hasBasis_cocompact.tendsto_right_iff.mpr (fun K hK =>
    (affineX_compact_preimage K hK).compl_mem_cocompact)

theorem first_range : Set.range (inclusion false) = {infinity}ᶜ := by
  ext p
  constructor
  · intro hp he
    exact infinity_not_first (he ▸ hp)
  · intro hp
    rcases point_cases p with h | h
    · exact h
    · exact (hp h).elim

/-- The actual compact glued curve is the one-point compactification of its
first affine copy. This uses its existing topology and actual infinity. -/
def compactification : OnePoint Affine ≃ₜ Space :=
  OnePoint.equivOfIsEmbeddingOfRangeEq infinity (inclusion false)
    (inclusion_openEmbedding false).isEmbedding first_range

theorem compactification_coe (p : Affine) : compactification (p : OnePoint Affine) = inclusion false p := rfl

theorem compactification_infty : compactification OnePoint.infty = infinity := rfl

/-- Continuous actual x projection, including its value at infinity. -/
def branch (p : Space) : OnePoint ℂ := OnePoint.map affineX (compactification.symm p)

theorem branch_continuous : Continuous branch :=
  (OnePoint.continuous_map affineX_continuous affineX_tendsto).comp compactification.symm.continuous

theorem branch_first (p : Affine) : branch (inclusion false p) = (affineX p : OnePoint ℂ) := by
  rw [← compactification_coe]
  simp [branch]

theorem branch_infinity : branch infinity = OnePoint.infty := by
  rw [← compactification_infty]
  simp [branch]

theorem branch_even (p : Space) : branch (GlobalReciprocal.hyperelliptic p) = branch p := by
  rcases point_cases p with ⟨a, rfl⟩ | rfl
  · rw [GlobalReciprocal.square_restriction, branch_first, branch_first]
    rfl
  · rw [infinity_fixed]

/-- The actual x projection descends through the proved orbit quotient. -/
def quotientCoordinate : Base → OnePoint ℂ := descend branch branch_even

theorem quotientCoordinate_projection (p : Space) : quotientCoordinate (projection p) = branch p := rfl

theorem quotientCoordinate_continuous : Continuous quotientCoordinate :=
  descend_continuous branch branch_even branch_continuous

theorem quotientCoordinate_injective : Function.Injective quotientCoordinate := by
  intro q r h
  obtain ⟨p, rfl⟩ := projection_surjective q
  obtain ⟨t, rfl⟩ := projection_surjective r
  change branch p = branch t at h
  rcases point_cases p with ⟨a, rfl⟩ | rfl
  · rcases point_cases t with ⟨b, rfl⟩ | rfl
    · rw [branch_first, branch_first, OnePoint.coe_eq_coe] at h
      exact (affine_fiber false a b).2 h
    · rw [branch_first, branch_infinity] at h
      exact (OnePoint.coe_ne_infty _ h).elim
  · rcases point_cases t with ⟨b, rfl⟩ | rfl
    · rw [branch_first, branch_infinity] at h
      exact (OnePoint.infty_ne_coe _ h).elim
    · rfl

/-- Surjectivity uses an existing exact complex square-root power theorem. -/
theorem affineX_surjective : Function.Surjective affineX := by
  intro x
  refine ⟨⟨(x, (x ^ 5 - x) ^ (2⁻¹ : ℂ)), ?_⟩, rfl⟩
  exact Complex.cpow_nat_inv_pow _ (by decide : (2 : ℕ) ≠ 0)

theorem quotientCoordinate_surjective : Function.Surjective quotientCoordinate := by
  intro z
  induction z using OnePoint.rec with
  | infty => exact ⟨projection infinity, branch_infinity⟩
  | coe z =>
    obtain ⟨a, ha⟩ := affineX_surjective z
    exact ⟨projection (inclusion false a), (branch_first a).trans (congrArg (fun x : ℂ => (x : OnePoint ℂ)) ha)⟩

/-- A proved homeomorphism with the one-point complex line, retaining the
actual x coordinate. No cone metric or physical volume is assigned. -/
def quotientHomeomorph : Base ≃ₜ OnePoint ℂ :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective quotientCoordinate
    ⟨quotientCoordinate_injective, quotientCoordinate_surjective⟩) quotientCoordinate_continuous

theorem quotientHomeomorph_first (a : Affine) :
    quotientHomeomorph (projection (inclusion false a)) = (affineX a : OnePoint ℂ) := branch_first a

theorem quotientHomeomorph_infinity :
    quotientHomeomorph (projection infinity) = OnePoint.infty := branch_infinity

/-- Exact formula in the second actual affine copy, including its zero. -/
theorem branch_second (a : Affine) : branch (inclusion true a) =
    if affineX a = 0 then OnePoint.infty else ((1 / affineX a : ℂ) : OnePoint ℂ) := by
  split_ifs with hx
  · change a.val.1 = 0 at hx
    have hy : a.val.2 = 0 := by
      have hc : a.val.2 ^ 2 = 0 := by rw [a.property, hx]; norm_num
      exact sq_eq_zero_iff.mp hc
    have he : inclusion true a = infinity := by
      apply congrArg (inclusion true)
      exact Subtype.ext (Prod.ext hx hy)
    rw [he, branch_infinity]
  · obtain ⟨b, hb, he⟩ := CurveTopology.swap_copy true a hx
    change inclusion false b = inclusion true a at hb
    rw [← hb, branch_first]
    exact congrArg (fun x : ℂ => (x : OnePoint ℂ)) he

/-- The actual reciprocal lift commutes with its square, so it descends. -/
def quotientReciprocal : Base → Base := descend (fun p => projection (GlobalReciprocal.reciprocal p))
  (fun p => projection_hyperelliptic (GlobalReciprocal.reciprocal p))

theorem quotientReciprocal_projection (p : Space) :
    quotientReciprocal (projection p) = projection (GlobalReciprocal.reciprocal p) := rfl

theorem quotientReciprocal_continuous : Continuous quotientReciprocal :=
  descend_continuous _ _ (projection_continuous.comp GlobalReciprocal.reciprocal.continuous)

theorem quotientReciprocal_square (q : Base) : quotientReciprocal (quotientReciprocal q) = q := by
  obtain ⟨p, rfl⟩ := projection_surjective q
  exact projection_hyperelliptic p

def quotientReciprocalHomeomorph : Base ≃ₜ Base where
  toFun := quotientReciprocal
  invFun := quotientReciprocal
  left_inv := quotientReciprocal_square
  right_inv := quotientReciprocal_square
  continuous_toFun := quotientReciprocal_continuous
  continuous_invFun := quotientReciprocal_continuous

/-- Target inversion is transported from the actual reciprocal curve map.
Continuity at zero/infinity follows from the proved global homeomorphisms. -/
def inversion : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  quotientHomeomorph.symm.trans (quotientReciprocalHomeomorph.trans quotientHomeomorph)

theorem inversion_branch (p : Space) :
    inversion (branch p) = branch (GlobalReciprocal.reciprocal p) := by
  have hp : branch p = quotientHomeomorph (projection p) := rfl
  change quotientHomeomorph (quotientReciprocal (quotientHomeomorph.symm (branch p))) = _
  rw [hp, Homeomorph.symm_apply_apply]
  rfl

theorem inversion_infty : inversion OnePoint.infty = ((0 : ℂ) : OnePoint ℂ) := by
  rw [← branch_infinity, inversion_branch, GlobalReciprocal.exchanges_origin_infinity.2]
  exact branch_first _

theorem inversion_coe (x : ℂ) : inversion (x : OnePoint ℂ) =
    if x = 0 then OnePoint.infty else ((1 / x : ℂ) : OnePoint ℂ) := by
  obtain ⟨a, ha⟩ := affineX_surjective x
  rw [← ha, ← branch_first, inversion_branch, GlobalReciprocal.restriction_first, branch_second]
  rfl

theorem inversion_second (a : Affine) :
    inversion (branch (inclusion true a)) = (affineX a : OnePoint ℂ) := by
  rw [inversion_branch, GlobalReciprocal.restriction_second, branch_first]

theorem inversion_square (z : OnePoint ℂ) : inversion (inversion z) = z := by
  obtain ⟨q, rfl⟩ := quotientHomeomorph.surjective z
  change quotientHomeomorph (quotientReciprocal (quotientHomeomorph.symm
    (quotientHomeomorph (quotientReciprocal (quotientHomeomorph.symm (quotientHomeomorph q)))))) = _
  simp only [Homeomorph.symm_apply_apply, quotientReciprocal_square]

/-- Genuine source-chart formula for the global branch projection. -/
theorem branch_parameter (k : Kind) (w : ℂ) (hw : w ∈ parameters k) :
    branch ((chart false k).symm w) = ((parameter k w).1 : OnePoint ℂ) := by
  rw [chart_inverse false k w hw, branch_first]
  rfl

theorem zero_branch_parameter (w : ℂ) (hw : w ∈ parameters .zero) :
    branch ((chart false .zero).symm w) = ((w ^ 2 : ℂ) : OnePoint ℂ) := branch_parameter .zero w hw

theorem root_branch_parameter (r : ℂ) (hr : r ^ 4 = 1) (w : ℂ) (hw : w ∈ parameters (.root r hr)) :
    branch ((chart false (.root r hr)).symm w) = ((r + w ^ 2 : ℂ) : OnePoint ℂ) :=
  branch_parameter (.root r hr) w hw

/-- The actual infinity branch chart has w² as its target coordinate after
the constructed target inversion homeomorphism. -/
theorem infinity_branch_parameter (w : ℂ) (hw : w ∈ parameters .zero) :
    inversion (branch ((chart true .zero).symm w)) = ((w ^ 2 : ℂ) : OnePoint ℂ) := by
  rw [chart_inverse true .zero w hw, inversion_second]
  rfl

/-- Infinity has a singleton fiber and every finite branch value is detected
by the actual finite curve equation. -/
theorem singleton_coordinate_fiber (p : Space) :
    projection ⁻¹' {projection p} = {p} ↔ branch p = OnePoint.infty ∨
      ∃ x : ℂ, branch p = (x : OnePoint ℂ) ∧ (x = 0 ∨ x ^ 4 = 1) := by
  rw [singleton_fiber, fixed_locus]
  rcases point_cases p with ⟨a, rfl⟩ | rfl
  · rw [branch_first]
    constructor
    · rintro (h | ⟨b, hb, hy⟩)
      · exact (infinity_not_first ⟨a, h⟩).elim
      · have hab := inclusion_injective false hb
        exact Or.inr ⟨affineX a, rfl, (finite_branch_equation a).1 (by simpa [hab] using hy)⟩
    · rintro (h | ⟨x, hx, he⟩)
      · exact (OnePoint.coe_ne_infty _ h).elim
      · have hx' : a.val.1 = x := OnePoint.coe_eq_coe.mp hx
        exact Or.inr ⟨a, rfl, (finite_branch_equation a).2 (by rw [hx']; exact he)⟩
  · rw [branch_infinity]
    exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩

theorem fourth_roots (x : ℂ) : x ^ 4 = 1 ↔ x = 1 ∨ x = -1 ∨ x = I ∨ x = -I := by
  have he : x ^ 4 - 1 = (x - 1) * (x + 1) * (x - I) * (x + I) := by
    calc
      _ = (x ^ 2 - 1) * (x ^ 2 + 1) := by ring
      _ = (x ^ 2 - 1) * (x ^ 2 - I ^ 2) := by rw [I_sq]; ring
      _ = _ := by ring
  rw [← sub_eq_zero, he]
  simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  tauto

/-- The singleton fibers are exactly the six marked base values, in the
actual constructed one-point coordinate. No cone angles are asserted. -/
theorem singleton_six_values (p : Space) :
    projection ⁻¹' {projection p} = {p} ↔ branch p = OnePoint.infty ∨
      branch p = ((0 : ℂ) : OnePoint ℂ) ∨ branch p = ((1 : ℂ) : OnePoint ℂ) ∨
      branch p = ((-1 : ℂ) : OnePoint ℂ) ∨ branch p = (I : OnePoint ℂ) ∨
      branch p = ((-I : ℂ) : OnePoint ℂ) := by
  rw [singleton_coordinate_fiber]
  simp only [fourth_roots]
  constructor
  · rintro (h | ⟨x, hx, h | h | h | h | h⟩)
    · exact Or.inl h
    all_goals subst x; simp only [hx, true_or, or_true]
  · intro h
    rcases h with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr ⟨0, h, Or.inl rfl⟩
    · exact Or.inr ⟨1, h, Or.inr (Or.inl rfl)⟩
    · exact Or.inr ⟨-1, h, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact Or.inr ⟨I, h, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
    · exact Or.inr ⟨-I, h, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩

/-- Actual distinct marked endpoints in the constructed one-point coordinate. -/
theorem marked_endpoints :
    branch GlobalReciprocal.origin = (0 : ℂ) ∧ branch infinity = OnePoint.infty ∧
      quotientHomeomorph (projection GlobalReciprocal.origin) ≠ quotientHomeomorph (projection infinity) := by
  refine ⟨branch_first _, branch_infinity, ?_⟩
  have h0 : branch GlobalReciprocal.origin = ((0 : ℂ) : OnePoint ℂ) := branch_first _
  change branch GlobalReciprocal.origin ≠ branch infinity
  rw [h0, branch_infinity]
  exact OnePoint.coe_ne_infty _

instance : MeasurableSpace (OnePoint ℂ) := borel (OnePoint ℂ)
instance : BorelSpace (OnePoint ℂ) := ⟨rfl⟩

theorem branch_measurable : Measurable branch := branch_continuous.measurable

/-- The old explicit quotient-volume adapter transports through the actual
homeomorphism. It still does not construct a physical volume. -/
theorem line_pushforward (vol : MeasureTheory.Measure Space) (baseVol : MeasureTheory.Measure Base)
    (hvol : MeasureTheory.Measure.map projection vol = (2 : ℝ≥0∞) • baseVol) :
    MeasureTheory.Measure.map branch vol = (2 : ℝ≥0∞) • MeasureTheory.Measure.map quotientHomeomorph baseVol := by
  have hb : branch = quotientHomeomorph ∘ projection := rfl
  rw [hb, ← MeasureTheory.Measure.map_map quotientHomeomorph.continuous.measurable projection_measurable,
    hvol, MeasureTheory.Measure.map_smul _ quotientHomeomorph.continuous.measurable.aemeasurable]

variable (C : MeasurableFrame.Cover) (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)
  (hr : FrameChange.Compatible rho) (hpos : ∀ i k p, 0 < rho i k p)
  (hg : GeneratorTransport.Generator.DensityInvariant .reciprocal rho)

/-- Actual descended source data in the proved one-point coordinate. -/
def lineProduct (n m : Fin 3) (z : OnePoint ℂ) : ℂ :=
  quotientProduct C rho hr hpos hg n m (quotientHomeomorph.symm z)

def lineAmplitude (n : Fin 3) (z : OnePoint ℂ) : ℂ :=
  quotientAmplitude C rho hr hpos hg n (quotientHomeomorph.symm z)

theorem lineProduct_branch (n m : Fin 3) (p : Space) :
    lineProduct C rho hr hpos hg n m (branch p) = sourceProduct C rho n m p := by
  have hb : branch p = quotientHomeomorph (projection p) := rfl
  unfold lineProduct
  rw [hb, Homeomorph.symm_apply_apply]
  rfl

theorem lineAmplitude_branch (n : Fin 3) (p : Space) :
    lineAmplitude C rho hr hpos hg n (branch p) = (‖GeneratorTransport.sourceSelected C rho n p‖ : ℂ) := by
  have hb : branch p = quotientHomeomorph (projection p) := rfl
  unfold lineAmplitude
  rw [hb, Homeomorph.symm_apply_apply]
  exact quotientAmplitude_projection_norm C rho hr hpos hg n p

theorem lineProduct_continuous (hcont : ∀ i k, Continuous (rho i k)) (n m : Fin 3) :
    Continuous (lineProduct C rho hr hpos hg n m) :=
  (quotientProduct_continuous C rho hr hpos hg hcont n m).comp quotientHomeomorph.symm.continuous

theorem lineProduct_independent (D : MeasurableFrame.Cover) (n m : Fin 3) (z : OnePoint ℂ) :
    lineProduct C rho hr hpos hg n m z = lineProduct D rho hr hpos hg n m z :=
  quotientProduct_independent C rho hr hpos hg D n m _

theorem lineAmplitude_continuous (hcont : ∀ i k, Continuous (rho i k)) (n : Fin 3) :
    Continuous (lineAmplitude C rho hr hpos hg n) :=
  (quotientAmplitude_continuous C rho hr hpos hg hcont n).comp quotientHomeomorph.symm.continuous

theorem lineAmplitude_product (n : Fin 3) (z : OnePoint ℂ) :
    (lineAmplitude C rho hr hpos hg n z * conj (lineAmplitude C rho hr hpos hg n z)).re =
      (lineProduct C rho hr hpos hg n n z).re :=
  quotientAmplitude_product C rho hr hpos hg n _

/-- The actual extended branch projection and its actual continuous source
products instantiate the factor-two integral transport in the one-point line. -/
theorem line_source_integral (hcont : ∀ i k, Continuous (rho i k))
    (vol : MeasureTheory.Measure Space) (lineVol : MeasureTheory.Measure (OnePoint ℂ))
    (hvol : MeasureTheory.Measure.map branch vol = (2 : ℝ≥0∞) • lineVol) (n m : Fin 3) :
    FormPullback.wp vol (GeneratorTransport.sourceSelected C rho n) (GeneratorTransport.sourceSelected C rho m) =
      2 * ∫ z, (lineProduct C rho hr hpos hg n m z).re ∂lineVol := by
  have hf : StronglyMeasurable (fun z => (lineProduct C rho hr hpos hg n m z).re) :=
    (Complex.continuous_re.comp (lineProduct_continuous C rho hr hpos hg hcont n m)).stronglyMeasurable
  unfold FormPullback.wp
  calc
    _ = ∫ p, (lineProduct C rho hr hpos hg n m (branch p)).re ∂vol := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun p => (congrArg Complex.re (lineProduct_branch C rho hr hpos hg n m p)).symm)
    _ = ∫ z, (lineProduct C rho hr hpos hg n m z).re ∂(Measure.map branch vol) :=
      (integral_map_of_stronglyMeasurable branch_measurable hf).symm
    _ = _ := by rw [hvol, integral_smul_measure]; norm_num

/-- The existing surface normalization W is twice the descended amplitude
pairing in the actual one-point coordinate, under the geometric measure law. -/
theorem line_weight_double_cover (hcont : ∀ i k, Continuous (rho i k))
    (vol : Measure Space) [IsFiniteMeasure vol] (lineVol : Measure (OnePoint ℂ))
    (hvol : Measure.map branch vol = (2 : ℝ≥0∞) • lineVol) :
    SourceHermitian.weight C rho vol =
      2 * FormPullback.wp lineVol (lineAmplitude C rho hr hpos hg 0) (lineAmplitude C rho hr hpos hg 0) := by
  change FormPullback.wp vol _ _ = _
  rw [line_source_integral C rho hr hpos hg hcont vol lineVol hvol 0 0]
  unfold FormPullback.wp
  simp_rw [lineAmplitude_product]

theorem line_weight_positive (hcont : ∀ i k, Continuous (rho i k))
    (vol : Measure Space) [IsFiniteMeasure vol] [Measure.IsOpenPosMeasure vol]
    (lineVol : Measure (OnePoint ℂ)) (hvol : Measure.map branch vol = (2 : ℝ≥0∞) • lineVol) :
    0 < FormPullback.wp lineVol (lineAmplitude C rho hr hpos hg 0) (lineAmplitude C rho hr hpos hg 0) := by
  have hp := GeneratorTransport.actual_gram_scalar_positive C rho hr hcont hpos vol
  change 0 < SourceHermitian.weight C rho vol at hp
  rw [line_weight_double_cover C rho hr hpos hg hcont vol lineVol hvol] at hp
  linarith

end Bolza.BranchProjection
