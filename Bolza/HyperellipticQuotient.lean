/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SourceHermitian

@[expose] public section
noncomputable section
namespace Bolza.HyperellipticQuotient
open Complex Topology MeasureTheory
open scoped ComplexConjugate ENNReal
open GluedCurve GlobalReciprocal CurveAtlas GeneratorTransport

/-- The actual deck involution has order two on the glued curve. -/
theorem involution (p : Space) : hyperelliptic (hyperelliptic p) = p := fourth p

/-- Actual two-point orbits; a fixed branch point gives a singleton orbit. -/
def orbit : Setoid Space where
  r p q := q = p ∨ q = hyperelliptic p
  iseqv := ⟨fun _ => Or.inl rfl, by
    intro p q h
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (involution p).symm, by
    intro p q r h k
    rcases h with rfl | rfl
    · exact k
    · rcases k with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (involution p)⟩

/-- The topological orbit quotient of the actual compact curve. Identification
with a marked sphere and its physical volume are separate obligations. -/
abbrev Base := Quotient orbit

def projection : Space → Base := Quotient.mk orbit

theorem projection_continuous : Continuous projection := continuous_quotient_mk'

theorem base_compact : CompactSpace Base := inferInstance

theorem projection_surjective : Function.Surjective projection := Quotient.mk_surjective

theorem projection_eq (p q : Space) :
    projection p = projection q ↔ q = p ∨ q = hyperelliptic p :=
  Quotient.eq

theorem projection_hyperelliptic (p : Space) : projection (hyperelliptic p) = projection p := by
  apply (projection_eq _ _).2
  exact Or.inr (involution p).symm

theorem projection_fiber (p : Space) :
    projection ⁻¹' {projection p} = {p, hyperelliptic p} := by
  ext q
  change projection q = projection p ↔ _
  rw [eq_comm, projection_eq]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Saturation by the actual involution is a union of two open sets. -/
theorem projection_saturation (U : Set Space) :
    projection ⁻¹' (projection '' U) = U ∪ hyperelliptic ⁻¹' U := by
  ext p
  constructor
  · rintro ⟨q, hq, he⟩
    rcases (projection_eq q p).1 he with rfl | rfl
    · exact Or.inl hq
    · exact Or.inr (by simpa only [Set.mem_preimage, involution] using hq)
  · rintro (hp | hp)
    · exact ⟨p, hp, rfl⟩
    · exact ⟨hyperelliptic p, hp, projection_hyperelliptic p⟩

theorem projection_open : IsOpenMap projection := by
  intro U hU
  apply (isQuotientMap_quotient_mk'.isCoinducing.isOpen_preimage).mp
  change IsOpen (projection ⁻¹' (projection '' U))
  rw [projection_saturation]
  exact hU.union (hU.preimage hyperelliptic.continuous)

theorem projection_openQuotient : IsOpenQuotientMap projection :=
  ⟨projection_surjective, projection_continuous, projection_open⟩

/-- Hausdorffness follows from the closed actual orbit relation. -/
theorem base_hausdorff : T2Space Base := by
  apply (t2Space_iff_of_isOpenQuotientMap projection_openQuotient).2
  have he : {q : Space × Space | projection q.1 = projection q.2} =
      {q | q.2 = q.1} ∪ {q | q.2 = hyperelliptic q.1} := by
    ext q
    exact projection_eq q.1 q.2
  rw [he]
  exact (isClosed_eq continuous_snd continuous_fst).union
    (isClosed_eq continuous_snd (hyperelliptic.continuous.comp continuous_fst))

attribute [instance] base_hausdorff

/-- Fixed points are detected in either genuine affine copy, not by a chosen
coordinate on a formal two-element fiber. -/
theorem fixed_in_copy (i : Bool) (a : Affine) :
    hyperelliptic (inclusion i a) = inclusion i a ↔ a.val.2 = 0 := by
  rw [square_restriction]
  constructor
  · intro h
    have he := congrArg (fun b : Affine => b.val.2) (inclusion_injective i h)
    change -a.val.2 = a.val.2 at he
    linear_combination -he / 2
  · intro h
    apply congrArg (inclusion i)
    apply Subtype.ext
    exact Prod.ext rfl (by simpa [GlobalReciprocal.flip, h])

theorem infinity_fixed : hyperelliptic infinity = infinity :=
  (fixed_in_copy true _).2 rfl

/-- The singleton fibers are precisely the finite branch divisor and infinity. -/
theorem fixed_locus (p : Space) : hyperelliptic p = p ↔
    p = infinity ∨ ∃ a : Affine, inclusion false a = p ∧ a.val.2 = 0 := by
  rcases point_cases p with ⟨a, rfl⟩ | rfl
  · constructor
    · intro h
      exact Or.inr ⟨a, rfl, (fixed_in_copy false a).1 h⟩
    · rintro (h | ⟨b, he, hb⟩)
      · exact (infinity_not_first ⟨a, h⟩).elim
      · have hab := inclusion_injective false he
        exact (fixed_in_copy false a).2 (by simpa [hab] using hb)
  · exact ⟨fun _ => Or.inl rfl, fun _ => infinity_fixed⟩

/-- At a finite branch point the actual base coordinate satisfies x(x^4-1)=0. -/
theorem finite_branch_equation (a : Affine) :
    a.val.2 = 0 ↔ a.val.1 = 0 ∨ a.val.1 ^ 4 = 1 := by
  have hc : a.val.2 ^ 2 = a.val.1 ^ 5 - a.val.1 := a.property
  have he : a.val.1 ^ 5 - a.val.1 = a.val.1 * (a.val.1 ^ 4 - 1) := by ring
  rw [he] at hc
  constructor
  · intro h
    rw [h, zero_pow (by decide)] at hc
    rcases mul_eq_zero.mp hc.symm with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  · intro h
    have hz : a.val.1 * (a.val.1 ^ 4 - 1) = 0 := by rcases h with h | h <;> simp [h]
    exact sq_eq_zero_iff.mp (hc.trans hz)

/-- Equality of the affine branch projection is exactly equality of x. -/
theorem affine_fiber (i : Bool) (a b : Affine) :
    projection (inclusion i a) = projection (inclusion i b) ↔ a.val.1 = b.val.1 := by
  rw [projection_eq]
  constructor
  · rintro (h | h)
    · exact (congrArg (fun q : Affine => q.val.1) (inclusion_injective i h)).symm
    · rw [square_restriction] at h
      exact (congrArg (fun q : Affine => q.val.1) (inclusion_injective i h)).symm
  · intro hx
    have hc : b.val.2 ^ 2 = a.val.2 ^ 2 := by
      calc
        _ = b.val.1 ^ 5 - b.val.1 := b.property
        _ = a.val.1 ^ 5 - a.val.1 := by rw [hx]
        _ = _ := a.property.symm
    rcases (sq_eq_sq_iff_eq_or_eq_neg).1 hc with hy | hy
    · left
      apply congrArg (inclusion i)
      exact Subtype.ext (Prod.ext hx.symm hy)
    · right
      rw [square_restriction]
      apply congrArg (inclusion i)
      exact Subtype.ext (Prod.ext hx.symm hy)

/-- Infinity is separated from every finite fiber already in the actual quotient. -/
theorem infinity_not_finite (a : Affine) :
    projection (inclusion false a) ≠ projection infinity := by
  intro h
  rcases (projection_eq _ _).1 h with h | h
  · exact infinity_not_first ⟨a, h.symm⟩
  · have he := congrArg hyperelliptic h
    rw [infinity_fixed, involution] at he
    exact infinity_not_first ⟨a, he.symm⟩

theorem singleton_fiber (p : Space) :
    projection ⁻¹' {projection p} = {p} ↔ hyperelliptic p = p := by
  rw [projection_fiber]
  constructor
  · intro h
    have hm : hyperelliptic p ∈ ({p, hyperelliptic p} : Set Space) := by simp
    rw [h] at hm
    exact hm
  · intro h
    simp [h]

/-- A genuine two-point fiber exists; the quotient is not the identity map. -/
theorem nonbranch_model : ∃ p : Space, hyperelliptic p ≠ p ∧
    projection (hyperelliptic p) = projection p := by
  obtain ⟨p, hp⟩ := square_ne_identity
  exact ⟨p, hp, projection_hyperelliptic p⟩

/-- The two genuine branch endpoints give distinct quotient points. -/
theorem branch_model : hyperelliptic origin = origin ∧ hyperelliptic infinity = infinity ∧
    projection origin ≠ projection infinity :=
  ⟨(fixed_in_copy false _).2 rfl, infinity_fixed, infinity_not_finite _⟩

/-- Universal descent of an actual involution-invariant function. -/
def descend {Y : Type*} (f : Space → Y) (hf : ∀ p, f (hyperelliptic p) = f p) : Base → Y :=
  Quotient.lift f (by intro p q h; rcases h with rfl | rfl; rfl; exact (hf p).symm)

theorem descend_projection {Y : Type*} (f : Space → Y)
    (hf : ∀ p, f (hyperelliptic p) = f p) (p : Space) :
    descend f hf (projection p) = f p := rfl

theorem descend_continuous {Y : Type*} [TopologicalSpace Y] (f : Space → Y)
    (hf : ∀ p, f (hyperelliptic p) = f p) (hc : Continuous f) :
    Continuous (descend f hf) := hc.quotient_lift _

instance : MeasurableSpace Base := borel Base
instance : BorelSpace Base := ⟨rfl⟩

theorem projection_measurable : Measurable projection := projection_continuous.measurable

variable (C : MeasurableFrame.Cover) (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)
    (hr : FrameChange.Compatible rho) (hpos : ∀ i k p, 0 < rho i k p)
    (hg : Generator.DensityInvariant .reciprocal rho)

def sourceProduct (n m : Fin 3) (p : Space) : ℂ :=
  sourceSelected C rho n p * conj (sourceSelected C rho m p)

include hr hpos hg in
/-- Actual reciprocal transport twice kills both character signs. -/
theorem sourceProduct_even (n m : Fin 3) (p : Space) :
    sourceProduct C rho n m (hyperelliptic p) = sourceProduct C rho n m p := by
  have h1 := Generator.selected_pair .reciprocal C rho hr hpos hg n m p
  have h2 := Generator.selected_pair .reciprocal C rho hr hpos hg n m (reciprocal p)
  change sourceProduct C rho n m (reciprocal p) =
    (Octahedral.charX n : ℂ) * (Octahedral.charX m : ℂ) * sourceProduct C rho n m p at h1
  change sourceProduct C rho n m (hyperelliptic p) =
    (Octahedral.charX n : ℂ) * (Octahedral.charX m : ℂ) * sourceProduct C rho n m (reciprocal p) at h2
  rw [h1] at h2
  fin_cases n <;> fin_cases m <;> norm_num [Octahedral.charX] at h2 ⊢ <;> exact h2

include hr hpos in
theorem sourceProduct_continuous (hcont : ∀ i k, Continuous (rho i k)) (n m : Fin 3) :
    Continuous (sourceProduct C rho n m) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨i, k, hp⟩ := CurveAtlas.cover p
  have hc : Continuous (fun q : FrameRegularity.Patch i k => sourceProduct C rho n m q.val) :=
    ((QuadraticDifferential.beltrami_continuous n rho hcont hpos i k).mul
      (Complex.continuous_conj.comp (QuadraticDifferential.beltrami_continuous m rho hcont hpos i k))).congr
        (fun q => (sourceSelected_pair_chart C rho hr hpos n m i k q.val q.property).symm)
  exact (continuousOn_iff_continuous_domRestrict.mpr hc).continuousAt
    ((chart i k).open_source.mem_nhds hp)

/-- The products, rather than arbitrary selected frame coefficients, descend. -/
def quotientProduct (n m : Fin 3) : Base → ℂ :=
  descend (sourceProduct C rho n m) (sourceProduct_even C rho hr hpos hg n m)

theorem quotientProduct_projection (n m : Fin 3) (p : Space) :
    quotientProduct C rho hr hpos hg n m (projection p) = sourceProduct C rho n m p := rfl

theorem quotientProduct_continuous (hcont : ∀ i k, Continuous (rho i k)) (n m : Fin 3) :
    Continuous (quotientProduct C rho hr hpos hg n m) :=
  descend_continuous _ _ (sourceProduct_continuous C rho hr hpos hcont n m)

/-- This adapter is the actual geometric pushforward law. Its factor two is
not inferred from the orbit cardinality or by defining a rescaled measure. -/
theorem source_integral_double_cover (hcont : ∀ i k, Continuous (rho i k))
    (vol : Measure Space) (baseVol : Measure Base)
    (hvol : Measure.map projection vol = (2 : ℝ≥0∞) • baseVol) (n m : Fin 3) :
    FormPullback.wp vol (sourceSelected C rho n) (sourceSelected C rho m) =
      2 * ∫ q, (quotientProduct C rho hr hpos hg n m q).re ∂baseVol := by
  have hf : StronglyMeasurable (fun q => (quotientProduct C rho hr hpos hg n m q).re) :=
    (Complex.continuous_re.comp (quotientProduct_continuous C rho hr hpos hg hcont n m)).stronglyMeasurable
  unfold FormPullback.wp
  calc
    _ = ∫ q, (quotientProduct C rho hr hpos hg n m q).re ∂(Measure.map projection vol) :=
      (integral_map_of_stronglyMeasurable projection_measurable hf).symm
    _ = _ := by rw [hvol, integral_smul_measure]; norm_num

include hr hpos in
theorem sourceProduct_independent (D : MeasurableFrame.Cover) (n m : Fin 3) (p : Space) :
    sourceProduct C rho n m p = sourceProduct D rho n m p := by
  obtain ⟨i, k, hp⟩ := CurveAtlas.cover p
  exact (sourceSelected_pair_chart C rho hr hpos n m i k p hp).trans
    (sourceSelected_pair_chart D rho hr hpos n m i k p hp).symm

theorem quotientProduct_independent (D : MeasurableFrame.Cover) (n m : Fin 3) (q : Base) :
    quotientProduct C rho hr hpos hg n m q = quotientProduct D rho hr hpos hg n m q := by
  obtain ⟨p, rfl⟩ := projection_surjective q
  exact sourceProduct_independent C rho hr hpos D n m p

theorem quotientProduct_diag_nonneg (n : Fin 3) (q : Base) :
    0 ≤ (quotientProduct C rho hr hpos hg n n q).re := by
  obtain ⟨p, rfl⟩ := projection_surjective q
  change 0 ≤ (sourceSelected C rho n p * conj (sourceSelected C rho n p)).re
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (sourceSelected C rho n p).re, sq_nonneg (sourceSelected C rho n p).im]

/-- A descended intrinsic amplitude; this is not a holomorphic quadratic
coefficient or a global selected complex Beltrami field on the quotient. -/
def quotientAmplitude (n : Fin 3) (q : Base) : ℂ :=
  (Real.sqrt (quotientProduct C rho hr hpos hg n n q).re : ℝ)

theorem quotientAmplitude_product (n : Fin 3) (q : Base) :
    (quotientAmplitude C rho hr hpos hg n q * conj (quotientAmplitude C rho hr hpos hg n q)).re =
      (quotientProduct C rho hr hpos hg n n q).re := by
  simp only [quotientAmplitude, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact Real.mul_self_sqrt (quotientProduct_diag_nonneg C rho hr hpos hg n q)

/-- The descended amplitude pulls back to the norm of the actual field. -/
theorem quotientAmplitude_projection_norm (n : Fin 3) (p : Space) :
    quotientAmplitude C rho hr hpos hg n (projection p) = (‖sourceSelected C rho n p‖ : ℂ) := by
  have he : (sourceProduct C rho n n p).re = ‖sourceSelected C rho n p‖ ^ 2 := by
    rw [Complex.sq_norm]
    simp [sourceProduct, Complex.mul_re, Complex.normSq]
    <;> ring
  unfold quotientAmplitude
  rw [quotientProduct_projection, he, Real.sqrt_sq (norm_nonneg _)]

theorem quotientAmplitude_continuous (hcont : ∀ i k, Continuous (rho i k)) (n : Fin 3) :
    Continuous (quotientAmplitude C rho hr hpos hg n) :=
  Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
    (Complex.continuous_re.comp (quotientProduct_continuous C rho hr hpos hg hcont n n)))

/-- The original measured-form double-cover law now has an actual geometric
projection and continuous descended diagonal data. The measure law stays explicit. -/
theorem source_wp_double_cover (hcont : ∀ i k, Continuous (rho i k))
    (vol : Measure Space) (baseVol : Measure Base)
    (hvol : Measure.map projection vol = (2 : ℝ≥0∞) • baseVol) (n : Fin 3) :
    FormPullback.wp vol (sourceSelected C rho n) (sourceSelected C rho n) =
      2 * FormPullback.wp baseVol (quotientAmplitude C rho hr hpos hg n)
        (quotientAmplitude C rho hr hpos hg n) := by
  let f := quotientAmplitude C rho hr hpos hg n
  have hc : Continuous (fun q => (f q * conj (f q)).re) :=
    Complex.continuous_re.comp ((quotientAmplitude_continuous C rho hr hpos hg hcont n).mul
      (Complex.continuous_conj.comp (quotientAmplitude_continuous C rho hr hpos hg hcont n)))
  have h := FormPullback.wp_double_cover vol baseVol projection projection_measurable hvol f f hc.stronglyMeasurable
  calc
    _ = FormPullback.wp vol (f ∘ projection) (f ∘ projection) := by
      unfold FormPullback.wp
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun p => by
        change (sourceProduct C rho n n p).re = (f (projection p) * conj (f (projection p))).re
        exact (quotientAmplitude_product C rho hr hpos hg n (projection p)).symm)
    _ = _ := h

/-- Actual surface W is twice this quotient amplitude integral, conditional on
its geometric pushforward-volume identity. No physical sphere scale is assigned. -/
theorem weight_double_cover (hcont : ∀ i k, Continuous (rho i k))
    (vol : Measure Space) [IsFiniteMeasure vol] (baseVol : Measure Base)
    (hvol : Measure.map projection vol = (2 : ℝ≥0∞) • baseVol) :
    SourceHermitian.weight C rho vol =
      2 * FormPullback.wp baseVol (quotientAmplitude C rho hr hpos hg 0)
        (quotientAmplitude C rho hr hpos hg 0) :=
  source_wp_double_cover C rho hr hpos hg hcont vol baseVol hvol 0

/-- Full support of the actual surface volume makes the descended quotient
weight positive under the explicit factor-two geometric measure law. -/
theorem quotient_weight_positive (hcont : ∀ i k, Continuous (rho i k))
    (vol : Measure Space) [IsFiniteMeasure vol] [Measure.IsOpenPosMeasure vol]
    (baseVol : Measure Base) (hvol : Measure.map projection vol = (2 : ℝ≥0∞) • baseVol) :
    0 < FormPullback.wp baseVol (quotientAmplitude C rho hr hpos hg 0)
      (quotientAmplitude C rho hr hpos hg 0) := by
  have hp := actual_gram_scalar_positive C rho hr hcont hpos vol
  rw [source_wp_double_cover C rho hr hpos hg hcont vol baseVol hvol 0] at hp
  linarith

end Bolza.HyperellipticQuotient
