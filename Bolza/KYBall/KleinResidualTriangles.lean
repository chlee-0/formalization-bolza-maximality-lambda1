/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.OctagonTrialColumns

/-! Partition the vertex triangle for the residual and mass moments. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace Bolza.KYBall.KleinResidualTriangles

open Set MeasureTheory
open ThinPartFermi (Plane)
open KleinOctagonSquare (chi triangle)
open OctagonTrialColumns (swapZX swapXY upsilon swapDenominator swapDenominator_pos
  swapZX_involutive_on_disk swapXY_involutive triangle_defect)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity (d)

local notation "a" => Real.sqrt chi

private theorem chi_pos : 0 < chi := by
  unfold chi
  exact sub_pos.mpr ((Real.lt_sqrt (by norm_num)).mpr (by norm_num))

private theorem chi_relation : chi ^ 2 + 2 * chi = 1 := by
  unfold chi
  nlinarith only [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)]

private theorem chi_lt_one : chi < 1 := by
  nlinarith only [chi_relation, chi_pos, sq_nonneg chi]

private theorem upsilon_sq : upsilon ^ 2 = chi * 2 := by
  have h : 1 - chi ^ 2 = chi * 2 := by linarith only [chi_relation]
  rw [upsilon, h, Real.sq_sqrt (mul_nonneg chi_pos.le (by norm_num))]

private theorem upsilon_eq : upsilon = (1 + chi) * a := by
  have h₂ : 0 ≤ (1 + chi) * a :=
    mul_nonneg (by linarith [chi_pos]) (Real.sqrt_nonneg _)
  apply (sq_eq_sq₀ (show 0 ≤ upsilon from Real.sqrt_nonneg _) h₂).mp
  rw [upsilon_sq, mul_pow, Real.sq_sqrt chi_pos.le]
  linear_combination -chi * chi_relation

private theorem upsilon_lt_one : upsilon < 1 := by
  apply (sq_lt_sq₀ (show 0 ≤ upsilon from Real.sqrt_nonneg _) zero_le_one).mp
  rw [upsilon_sq]
  nlinarith only [chi_relation, sq_pos_of_pos chi_pos]

private theorem sector_a : upsilon - a = chi * a := by rw [upsilon_eq]; ring

private theorem sector_L : 1 - upsilon * a = chi := by
  rw [upsilon_eq, mul_assoc, ← pow_two, Real.sq_sqrt chi_pos.le]
  linarith only [chi_relation]

/-- The larger triangle in the vertex-axis frame, before rotating and scaling
it into the side-normal coordinates of the polynomial moments. -/
def vertexTriangle : Set Plane :=
  {p | 0 < p.2 ∧ p.2 < chi * p.1 ∧ p.1 + chi * p.2 < upsilon}

def middleTriangle : Set Plane :=
  {p | a < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < upsilon}

def outerTriangle : Set Plane :=
  {p | p ∈ vertexTriangle ∧ upsilon < p.1 + p.2}

private def reflectedTriangle : Set Plane :=
  {p | chi * p.1 < p.2 ∧ p.2 < p.1 ∧ p.1 + p.2 < upsilon}

private theorem sum_disk {p : Plane} (hx : 0 < p.1) (hy : 0 < p.2)
    (hs : p.1 + p.2 < upsilon) : 0 < d p := by
  have h := (sq_lt_sq₀ (add_nonneg hx.le hy.le) (show 0 ≤ upsilon from Real.sqrt_nonneg _)).mpr hs
  simp only [d, ← pow_two]
  nlinarith only [h, mul_nonneg hx.le hy.le, upsilon_sq, chi_relation, sq_pos_of_pos chi_pos]

private theorem middle_disk {p : Plane} (hp : p ∈ middleTriangle) : 0 < d p :=
  sum_disk ((Real.sqrt_pos.mpr chi_pos).trans hp.1) hp.2.1 hp.2.2

private theorem reflected_disk {p : Plane} (hp : p ∈ reflectedTriangle) : 0 < d p := by
  have hx : 0 < p.1 := by
    by_contra! h
    linarith only [hp.1, hp.2.1, mul_nonneg (sub_nonneg.mpr chi_lt_one.le) (neg_nonneg.mpr h)]
  exact sum_disk hx ((mul_pos chi_pos hx).trans hp.1) hp.2.2

theorem vertex_disk {p : Plane} (hp : p ∈ vertexTriangle) : 0 < d p := by
  have hx : 0 < p.1 := (mul_pos_iff_of_pos_left chi_pos).mp (hp.1.trans hp.2.1)
  have hy : p.2 ^ 2 ≤ chi * p.1 * p.2 := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hp.2.1.le hp.1.le
  have hl : p.1 < upsilon := by linarith only [hp.2.2, mul_pos chi_pos hp.1]
  have h := (sq_lt_sq₀ hx.le (show 0 ≤ upsilon from Real.sqrt_nonneg _)).mpr hl
  simp only [d, ← pow_two]
  nlinarith only [hy, h, mul_lt_mul_of_pos_left hp.2.2 hx,
    mul_lt_mul_of_pos_left hl (show 0 < upsilon from hl.trans' hx),
    upsilon_sq, chi_relation, sq_pos_of_pos chi_pos]

private theorem swapZX_first_lt {p : Plane} (hp : 0 < d p) :
    (swapZX p).1 < a ↔ a < p.1 := by
  have hL := swapDenominator_pos hp
  change (upsilon - p.1) / swapDenominator p < a ↔ a < p.1
  rw [div_lt_iff₀ hL]
  have ha : a * swapDenominator p - (upsilon - p.1) = chi * (p.1 - a) := by
    unfold swapDenominator
    calc
      _ = (1 - upsilon * a) * p.1 - (upsilon - a) := by ring
      _ = _ := by rw [sector_L, sector_a]; ring
  constructor
  · intro h
    have h' : 0 < chi * (p.1 - a) := ha ▸ sub_pos.mpr h
    exact sub_pos.mp ((mul_pos_iff_of_pos_left chi_pos).mp h')
  · intro h
    apply sub_pos.mp
    rw [ha]
    exact mul_pos chi_pos (sub_pos.mpr h)

private theorem swapZX_first_gt {p : Plane} (hp : 0 < d p) :
    a < (swapZX p).1 ↔ p.1 < a := by
  have hL := swapDenominator_pos hp
  change a < (upsilon - p.1) / swapDenominator p ↔ p.1 < a
  rw [lt_div_iff₀ hL]
  have ha : upsilon - p.1 - a * swapDenominator p = chi * (a - p.1) := by
    unfold swapDenominator
    calc
      _ = (upsilon - a) - (1 - upsilon * a) * p.1 := by ring
      _ = _ := by rw [sector_L, sector_a]; ring
  constructor
  · intro h
    have h' : 0 < chi * (a - p.1) := ha ▸ sub_pos.mpr h
    exact sub_pos.mp ((mul_pos_iff_of_pos_left chi_pos).mp h')
  · intro h
    apply sub_pos.mp
    rw [ha]
    exact mul_pos chi_pos (sub_pos.mpr h)

private theorem swapZX_height {p : Plane} (hp : 0 < d p) :
    upsilon - (swapZX p).1 = chi ^ 2 * p.1 / swapDenominator p := by
  change upsilon - (upsilon - p.1) / swapDenominator p = _
  field_simp [(swapDenominator_pos hp).ne']
  unfold swapDenominator
  linear_combination -p.1 * upsilon_sq - p.1 * chi_relation

private theorem swapZX_sum {p : Plane} (hp : 0 < d p) :
    upsilon - ((swapZX p).1 + (swapZX p).2) =
      chi * (chi * p.1 - p.2) / swapDenominator p := by
  rw [show upsilon - ((swapZX p).1 + (swapZX p).2) =
      (upsilon - (swapZX p).1) - (swapZX p).2 by ring, swapZX_height hp]
  change chi ^ 2 * p.1 / swapDenominator p - chi * p.2 / swapDenominator p = _
  ring

private theorem to_middle {p : Plane} (hp : p ∈ triangle) : swapZX p ∈ middleTriangle := by
  have hd := triangle_defect hp
  refine ⟨(swapZX_first_gt hd).2 hp.2.1, ?_, ?_⟩
  · exact div_pos (mul_pos chi_pos hp.2.2.1) (swapDenominator_pos hd)
  · apply sub_pos.mp
    rw [swapZX_sum hd]
    exact div_pos (mul_pos chi_pos (sub_pos.mpr hp.2.2.2)) (swapDenominator_pos hd)

private theorem from_middle {p : Plane} (hp : p ∈ middleTriangle) : swapZX p ∈ triangle := by
  have hd := middle_disk hp
  have hx : p.1 < upsilon := by linarith only [hp.2.1, hp.2.2]
  refine ⟨div_pos (sub_pos.mpr hx) (swapDenominator_pos hd),
    (swapZX_first_lt hd).2 hp.1, div_pos (mul_pos chi_pos hp.2.1) (swapDenominator_pos hd), ?_⟩
  change chi * p.2 / swapDenominator p < chi * ((upsilon - p.1) / swapDenominator p)
  rw [← mul_div_assoc]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith only [hp.2.2]) chi_pos)
    (swapDenominator_pos hd)

theorem image_swapZX : swapZX '' triangle = middleTriangle := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact to_middle hq
  · intro hp
    exact ⟨swapZX p, from_middle hp, swapZX_involutive_on_disk (middle_disk hp)⟩

private theorem sqrt_two_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)

private theorem reflected_iff (p : Plane) : swapXY p ∈ reflectedTriangle ↔ p ∈ triangle := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have he : (swapXY p).2 - chi * (swapXY p).1 = chi * p.1 - p.2 := by
    change (p.1 - p.2) / Real.sqrt 2 - chi * ((p.1 + p.2) / Real.sqrt 2) = chi * p.1 - p.2
    field_simp [sqrt_two_pos.ne']
    unfold chi
    linear_combination -p.1 * hs
  have hsum : (swapXY p).1 + (swapXY p).2 = Real.sqrt 2 * p.1 := by
    change (p.1 + p.2) / Real.sqrt 2 + (p.1 - p.2) / Real.sqrt 2 = _
    field_simp [sqrt_two_pos.ne']
    linear_combination -p.1 * hs
  have hy : (swapXY p).2 < (swapXY p).1 ↔ 0 < p.2 := by
    change (p.1 - p.2) / Real.sqrt 2 < (p.1 + p.2) / Real.sqrt 2 ↔ _
    rw [div_lt_div_iff_of_pos_right sqrt_two_pos]
    constructor <;> intro h <;> linarith only [h]
  have hline : (swapXY p).1 + (swapXY p).2 < upsilon ↔ p.1 < a := by
    rw [hsum, upsilon_eq, show 1 + chi = Real.sqrt 2 by unfold chi; ring]
    exact mul_lt_mul_iff_right₀ sqrt_two_pos
  have hsector : chi * (swapXY p).1 < (swapXY p).2 ↔ p.2 < chi * p.1 := by
    rw [← sub_pos, he, sub_pos]
  constructor
  · intro hp
    obtain ⟨h₁, h₂, h₃⟩ := hp
    have h₄ := hy.mp h₂
    have h₅ := hsector.mp h₁
    exact ⟨(mul_pos_iff_of_pos_left chi_pos).mp (h₄.trans h₅), hline.mp h₃, h₄, h₅⟩
  · intro hp
    exact ⟨hsector.mpr hp.2.2.2, hy.mpr hp.2.2.1, hline.mpr hp.2.1⟩

private theorem swapZX_outer_iff {p : Plane} (hp : 0 < d p) :
    swapZX p ∈ outerTriangle ↔ p ∈ reflectedTriangle := by
  have hL := swapDenominator_pos hp
  have h₁ : chi * (swapZX p).1 - (swapZX p).2 =
      chi * (upsilon - (p.1 + p.2)) / swapDenominator p := by
    change chi * ((upsilon - p.1) / swapDenominator p) -
      chi * p.2 / swapDenominator p = _
    ring
  have h₂ : upsilon - ((swapZX p).1 + chi * (swapZX p).2) =
      chi ^ 2 * (p.1 - p.2) / swapDenominator p := by
    rw [show upsilon - ((swapZX p).1 + chi * (swapZX p).2) =
        (upsilon - (swapZX p).1) - chi * (swapZX p).2 by ring, swapZX_height hp]
    change chi ^ 2 * p.1 / swapDenominator p - chi * (chi * p.2 / swapDenominator p) = _
    ring
  have h₃ : (swapZX p).1 + (swapZX p).2 - upsilon =
      chi * (p.2 - chi * p.1) / swapDenominator p := by
    rw [← neg_sub, swapZX_sum hp]
    ring
  have hpos {C x : ℝ} (hc : 0 < C) : 0 < C * x / swapDenominator p ↔ 0 < x := by
    rw [lt_div_iff₀ hL, zero_mul, mul_pos_iff_of_pos_left hc]
  have ha : (swapZX p).2 < chi * (swapZX p).1 ↔ p.1 + p.2 < upsilon := by
    rw [← sub_pos, h₁, hpos chi_pos, sub_pos]
  have hb : (swapZX p).1 + chi * (swapZX p).2 < upsilon ↔ p.2 < p.1 := by
    rw [← sub_pos, h₂, hpos (sq_pos_of_pos chi_pos), sub_pos]
  have hc : upsilon < (swapZX p).1 + (swapZX p).2 ↔ chi * p.1 < p.2 := by
    rw [← sub_pos, h₃, hpos chi_pos, sub_pos]
  constructor
  · intro h
    exact ⟨hc.mp h.2, hb.mp h.1.2.2, ha.mp h.1.2.1⟩
  · intro h
    have hY : 0 < p.2 := by
      have hX : 0 < p.1 := by
        by_contra! hx
        linarith only [h.1, h.2.1, mul_nonneg (sub_nonneg.mpr chi_lt_one.le) (neg_nonneg.mpr hx)]
      exact (mul_pos chi_pos hX).trans h.1
    exact ⟨⟨div_pos (mul_pos chi_pos hY) hL, ha.mpr h.2.2, hb.mpr h.2.1⟩, hc.mpr h.1⟩

theorem image_swapZX_swapXY : (swapZX ∘ swapXY) '' triangle = outerTriangle := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    have h := (reflected_iff q).mpr hq
    exact (swapZX_outer_iff (reflected_disk h)).mpr h
  · intro hp
    have hd := vertex_disk hp.1
    have he := swapZX_involutive_on_disk hd
    have hd' : 0 < d (swapZX p) := by
      have hL := swapDenominator_pos hd
      rw [OctagonTrialColumns.swapZX_defect hL.ne']
      exact div_pos (mul_pos (sq_pos_of_pos chi_pos) hd) (sq_pos_of_pos hL)
    have h := (swapZX_outer_iff hd').mp (he.symm ▸ hp)
    refine ⟨swapXY (swapZX p), ?_, ?_⟩
    · apply (reflected_iff _).mp
      rwa [swapXY_involutive]
    · change swapZX (swapXY (swapXY (swapZX p))) = p
      rw [swapXY_involutive, he]

/-- The three open regions cover the vertex triangle away from the two
subdivision lines. -/
theorem vertex_partition {p : Plane} (ha : p.1 ≠ a) (hb : p.1 + p.2 ≠ upsilon) :
    p ∈ vertexTriangle ↔ p ∈ triangle ∨ p ∈ middleTriangle ∨ p ∈ outerTriangle := by
  constructor
  · intro hp
    have hx : 0 < p.1 := (mul_pos_iff_of_pos_left chi_pos).mp (hp.1.trans hp.2.1)
    rcases lt_or_gt_of_ne ha with hx' | hx'
    · exact Or.inl ⟨hx, hx', hp.1, hp.2.1⟩
    · rcases lt_or_gt_of_ne hb with hsum | hsum
      · exact Or.inr (Or.inl ⟨hx', hp.1, hsum⟩)
      · exact Or.inr (Or.inr ⟨hp, hsum⟩)
  · rintro (hp | hp | hp)
    · have hc := mul_lt_mul_of_pos_left hp.2.2.2 chi_pos
      have hx := mul_lt_mul_of_pos_left hp.2.1 (by positivity : 0 < 1 + chi ^ 2)
      have ha' : (1 + chi ^ 2) * a < upsilon := by
        rw [upsilon_eq]
        apply mul_lt_mul_of_pos_right _ (Real.sqrt_pos.mpr chi_pos)
        have h := mul_pos chi_pos (sub_pos.mpr chi_lt_one)
        nlinarith only [h]
      exact ⟨hp.2.2.1, hp.2.2.2, by linarith only [hc, hx, ha']⟩
    · have hy := mul_lt_mul_of_pos_right chi_lt_one hp.2.1
      have hx := mul_lt_mul_of_pos_left hp.1 (show 0 < 1 + chi by linarith [chi_pos])
      rw [← upsilon_eq] at hx
      exact ⟨hp.2.1, by linarith only [hp.2.2, hx], by linarith only [hp.2.2, hy]⟩
    · exact hp.1

private theorem subdivision_ae :
    ∀ᵐ p : Plane ∂volume, p.1 ≠ a ∧ p.1 + p.2 ≠ upsilon := by
  have h₁ : ∀ᵐ p : Plane ∂volume, p.1 ≠ a := by
    apply ae_iff.mpr
    simp only [not_not]
    have he : {p : Plane | p.1 = a} = {a} ×ˢ (Set.univ : Set ℝ) := by
      ext p
      simp
    change ((volume : Measure ℝ).prod volume) {p : Plane | p.1 = a} = 0
    rw [he]
    rw [Measure.prod_prod, measure_singleton, zero_mul]
  have h₂ : ∀ᵐ p : Plane ∂volume, p.1 + p.2 ≠ upsilon := by
    apply ae_iff.mpr
    simp only [not_not]
    change ((volume : Measure ℝ).prod volume) {p : Plane | p.1 + p.2 = upsilon} = 0
    apply Measure.measure_prod_null_of_ae_null (isClosed_eq (by fun_prop) continuous_const).measurableSet
    apply ae_of_all
    intro x
    apply measure_mono_null _ (measure_singleton (upsilon - x))
    intro y hy
    change x + y = upsilon at hy
    change y = upsilon - x
    linarith
  exact h₁.and h₂

theorem vertex_ae_partition :
    vertexTriangle =ᵐ[(volume : Measure Plane)] triangle ∪ middleTriangle ∪ outerTriangle := by
  filter_upwards [subdivision_ae] with p hp
  change p ∈ vertexTriangle ↔ (p ∈ triangle ∨ p ∈ middleTriangle) ∨ p ∈ outerTriangle
  rw [vertex_partition hp.1 hp.2, or_assoc]

private theorem triangle_add_lt {p : Plane} (hp : p ∈ triangle) :
    p.1 + p.2 < upsilon := by
  have h := mul_lt_mul_of_pos_left hp.2.1
    (show 0 < 1 + chi from by linarith [chi_pos])
  rw [← upsilon_eq] at h
  linarith only [h, hp.2.2.2]

/-- Decompose an integrable moment over the vertex triangle on the three
regions where the column loads are represented. -/
theorem integral_vertex_partition {f : Plane → ℝ} (hf : IntegrableOn f vertexTriangle) :
    (∫ p in vertexTriangle, f p) =
      (∫ p in triangle, f p) + (∫ p in middleTriangle, f p) +
        ∫ p in outerTriangle, f p := by
  have hm : MeasurableSet middleTriangle := by
    unfold middleTriangle
    measurability
  have ho : MeasurableSet outerTriangle := by
    unfold outerTriangle vertexTriangle
    measurability
  have htm : Disjoint triangle middleTriangle := Set.disjoint_left.mpr
    (fun p ht hm => (ht.2.1.trans hm.1).false)
  have hto : Disjoint (triangle ∪ middleTriangle) outerTriangle := Set.disjoint_left.mpr (by
    intro p hp ho
    rcases hp with ht | hm
    · exact ((triangle_add_lt ht).trans ho.2).false
    · exact (hm.2.2.trans ho.2).false)
  have hu : IntegrableOn f (triangle ∪ middleTriangle ∪ outerTriangle) := by
    unfold IntegrableOn at *
    rw [← Measure.restrict_congr_set vertex_ae_partition]
    exact hf
  calc
    _ = ∫ p in triangle ∪ middleTriangle ∪ outerTriangle, f p :=
      setIntegral_congr_set vertex_ae_partition
    _ = _ := by
      rw [setIntegral_union hto ho (hu.mono_set subset_union_left) (hu.mono_set subset_union_right),
        setIntegral_union htm hm (hu.mono_set (subset_union_left.trans subset_union_left))
          (hu.mono_set (subset_union_right.trans subset_union_left))]

end Bolza.KYBall.KleinResidualTriangles

#print axioms Bolza.KYBall.KleinResidualTriangles.image_swapZX
#print axioms Bolza.KYBall.KleinResidualTriangles.image_swapZX_swapXY
#print axioms Bolza.KYBall.KleinResidualTriangles.vertex_partition
#print axioms Bolza.KYBall.KleinResidualTriangles.vertex_ae_partition
#print axioms Bolza.KYBall.KleinResidualTriangles.integral_vertex_partition

#print axioms Bolza.KYBall.KleinResidualTriangles.vertex_disk
