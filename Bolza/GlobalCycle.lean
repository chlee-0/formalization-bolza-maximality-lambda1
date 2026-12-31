/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.GlobalNegation

@[expose] public section
noncomputable section
namespace Bolza.GlobalCycle
open Complex CategoryTheory CategoryTheory.Limits Topology
open scoped ContDiff
open GluedCurve CurveAtlas

/-- This sign is chosen for the actual lift, whose order is checked below. -/
def c : ℂ := -2 * (1 + I)

theorem c_square : c ^ 2 = 8 * I := by unfold c; ring_nf; norm_num

def n (i : Bool) (x : ℂ) : ℂ := if i then -1 + I * x else -x + I
def d (i : Bool) (x : ℂ) : ℂ := if i then 1 + I * x else x + I

def numerator (i j : Bool) (x : ℂ) : ℂ := if j then d i x else n i x
def denominator (i j : Bool) (x : ℂ) : ℂ := if j then n i x else d i x
def scale (i j : Bool) : ℂ := (if j then I else 1) * (if i then -I else 1) * c

def ambient (i j : Bool) (p : ℂ × ℂ) : ℂ × ℂ :=
  (numerator i j p.1 / denominator i j p.1, scale i j * p.2 / denominator i j p.1 ^ 3)

/-- The two target copies cover every source point, including both poles. -/
theorem denominator_cover (i : Bool) (x : ℂ) : ∃ j : Bool, denominator i j x ≠ 0 := by
  by_cases hd : denominator i false x = 0
  · refine ⟨true, ?_⟩
    intro hn
    cases i
    · change x + I = 0 at hd
      change -x + I = 0 at hn
      have hI : (2 : ℂ) * I = 0 := by linear_combination hd + hn
      norm_num at hI
    · change 1 + I * x = 0 at hd
      change -1 + I * x = 0 at hn
      have h2 : (2 : ℂ) = 0 := by linear_combination hd - hn
      norm_num at h2
  · exact ⟨false, hd⟩

theorem on_curve (i j : Bool) (p : Affine) (hp : denominator i j p.val.1 ≠ 0) :
    InfinityChart.curve (ambient i j p.val) := by
  change (scale i j * p.val.2 / denominator i j p.val.1 ^ 3) ^ 2 =
    (numerator i j p.val.1 / denominator i j p.val.1) ^ 5 - numerator i j p.val.1 / denominator i j p.val.1
  rw [div_pow, mul_pow]
  have hc : p.val.2 ^ 2 = p.val.1 ^ 5 - p.val.1 := p.property
  rw [hc]
  cases i <;> cases j
  all_goals dsimp [numerator, denominator, n, d, scale, c] at hp ⊢
  all_goals field_simp [hp]
  all_goals ring_nf
  all_goals norm_num
  all_goals ring

/-- Actual analytic representative on exactly the nonzero denominator locus. -/
theorem ambient_analytic (i j : Bool) (p : ℂ × ℂ) (hp : denominator i j p.1 ≠ 0) :
    ContDiffAt ℂ ω (ambient i j) p := by
  have hf : ContDiffAt ℂ ω (fun p : ℂ × ℂ => p.1) p := contDiffAt_fst
  have hn : ContDiffAt ℂ ω (fun p : ℂ × ℂ => numerator i j p.1) p := by
    cases i <;> cases j
    · exact hf.neg.add contDiffAt_const
    · exact hf.add contDiffAt_const
    · exact contDiffAt_const.add (contDiffAt_const.mul hf)
    · exact contDiffAt_const.add (contDiffAt_const.mul hf)
  have hd : ContDiffAt ℂ ω (fun p : ℂ × ℂ => denominator i j p.1) p := by
    cases i <;> cases j
    · exact hf.add contDiffAt_const
    · exact hf.neg.add contDiffAt_const
    · exact contDiffAt_const.add (contDiffAt_const.mul hf)
    · exact contDiffAt_const.add (contDiffAt_const.mul hf)
  exact (hn.div hd hp).prodMk ((contDiffAt_const.mul contDiffAt_snd).div (hd.pow 3) (pow_ne_zero 3 hp))

def patch (i j : Bool) : Set Affine := {p | denominator i j p.val.1 ≠ 0}

theorem patch_open (i j : Bool) : IsOpen (patch i j) := by
  have hc : Continuous (fun p : Affine => denominator i j p.val.1) := by
    cases i <;> cases j <;> first
      | exact continuous_const.add (continuous_const.mul (continuous_fst.comp continuous_subtypeVal))
      | exact (continuous_fst.comp continuous_subtypeVal).add continuous_const
      | exact (continuous_fst.comp continuous_subtypeVal).neg.add continuous_const
  exact isOpen_ne_fun hc continuous_const

def localAffine (i j : Bool) (p : Affine) (hp : p ∈ patch i j) : Affine :=
  ⟨ambient i j p.val, on_curve i j p hp⟩

def localInclusion (i j : Bool) (p : Affine) (hp : p ∈ patch i j) : Space :=
  inclusion j (localAffine i j p hp)

theorem target_transition (i : Bool) (p : Affine) (h0 : p ∈ patch i false) (h1 : p ∈ patch i true) :
    InfinityChart.toInfinity (ambient i false p.val) = ambient i true p.val := by
  change d i p.val.1 ≠ 0 at h0
  change n i p.val.1 ≠ 0 at h1
  apply Prod.ext
  all_goals dsimp [InfinityChart.toInfinity, ambient, numerator, denominator, scale]
  all_goals field_simp [h0, h1]

theorem target_agreement (i : Bool) (p : Affine) (h0 : p ∈ patch i false) (h1 : p ∈ patch i true) :
    localInclusion i false p h0 = localInclusion i true p h1 := by
  have hx : (localAffine i false p h0).val.1 ≠ 0 := div_ne_zero h1 h0
  have h := glued_overlap ⟨localAffine i false p h0, hx⟩
  apply h.trans
  apply congrArg (inclusion true)
  apply Subtype.ext
  exact target_transition i p h0 h1

/-- The denominator law under the actual phased source gluing. -/
theorem denominator_transport (j : Bool) (x : ℂ) (hx : x ≠ 0) :
    denominator true j (1 / x) = denominator false j x / x := by
  cases j <;> dsimp [denominator, n, d]
  all_goals field_simp [hx]

theorem ambient_transport (j : Bool) (p : affineOverlap) (hp : p.val ∈ patch false j) :
    ambient true j (overlapHomeomorph p).val.val = ambient false j p.val.val := by
  have hx : p.val.val.1 ≠ 0 := p.property
  change denominator false j p.val.val.1 ≠ 0 at hp
  have hn : numerator true j (1 / p.val.val.1) = numerator false j p.val.val.1 / p.val.val.1 := by
    cases j <;> dsimp [numerator, n, d]
    all_goals field_simp [hx]
  change ambient true j (InfinityChart.toInfinity p.val.val) = _
  apply Prod.ext
  · change numerator true j (1 / p.val.val.1) / denominator true j (1 / p.val.val.1) =
      numerator false j p.val.val.1 / denominator false j p.val.val.1
    rw [hn, denominator_transport j p.val.val.1 hx]
    field_simp [hx, hp]
  · change scale true j * (I * p.val.val.2 / p.val.val.1 ^ 3) /
      denominator true j (1 / p.val.val.1) ^ 3 =
      scale false j * p.val.val.2 / denominator false j p.val.val.1 ^ 3
    rw [denominator_transport j p.val.val.1 hx]
    cases j <;> dsimp [scale]
    all_goals field_simp [hx, hp]
    all_goals ring_nf
    all_goals norm_num

/-- Choice of target copy, with proved equality to every valid local formula. -/
def selected (i : Bool) (p : Affine) : Space := by
  classical
  exact if h : p ∈ patch i false then localInclusion i false p h else
    localInclusion i true p (by
      obtain ⟨j,hj⟩ := denominator_cover i p.val.1
      cases j
      · exact (h hj).elim
      · exact hj)

theorem selected_restriction (i j : Bool) (p : Affine) (hp : p ∈ patch i j) :
    selected i p = localInclusion i j p hp := by
  classical
  cases j
  · simp only [selected, dite_eq_left hp]
  · by_cases h0 : p ∈ patch i false
    · rw [selected, dite_eq_left h0]
      exact target_agreement i p h0 hp
    · simp only [selected, dite_eq_right h0]

theorem continuous_local (i j : Bool) : Continuous (fun p : patch i j => localInclusion i j p.val p.property) := by
  apply (inclusion_openEmbedding j).continuous.comp
  apply Continuous.subtype_mk
  change Continuous (fun p : patch i j => ambient i j p.val.val)
  rw [continuous_iff_continuousAt]
  intro p
  exact ContinuousAt.comp' (g := ambient i j) (f := fun q : patch i j => q.val.val)
    (ambient_analytic i j p.val.val p.property).continuousAt
    (continuous_subtypeVal.comp continuous_subtypeVal).continuousAt

theorem selected_continuousOn (i j : Bool) : ContinuousOn (selected i) (patch i j) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun p : patch i j => selected i p.val)
  have he : (fun p : patch i j => selected i p.val) =
      (fun p : patch i j => localInclusion i j p.val p.property) :=
    funext (fun p => selected_restriction i j p.val p.property)
  rw [he]
  exact continuous_local i j

theorem selected_continuous (i : Bool) : Continuous (selected i) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨j,hj⟩ := denominator_cover i p.val.1
  exact (selected_continuousOn i j).continuousAt ((patch_open i j).mem_nhds hj)

theorem source_forward (p : affineOverlap) : selected false p.val = selected true (overlapHomeomorph p).val := by
  obtain ⟨j,hj⟩ := denominator_cover false p.val.val.1
  have ht : (overlapHomeomorph p).val ∈ patch true j := by
    change denominator true j (1 / p.val.val.1) ≠ 0
    rw [denominator_transport j p.val.val.1 p.property]
    exact div_ne_zero hj p.property
  rw [selected_restriction false j _ hj, selected_restriction true j _ ht]
  apply congrArg (inclusion j)
  apply Subtype.ext
  exact (ambient_transport j p hj).symm

theorem source_backward (p : affineOverlap) : selected true p.val = selected false (overlapHomeomorph.symm p).val := by
  have h := source_forward (overlapHomeomorph.symm p)
  rw [Homeomorph.apply_symm_apply] at h
  exact h.symm

def piece (i : Bool) : C(Affine, Space) := ⟨selected i, selected_continuous i⟩
def morphism (i : Bool) : data.U i ⟶ TopCat.of Space := TopCat.ofHom (piece i)

set_option backward.isDefEq.respectTransparency false in
theorem compatible (q : Bool × Bool) :
    data.diagram.fst q ≫ morphism q.1 = data.diagram.snd q ≫ morphism q.2 := by
  obtain ⟨i,j⟩ := q
  cases i <;> cases j
  · ext p; rfl
  · ext p; exact source_forward p
  · ext p; exact source_backward p
  · ext p; rfl

def descended : data.glued ⟶ TopCat.of Space :=
  Multicoequalizer.desc data.diagram (TopCat.of Space) morphism compatible

def cycle : C(Space, Space) := descended.hom

set_option backward.isDefEq.respectTransparency false in
theorem restriction (i : Bool) (p : Affine) : cycle (inclusion i p) = selected i p := by
  have h := Multicoequalizer.π_desc data.diagram (TopCat.of Space) morphism compatible i
  exact ConcreteCategory.congr_hom h p

theorem restriction_patch (i j : Bool) (p : Affine) (hp : p ∈ patch i j) :
    cycle (inclusion i p) = inclusion j (localAffine i j p hp) := by
  rw [restriction, selected_restriction i j p hp]
  rfl
/-- The first-to-first rational representative, used only on valid loci. -/
def step (p : ℂ × ℂ) : ℂ × ℂ := ambient false false p

theorem next_denominator (p : ℂ × ℂ) (h0 : p.1 + I ≠ 0) :
    ((step p).1 + I) * (p.1 + I) = (-1 + I) * (p.1 + 1) := by
  dsimp [step, ambient, numerator, denominator, n, d]
  field_simp [h0]
  ring_nf
  norm_num
  ring

theorem next_denominator_ne (p : ℂ × ℂ) (h0 : p.1 + I ≠ 0) (h1 : p.1 + 1 ≠ 0) :
    (step p).1 + I ≠ 0 := by
  intro h
  have he := next_denominator p h0
  rw [h, zero_mul] at he
  exact (mul_ne_zero (show (-1 + I : ℂ) ≠ 0 by norm_num [Complex.ext_iff]) h1) he.symm

theorem step_add_one (p : ℂ × ℂ) (h0 : p.1 + I ≠ 0) : (step p).1 + 1 = 2 * I / (p.1 + I) := by
  dsimp [step, ambient, numerator, denominator, n, d]
  field_simp [h0]
  ring

theorem third_denominator_ne (p : ℂ × ℂ) (h0 : p.1 + I ≠ 0) (h1 : p.1 + 1 ≠ 0) :
    (step (step p)).1 + I ≠ 0 := by
  apply next_denominator_ne (step p) (next_denominator_ne p h0 h1)
  rw [step_add_one p h0]
  exact div_ne_zero (by norm_num [Complex.ext_iff]) h0

/-- Homogeneous matrix algebra for the chosen lift; intermediate coordinates
are kept independent so no nested reciprocal normalization is assumed. -/
theorem cube_algebra (x0 x1 x2 y : ℂ) (h0 : x0 + I ≠ 0) (h1 : x1 + I ≠ 0)
    (h2 : x2 + I ≠ 0) (h01 : x1 * (x0 + I) = -x0 + I)
    (h12 : x2 * (x1 + I) = -x1 + I) :
    (-x2 + I) / (x2 + I) = x0 ∧
      c * (c * (c * y / (x0 + I) ^ 3) / (x1 + I) ^ 3) / (x2 + I) ^ 3 = y := by
  have hp : (x2 + I) * (x1 + I) * (x0 + I) = c := by
    calc
      _ = (x2 * (x1 + I) + I * (x1 + I)) * (x0 + I) := by ring
      _ = ((-x1 + I) + I * (x1 + I)) * (x0 + I) := by rw [h12]
      _ = (-1 + I) * (x1 * (x0 + I) + (x0 + I)) := by ring_nf; norm_num; ring
      _ = c := by rw [h01]; unfold c; ring_nf; norm_num; ring
  have hn : (-x2 + I) * (x1 + I) * (x0 + I) = c * x0 := by
    calc
      _ = (-(x2 * (x1 + I)) + I * (x1 + I)) * (x0 + I) := by ring
      _ = (-(-x1 + I) + I * (x1 + I)) * (x0 + I) := by rw [h12]
      _ = (1 + I) * (x1 * (x0 + I) - (x0 + I)) := by ring_nf; norm_num; ring
      _ = c * x0 := by rw [h01]; unfold c; ring_nf
  have hc : c ≠ 0 := by norm_num [c, Complex.ext_iff]
  constructor
  · apply (div_eq_iff h2).mpr
    apply mul_right_cancel₀ (mul_ne_zero h1 h0)
    calc
      _ = c * x0 := by simpa only [mul_assoc] using hn
      _ = x0 * ((x2 + I) * (x1 + I) * (x0 + I)) := by rw [hp]; ring
      _ = _ := by ring
  · calc
      _ = c ^ 3 * y / ((x2 + I) * (x1 + I) * (x0 + I)) ^ 3 := by
        field_simp [h0, h1, h2]
      _ = y := by rw [hp]; field_simp [hc]

/-- The chosen negative square root has cube identity, including its y phase. -/
theorem ambient_cube (p : ℂ × ℂ) (h0 : p.1 + I ≠ 0) (h1 : p.1 + 1 ≠ 0) :
    step (step (step p)) = p := by
  have h2 := next_denominator_ne p h0 h1
  have h3 := third_denominator_ne p h0 h1
  have h01 : (step p).1 * (p.1 + I) = -p.1 + I :=
    div_mul_cancel₀ _ h0
  have h12 : (step (step p)).1 * ((step p).1 + I) = -(step p).1 + I :=
    div_mul_cancel₀ _ h2
  obtain ⟨hx, hy⟩ := cube_algebra p.1 (step p).1 (step (step p)).1 p.2 h0 h2 h3 h01 h12
  apply Prod.ext
  · exact hx
  · simpa only [step, ambient, numerator, denominator, scale, n, d,
      Bool.false_eq_true, ↓reduceIte, one_mul] using hy

def minusOne : Affine := ⟨(-1, 0), by norm_num [InfinityChart.curve]⟩
def minusI : Affine := ⟨(-I, 0), by norm_num [InfinityChart.curve, neg_pow, pow_succ, I_mul_I]⟩

/-- Genuine exceptional branch orbit, proving the pole/infinity extension. -/
theorem exceptional_orbit : cycle infinity = inclusion false minusOne ∧
    cycle (inclusion false minusOne) = inclusion false minusI ∧
    cycle (inclusion false minusI) = infinity := by
  have h0 : (⟨(0, 0), by norm_num [InfinityChart.curve]⟩ : Affine) ∈ patch true false := by
    norm_num [patch, denominator, d]
  have h1 : minusOne ∈ patch false false := by
    norm_num [minusOne, patch, denominator, d, Complex.ext_iff]
  have h2 : minusI ∈ patch false true := by
    norm_num [minusI, patch, denominator, n, Complex.ext_iff]
  refine ⟨?_, ?_, ?_⟩
  · unfold infinity
    rw [restriction_patch true false _ h0]
    apply congrArg (inclusion false)
    apply Subtype.ext
    norm_num [localAffine, ambient, numerator, denominator, scale, n, d, minusOne]
  · rw [restriction_patch false false _ h1]
    apply congrArg (inclusion false)
    apply Subtype.ext
    apply Prod.ext
    · change (-(-1) + I) / (-1 + I) = -I
      apply (div_eq_iff (show (-1 + I : ℂ) ≠ 0 by norm_num [Complex.ext_iff])).mpr
      ring_nf
      norm_num
      ring
    · simp [localAffine, ambient, minusOne, minusI]
  · rw [restriction_patch false true _ h2]
    unfold infinity
    apply congrArg (inclusion true)
    apply Subtype.ext
    norm_num [localAffine, ambient, numerator, denominator, scale, n, d, minusI]

theorem cube_first_regular (p : Affine) (h0 : p.val.1 + I ≠ 0) (h1 : p.val.1 + 1 ≠ 0) :
    cycle (cycle (cycle (inclusion false p))) = inclusion false p := by
  have hp : p ∈ patch false false := h0
  let a := localAffine false false p hp
  have ha : a ∈ patch false false := next_denominator_ne p.val h0 h1
  let b := localAffine false false a ha
  have hb : b ∈ patch false false := third_denominator_ne p.val h0 h1
  rw [restriction_patch false false p hp, restriction_patch false false a ha,
    restriction_patch false false b hb]
  apply congrArg (inclusion false)
  apply Subtype.ext
  exact ambient_cube p.val h0 h1

/-- The actual global lift has order dividing three; no quotient-order
assumption is used at the exceptional points. -/
theorem cube (p : Space) : cycle (cycle (cycle p)) = p := by
  rcases point_cases p with ⟨a,rfl⟩ | rfl
  · by_cases hi : a.val.1 = -I
    · have hy : a.val.2 = 0 := by
        apply sq_eq_zero_iff.mp
        have hc : a.val.2 ^ 2 = a.val.1 ^ 5 - a.val.1 := a.property
        simpa [hi, neg_pow, pow_succ, I_mul_I] using hc
      have ha : a = minusI := Subtype.ext (Prod.ext hi hy)
      rw [ha, exceptional_orbit.2.2, exceptional_orbit.1, exceptional_orbit.2.1]
    · by_cases h1 : a.val.1 = -1
      · have hy : a.val.2 = 0 := by
          have hc : a.val.2 ^ 2 = a.val.1 ^ 5 - a.val.1 := a.property
          rw [h1] at hc
          norm_num at hc
          exact hc
        have ha : a = minusOne := Subtype.ext (Prod.ext h1 hy)
        rw [ha, exceptional_orbit.2.1, exceptional_orbit.2.2, exceptional_orbit.1]
      · apply cube_first_regular a
        · intro h
          exact hi (by linear_combination h)
        · intro h
          exact h1 (by linear_combination h)
  · rw [exceptional_orbit.1, exceptional_orbit.2.1, exceptional_orbit.2.2]

def homeomorph : Space ≃ₜ Space where
  toFun := cycle
  invFun := fun p => cycle (cycle p)
  left_inv := cube
  right_inv := cube
  continuous_toFun := cycle.continuous
  continuous_invFun := cycle.continuous.comp cycle.continuous

theorem nonidentity : cycle infinity ≠ infinity := by
  rw [exceptional_orbit.1]
  intro h
  exact infinity_not_first ⟨minusOne, h⟩

end Bolza.GlobalCycle
