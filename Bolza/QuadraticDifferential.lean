/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.BeltramiTensor

@[expose] public section
noncomputable section
namespace Bolza.QuadraticDifferential
open Complex Topology
open scoped ContDiff ComplexConjugate Manifold
open GluedCurve CurveAtlas
local notation "Ic" => 𝓘(ℝ, ℂ)

/-- Bezout coefficients for the smooth affine curve, avoiding division by y. -/
def bezoutA (x : ℂ) : ℂ := 5 * x ^ 4 / 4 - 1
def bezoutC (x : ℂ) : ℂ := -25 * x ^ 3 / 4

theorem bezout (x y : ℂ) (hc : y ^ 2 = x ^ 5 - x) :
    bezoutA x * (5 * x ^ 4 - 1) + bezoutC x * y ^ 2 = 1 := by
  rw [hc]
  unfold bezoutA bezoutC
  ring

/-- The regular affine representative of dx/y on tangent vectors to the curve. -/
def residue (x y dx dy : ℂ) : ℂ := 2 * bezoutA x * dy + bezoutC x * y * dx

theorem residue_dx (x y dx dy : ℂ) (hc : y ^ 2 = x ^ 5 - x)
    (ht : 2 * y * dy = (5 * x ^ 4 - 1) * dx) : residue x y dx dy * y = dx := by
  calc
    _ = bezoutA x * (2 * y * dy) + bezoutC x * y ^ 2 * dx := by unfold residue; ring
    _ = (bezoutA x * (5 * x ^ 4 - 1) + bezoutC x * y ^ 2) * dx := by rw [ht]; ring
    _ = dx := by rw [bezout x y hc]; ring

theorem residue_dy (x y dx dy : ℂ) (hc : y ^ 2 = x ^ 5 - x)
    (ht : 2 * y * dy = (5 * x ^ 4 - 1) * dx) :
    residue x y dx dy * (5 * x ^ 4 - 1) = 2 * dy := by
  calc
    _ = 2 * bezoutA x * (5 * x ^ 4 - 1) * dy + bezoutC x * y * ((5 * x ^ 4 - 1) * dx) := by unfold residue; ring
    _ = 2 * (bezoutA x * (5 * x ^ 4 - 1) + bezoutC x * y ^ 2) * dy := by rw [← ht]; ring
    _ = 2 * dy := by rw [bezout x y hc]; ring

theorem residue_unique (x y dx dy z : ℂ) (hc : y ^ 2 = x ^ 5 - x)
    (hx : z * y = dx) (hy : z * (5 * x ^ 4 - 1) = 2 * dy) :
    residue x y dx dy = z := by
  calc
    _ = bezoutA x * (2 * dy) + bezoutC x * y * dx := by unfold residue; ring
    _ = z * (bezoutA x * (5 * x ^ 4 - 1) + bezoutC x * y ^ 2) := by rw [← hx, ← hy]; ring
    _ = z := by rw [bezout x y hc]; ring

def X (k : Kind) (w : ℂ) : ℂ := (parameter k w).1
def Y (k : Kind) (w : ℂ) : ℂ := (parameter k w).2

theorem analytic_X (k : Kind) (w : ℂ) (hw : w ∈ parameters k) : ContDiffAt ℂ ω (X k) w :=
  (analytic_parameter k w hw).fst

theorem analytic_Y (k : Kind) (w : ℂ) (hw : w ∈ parameters k) : ContDiffAt ℂ ω (Y k) w :=
  (analytic_parameter k w hw).snd

theorem tangent_relation (k : Kind) (w : ℂ) (hw : w ∈ parameters k) :
    2 * Y k w * deriv (Y k) w = (5 * X k w ^ 4 - 1) * deriv (X k) w := by
  have hx := ((analytic_X k w hw).differentiableAt (by simp)).hasDerivAt
  have hy := ((analytic_Y k w hw).differentiableAt (by simp)).hasDerivAt
  have he : (fun z => Y k z ^ 2) =ᶠ[𝓝 w] (fun z => X k z ^ 5 - X k z) := by
    filter_upwards [(parameters k).isOpen.mem_nhds hw] with z hz
    exact parameter_on_curve k z hz
  have h := (hy.pow 2).unique (((hx.pow 5).sub hx).congr_of_eventuallyEq he)
  norm_num at h
  linear_combination h

/-- Actual analytic coefficient of the regular one-form dx/y in each affine chart. -/
def alpha (k : Kind) (w : ℂ) : ℂ :=
  residue (X k w) (Y k w) (deriv (X k) w) (deriv (Y k) w)

theorem alpha_dx (k : Kind) (w : ℂ) (hw : w ∈ parameters k) :
    alpha k w * Y k w = deriv (X k) w :=
  residue_dx _ _ _ _ (parameter_on_curve k w hw) (tangent_relation k w hw)

theorem alpha_dy (k : Kind) (w : ℂ) (hw : w ∈ parameters k) :
    alpha k w * (5 * X k w ^ 4 - 1) = 2 * deriv (Y k) w :=
  residue_dy _ _ _ _ (parameter_on_curve k w hw) (tangent_relation k w hw)

theorem alpha_analytic (k : Kind) (w : ℂ) (hw : w ∈ parameters k) :
    ContDiffAt ℂ ω (alpha k) w := by
  have hx := analytic_X k w hw
  have hy := analytic_Y k w hw
  have hdx : ContDiffAt ℂ ω (deriv (X k)) w := hx.derivWithin (by simp)
  have hdy : ContDiffAt ℂ ω (deriv (Y k)) w := hy.derivWithin (by simp)
  exact ((contDiffAt_const.mul (((contDiffAt_const.mul (hx.pow 4)).div_const 4).sub
    contDiffAt_const)).mul hdy).add
    ((((contDiffAt_const.mul (hx.pow 3)).div_const 4).mul hy).mul hdx)

theorem alpha_zero (w : ℂ) (hw : w ∈ parameters .zero) :
    alpha .zero w = -2 * I / BranchChart.unitRoot (w ^ 2) := by
  have hx : deriv (X .zero) w = 2 * w := by
    change deriv (fun z : ℂ => z ^ 2) w = 2 * w
    simpa using ((hasDerivAt_id w).pow 2).deriv
  by_cases hn : w = 0
  · subst w
    have hu : DifferentiableAt ℂ (fun z : ℂ => BranchChart.unitRoot (z ^ 2)) 0 :=
      (ContDiffAt.comp (g := BranchChart.unitRoot) (f := fun z : ℂ => z ^ 2) 0
        (BranchChart.analytic_unitRoot _ hw) (contDiffAt_id.pow 2)).differentiableAt (by simp)
    have hy : deriv (Y .zero) 0 = I := by
      change deriv (fun z : ℂ => I * z * BranchChart.unitRoot (z ^ 2)) 0 = I
      have h := (((hasDerivAt_const (0 : ℂ) I).fun_mul (hasDerivAt_id 0)).fun_mul hu.hasDerivAt).deriv
      simpa [Y, parameter, BranchChart.parametrization, BranchChart.unitRoot_zero] using h
    have he := alpha_dy .zero 0 hw
    change alpha .zero 0 * (5 * (0 ^ 2) ^ 4 - 1) = 2 * deriv (Y .zero) 0 at he
    rw [hy] at he
    have hz : alpha .zero 0 = -2 * I := by linear_combination -he
    simpa [BranchChart.unitRoot_zero] using hz
  · have he := alpha_dx .zero w hw
    change alpha .zero w * (I * w * BranchChart.unitRoot (w ^ 2)) = _ at he
    rw [hx] at he
    apply (mul_right_cancel₀ (mul_ne_zero (mul_ne_zero I_ne_zero hn) (BranchChart.unitRoot_nonzero _)))
    rw [he]
    field_simp [BranchChart.unitRoot_nonzero]
    simp [I_sq]

theorem alpha_root (r : ℂ) (hr : r ^ 4 = 1) (w : ℂ) (hw : w ∈ parameters (.root r hr)) :
    alpha (.root r hr) w = 1 / FiniteBranch.unitRoot r (r + w ^ 2) := by
  have hx : deriv (X (.root r hr)) w = 2 * w := by
    change deriv (fun z : ℂ => r + z ^ 2) w = 2 * w
    simpa using (((hasDerivAt_id w).pow 2).const_add r).deriv
  by_cases hn : w = 0
  · subst w
    have hu : DifferentiableAt ℂ (fun z : ℂ => FiniteBranch.unitRoot r (r + z ^ 2)) 0 :=
      (((FiniteBranch.analytic_unitRoot r _ hw).comp 0
        (contDiffAt_const.add (contDiffAt_id.pow 2))).differentiableAt (by simp))
    have hy : deriv (Y (.root r hr)) 0 = 2 := by
      change deriv (fun z : ℂ => 2 * z * FiniteBranch.unitRoot r (r + z ^ 2)) 0 = 2
      have h := (((hasDerivAt_const (0 : ℂ) (2 : ℂ)).fun_mul (hasDerivAt_id 0)).fun_mul hu.hasDerivAt).deriv
      simpa [Y, parameter, FiniteBranch.parametrization, FiniteBranch.unitRoot_center r hr] using h
    have he := alpha_dy (.root r hr) 0 hw
    have hv : X (.root r hr) 0 = r := by simp [X, parameter, FiniteBranch.parametrization]
    rw [hv, hr, hy] at he
    have hz : alpha (.root r hr) 0 = 1 := by linear_combination he / 4
    simpa [FiniteBranch.unitRoot_center r hr] using hz
  · have he := alpha_dx (.root r hr) w hw
    change alpha (.root r hr) w * (2 * w * FiniteBranch.unitRoot r (r + w ^ 2)) = _ at he
    rw [hx] at he
    apply (mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hn) (FiniteBranch.unitRoot_nonzero _ _)))
    rw [he]
    field_simp [FiniteBranch.unitRoot_nonzero]

theorem alpha_graph (p : Affine) (hy : p.val.2 ≠ 0) (w : ℂ)
    (hw : w ∈ parameters (.graph p hy)) :
    alpha (.graph p hy) w = 1 / (p.val.2 * UnbranchedChart.unitRoot p.val.2 w) := by
  have he := alpha_dx (.graph p hy) w hw
  have hx : deriv (X (.graph p hy)) w = 1 := by
    change deriv (fun z : ℂ => z) w = 1
    exact deriv_id w
  change alpha (.graph p hy) w * (p.val.2 * UnbranchedChart.unitRoot p.val.2 w) = _ at he
  rw [hx] at he
  exact (eq_div_iff (mul_ne_zero hy (UnbranchedChart.unitRoot_nonzero _ _))).2 he

/-- Second-copy sign comes from x=1/t, y=-i*v/t^3, not an involutive lift. -/
def weight (j : Fin 3) (i : Bool) (x : ℂ) : ℂ := if i then -x ^ (2 - j.val) else x ^ j.val

def coefficient (j : Fin 3) (i : Bool) (k : Kind) (w : ℂ) : ℂ :=
  weight j i (X k w) * alpha k w ^ 2

theorem coefficient_analytic (j : Fin 3) (i : Bool) (k : Kind) (w : ℂ) (hw : w ∈ parameters k) :
    ContDiffAt ℂ ω (coefficient j i k) w := by
  have ha := (alpha_analytic k w hw).pow 2
  cases i
  · exact ((analytic_X k w hw).pow j.val).mul ha
  · exact (((analytic_X k w hw).pow (2 - j.val)).neg).mul ha

theorem coefficient_zero (j : Fin 3) (w : ℂ) (hw : w ∈ parameters .zero) :
    coefficient j false .zero w = -4 * w ^ (2 * j.val) / BranchChart.unitRoot (w ^ 2) ^ 2 := by
  rw [coefficient, alpha_zero w hw]
  simp only [weight, Bool.false_eq_true, ↓reduceIte, X, parameter, BranchChart.parametrization]
  rw [div_pow, mul_pow, I_sq, ← pow_mul]
  ring

theorem coefficient_root (j : Fin 3) (r : ℂ) (hr : r ^ 4 = 1) (w : ℂ)
    (hw : w ∈ parameters (.root r hr)) :
    coefficient j false (.root r hr) w = (r + w ^ 2) ^ j.val / FiniteBranch.unitRoot r (r + w ^ 2) ^ 2 := by
  rw [coefficient, alpha_root r hr w hw]
  simp [weight, X, parameter, FiniteBranch.parametrization, div_pow, div_eq_mul_inv]

theorem coefficient_infinity (j : Fin 3) (w : ℂ) (hw : w ∈ parameters .zero) :
    coefficient j true .zero w = 4 * w ^ (4 - 2 * j.val) / BranchChart.unitRoot (w ^ 2) ^ 2 := by
  rw [coefficient, alpha_zero w hw]
  simp only [weight, ↓reduceIte, X, parameter, BranchChart.parametrization]
  fin_cases j <;> norm_num [div_pow, mul_pow, I_sq] <;> ring

theorem branch_models :
    coefficient 0 false .zero 0 = -4 ∧ coefficient 0 true .zero 0 = 0 ∧
    coefficient 2 true .zero 0 = 4 ∧
    coefficient 0 false (.root 1 (by norm_num)) 0 = 1 := by
  rw [coefficient_zero 0 0 BranchChart.zero_in_domain,
    coefficient_infinity 0 0 BranchChart.zero_in_domain,
    coefficient_infinity 2 0 BranchChart.zero_in_domain,
    coefficient_root 0 1 (by norm_num) 0 (FiniteBranch.zero_in_domain _ (by norm_num))]
  norm_num [BranchChart.unitRoot_zero, FiniteBranch.unitRoot_center]



/-- Reconstruct the actual affine representative on every parameter domain. -/
theorem reconstruct (k : Kind) (p : Affine) (hp : p ∈ locus k) :
    parameter k (coordinate k p.val) = p.val := by
  cases k with
  | zero => exact BranchChart.parameter_coordinate _ ⟨p.property, hp⟩
  | root r hr => exact FiniteBranch.parameter_coordinate r hr _ ⟨p.property, hp⟩
  | graph a ha => exact UnbranchedChart.parameter_coordinate _ ha _ ⟨p.property, hp⟩

theorem transition_parameter (i j : Bool) (k l : Kind) (w : ℂ)
    (hw : w ∈ ((chart i k).symm.trans (chart j l)).source) :
    parameter l (FrameChange.transition i j k l w) = AnalyticAtlas.move i j (parameter k w) := by
  obtain ⟨_, b, hb, _, hm, _⟩ := AnalyticAtlas.overlap_data i j k l w hw
  rw [FrameChange.transition, AnalyticAtlas.transition_formula i j k l w hw]
  change parameter l (coordinate l (AnalyticAtlas.move i j (parameter k w))) = _
  rw [← hm]
  exact reconstruct l b hb

/-- A nonzero phase for the affine one-form, before squaring. -/
def liftPhase (i : Bool) : ℂ := if i then -I else I

theorem liftPhase_square (i : Bool) : liftPhase i ^ 2 = -1 := by cases i <;> simp [liftPhase]

/-- The residue one-form transforms correctly under either phased inversion,
including tangent vectors based at a nonzero branch value. -/
theorem residue_inversion (x y dx dy e : ℂ) (hx : x ≠ 0)
    (hc : y ^ 2 = x ^ 5 - x) (ht : 2 * y * dy = (5 * x ^ 4 - 1) * dx)
    (he : e ^ 2 = -1) :
    residue (1 / x) (e * y / x ^ 3) (-dx / x ^ 2)
      (e * dy / x ^ 3 - 3 * e * y * dx / x ^ 4) = e * x * residue x y dx dy := by
  let a := residue x y dx dy
  have hax : a * y = dx := residue_dx x y dx dy hc ht
  have hay : a * (5 * x ^ 4 - 1) = 2 * dy := residue_dy x y dx dy hc ht
  apply residue_unique
  · field_simp [hx]
    rw [he, hc]
    ring
  · field_simp [hx]
    change e ^ 2 * a * y = -dx
    rw [he]
    linear_combination -hax
  · field_simp [hx]
    change e * x * a * (5 - x ^ 4) = e * 2 * (x * dy - 3 * y * dx)
    linear_combination e * x * hay + 6 * e * a * hc - 6 * e * y * hax

/-- Derivative data of the literal actual transition, rather than a postulated
quadratic-coordinate transformation. -/
theorem transition_derivatives (i j : Bool) (k l : Kind) (w : ℂ)
    (hw : w ∈ ((chart i k).symm.trans (chart j l)).source) :
    let T := FrameChange.transition i j k l
    let d := deriv T w
    let x := X k w
    let y := Y k w
    let dx := deriv (X k) w
    let dy := deriv (Y k) w
    if i = j then
      X l (T w) = x ∧ Y l (T w) = y ∧
      deriv (X l) (T w) * d = dx ∧ deriv (Y l) (T w) * d = dy
    else
      X l (T w) = 1 / x ∧ Y l (T w) = liftPhase i * y / x ^ 3 ∧
      deriv (X l) (T w) * d = -dx / x ^ 2 ∧
      deriv (Y l) (T w) * d = liftPhase i * dy / x ^ 3 - 3 * liftPhase i * y * dx / x ^ 4 := by
  let T := FrameChange.transition i j k l
  have hdata := AnalyticAtlas.overlap_data i j k l w hw
  have hs : T w ∈ parameters l := by
    have h := (chart j l).map_source hw.2
    rwa [chart_target] at h
  have hT : DifferentiableAt ℂ T w :=
    (((AnalyticAtlas.transition_analytic i j k l).differentiableOn (by simp)) w hw).differentiableAt
      (((chart i k).symm.trans (chart j l)).open_source.mem_nhds hw)
  have hX := ((analytic_X k w hdata.1).differentiableAt (by simp)).hasDerivAt
  have hY := ((analytic_Y k w hdata.1).differentiableAt (by simp)).hasDerivAt
  have hLX := (((analytic_X l (T w) hs).differentiableAt (by simp)).hasDerivAt).comp w hT.hasDerivAt
  have hLY := (((analytic_Y l (T w) hs).differentiableAt (by simp)).hasDerivAt).comp w hT.hasDerivAt
  have hE : (fun z => parameter l (T z)) =ᶠ[𝓝 w]
      (fun z => AnalyticAtlas.move i j (parameter k z)) := by
    filter_upwards [((chart i k).symm.trans (chart j l)).open_source.mem_nhds hw] with z hz
    exact transition_parameter i j k l z hz
  have he := transition_parameter i j k l w hw
  dsimp only
  split_ifs with hij
  · have hx : (fun z => X l (T z)) =ᶠ[𝓝 w] X k := by
      filter_upwards [hE] with z hz
      exact congrArg Prod.fst (by simpa [AnalyticAtlas.move, hij] using hz)
    have hy : (fun z => Y l (T z)) =ᶠ[𝓝 w] Y k := by
      filter_upwards [hE] with z hz
      exact congrArg Prod.snd (by simpa [AnalyticAtlas.move, hij] using hz)
    exact ⟨hx.eq_of_nhds, hy.eq_of_nhds,
      hLX.unique (hX.congr_of_eventuallyEq hx), hLY.unique (hY.congr_of_eventuallyEq hy)⟩
  · have hn : X k w ≠ 0 := hdata.2.choose_spec.2.2.2 hij
    have hx : (fun z => X l (T z)) =ᶠ[𝓝 w] (fun z => 1 / X k z) := by
      filter_upwards [hE] with z hz
      cases i <;> simpa [X, AnalyticAtlas.move, hij, InfinityChart.toInfinity, InfinityChart.fromInfinity] using congrArg Prod.fst hz
    have hy : (fun z => Y l (T z)) =ᶠ[𝓝 w]
        (fun z => liftPhase i * Y k z / X k z ^ 3) := by
      filter_upwards [hE] with z hz
      cases i <;> simpa [Y, X, liftPhase, AnalyticAtlas.move, hij,
        InfinityChart.toInfinity, InfinityChart.fromInfinity] using congrArg Prod.snd hz
    have hix : HasDerivAt (fun z => 1 / X k z) (-deriv (X k) w / X k w ^ 2) w := by
      simpa only [one_div, neg_div] using hX.fun_inv hn
    have hiy := ((hY.const_mul (liftPhase i)).fun_div (hX.fun_pow 3) (pow_ne_zero _ hn))
    have hiy' : HasDerivAt (fun z => liftPhase i * Y k z / X k z ^ 3)
        (liftPhase i * deriv (Y k) w / X k w ^ 3 -
          3 * liftPhase i * Y k w * deriv (X k) w / X k w ^ 4) w := by
      convert hiy using 1
      field_simp [hn]
      <;> ring
    exact ⟨hx.eq_of_nhds, hy.eq_of_nhds,
      hLX.unique (hix.congr_of_eventuallyEq hx), hLY.unique (hiy'.congr_of_eventuallyEq hy)⟩

/-- One-form covariance on the actual chart overlap; its phase is squared in q. -/
theorem alpha_transition (i j : Bool) (k l : Kind) (w : ℂ)
    (hw : w ∈ ((chart i k).symm.trans (chart j l)).source) :
    alpha l (FrameChange.transition i j k l w) * deriv (FrameChange.transition i j k l) w =
      (if i = j then 1 else liftPhase i * X k w) * alpha k w := by
  have hd := transition_derivatives i j k l w hw
  have hdata := AnalyticAtlas.overlap_data i j k l w hw
  have he : alpha l (FrameChange.transition i j k l w) * deriv (FrameChange.transition i j k l) w =
      residue (X l (FrameChange.transition i j k l w)) (Y l (FrameChange.transition i j k l w))
        (deriv (X l) (FrameChange.transition i j k l w) * deriv (FrameChange.transition i j k l) w)
        (deriv (Y l) (FrameChange.transition i j k l w) * deriv (FrameChange.transition i j k l) w) := by
    unfold alpha residue
    ring
  rw [he]
  dsimp only at hd
  split_ifs with hij
  · rw [if_pos hij] at hd
    rw [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, one_mul]
    rfl
  · rw [if_neg hij] at hd
    rw [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]
    exact residue_inversion _ _ _ _ _ (hdata.2.choose_spec.2.2.2 hij)
      (parameter_on_curve k w hdata.1) (tangent_relation k w hdata.1) (liftPhase_square i)

/-- The source q_j=x^j(dx/y)^2 has genuine quadratic covariance on every
actual overlap, including branch origins and both infinity phases. -/
theorem coefficient_transition (n : Fin 3) (i j : Bool) (k l : Kind) (w : ℂ)
    (hw : w ∈ ((chart i k).symm.trans (chart j l)).source) :
    coefficient n j l (FrameChange.transition i j k l w) *
      deriv (FrameChange.transition i j k l) w ^ 2 = coefficient n i k w := by
  have hd := transition_derivatives i j k l w hw
  have ha := alpha_transition i j k l w hw
  have he : coefficient n j l (FrameChange.transition i j k l w) *
      deriv (FrameChange.transition i j k l) w ^ 2 =
      weight n j (X l (FrameChange.transition i j k l w)) *
        (alpha l (FrameChange.transition i j k l w) * deriv (FrameChange.transition i j k l) w) ^ 2 := by
    unfold coefficient
    ring
  rw [he, ha]
  dsimp only at hd
  by_cases hij : i = j
  · rw [if_pos hij] at hd ⊢
    rw [hd.1]
    subst j
    simp [coefficient]
  · rw [if_neg hij] at hd ⊢
    rw [hd.1]
    have hn : X k w ≠ 0 := (AnalyticAtlas.overlap_data i j k l w hw).2.choose_spec.2.2.2 hij
    cases i <;> cases j <;> try contradiction
    all_goals
      fin_cases n <;> simp only [weight, Bool.false_eq_true, ↓reduceIte, liftPhase,
        Fin.val_zero, Fin.val_one, Fin.val_two, coefficient] <;>
        norm_num [mul_pow, I_sq] <;> field_simp [hn] <;> ring



/-- Analytic quadratic coefficients on the actual source patches. -/
def field (n : Fin 3) (i : Bool) (k : Kind) (p : FrameRegularity.Patch i k) : ℂ :=
  coefficient n i k (chart i k p.val)

theorem field_law (n : Fin 3) (i j : Bool) (k l : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (hq : p ∈ (chart j l).source) :
    field n j l ⟨p, hq⟩ * FrameChange.multiplier i j k l p ^ 2 = field n i k ⟨p, hp⟩ := by
  have he : FrameChange.transition i j k l (chart i k p) = chart j l p := by
    change chart j l ((chart i k).symm (chart i k p)) = _
    rw [(chart i k).left_inv hp]
  have h := coefficient_transition n i j k l (chart i k p) (FrameChange.overlap i j k l p hp hq)
  simpa only [field, FrameChange.multiplier, he] using h

/-- The source's three real combinations; no basis/completeness claim is hidden
in this concrete construction. -/
def sourceCoefficient (n : Fin 3) (i : Bool) (k : Kind) (w : ℂ) : ℂ :=
  ![coefficient 0 i k w - coefficient 2 i k w,
    I * (coefficient 0 i k w + coefficient 2 i k w), 2 * coefficient 1 i k w] n

theorem source_analytic (n : Fin 3) (i : Bool) (k : Kind) (w : ℂ) (hw : w ∈ parameters k) :
    ContDiffAt ℂ ω (sourceCoefficient n i k) w := by
  fin_cases n
  · exact (coefficient_analytic 0 i k w hw).sub (coefficient_analytic 2 i k w hw)
  · exact contDiffAt_const.mul ((coefficient_analytic 0 i k w hw).add (coefficient_analytic 2 i k w hw))
  · exact contDiffAt_const.mul (coefficient_analytic 1 i k w hw)

theorem source_transition (n : Fin 3) (i j : Bool) (k l : Kind) (w : ℂ)
    (hw : w ∈ ((chart i k).symm.trans (chart j l)).source) :
    sourceCoefficient n j l (FrameChange.transition i j k l w) *
      deriv (FrameChange.transition i j k l) w ^ 2 = sourceCoefficient n i k w := by
  have h0 := coefficient_transition 0 i j k l w hw
  have h1 := coefficient_transition 1 i j k l w hw
  have h2 := coefficient_transition 2 i j k l w hw
  fin_cases n
  · change (_ - _) * _ = _ - _
    linear_combination h0 - h2
  · change (I * (_ + _)) * _ = I * (_ + _)
    linear_combination I * (h0 + h2)
  · change (2 * _) * _ = 2 * _
    linear_combination 2 * h1

def sourceField (n : Fin 3) (i : Bool) (k : Kind) (p : FrameRegularity.Patch i k) : ℂ :=
  sourceCoefficient n i k (chart i k p.val)

theorem sourceField_law (n : Fin 3) (i j : Bool) (k l : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (hq : p ∈ (chart j l).source) :
    sourceField n j l ⟨p, hq⟩ * FrameChange.multiplier i j k l p ^ 2 = sourceField n i k ⟨p, hp⟩ := by
  have he : FrameChange.transition i j k l (chart i k p) = chart j l p := by
    change chart j l ((chart i k).symm (chart i k p)) = _
    rw [(chart i k).left_inv hp]
  have h := source_transition n i j k l (chart i k p) (FrameChange.overlap i j k l p hp hq)
  simpa only [sourceField, FrameChange.multiplier, he] using h

/-- A specified compatible metric density converts quadratic coefficients to
the checked orthonormal-frame Beltrami action. The density is still input. -/
theorem beltrami_algebra (a b d : ℂ) (r s : ℝ) (hd : d ≠ 0) (hs : s ≠ 0)
    (hab : b * d ^ 2 = a) (hrs : r = s * ‖d‖ ^ 2) :
    conj b / (s : ℂ) = (conj a / (r : ℂ)) * (conj ((‖d‖ : ℂ) / d)) ^ 2 := by
  have hd' : conj d ≠ 0 := by simpa using hd
  have hdc : (‖d‖ : ℂ) ^ 2 = conj d * d := by
    rw [← Complex.ofReal_pow, Complex.sq_norm, normSq_eq_conj_mul_self]
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  rw [← hab, hrs]
  simp only [map_mul, map_pow, map_div₀, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_pow]
  rw [hdc]
  field_simp [hd, hd', hsc]
  rw [hdc]
  ring

def beltrami (n : Fin 3) (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)
    (i : Bool) (k : Kind) (p : FrameRegularity.Patch i k) : ℂ :=
  conj (sourceField n i k p) / (rho i k p : ℂ)

theorem beltrami_compatible (n : Fin 3) (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)
    (hr : FrameChange.Compatible rho) (hp : ∀ i k p, 0 < rho i k p) :
    BeltramiEnergy.Compatible (beltrami n rho) := by
  intro i j k l p hi hj
  exact beltrami_algebra _ _ _ _ _ (FrameChange.multiplier_ne_zero i j k l p hi hj)
    (ne_of_gt (hp j l ⟨p, hj⟩)) (sourceField_law n i j k l p hi hj) (hr i j k l p hi hj)



theorem coefficient_graph (n : Fin 3) (p : Affine) (hy : p.val.2 ≠ 0) (w : ℂ)
    (hw : w ∈ parameters (.graph p hy)) :
    coefficient n false (.graph p hy) w = w ^ n.val / (Y (.graph p hy) w) ^ 2 := by
  rw [coefficient, alpha_graph p hy w hw]
  change w ^ n.val * (1 / (p.val.2 * UnbranchedChart.unitRoot p.val.2 w)) ^ 2 =
    w ^ n.val / (p.val.2 * UnbranchedChart.unitRoot p.val.2 w) ^ 2
  rw [div_pow, one_pow]
  ring

theorem sourceField_continuous (n : Fin 3) (i : Bool) (k : Kind) :
    Continuous (sourceField n i k) := by
  have hx : Continuous (fun p : FrameRegularity.Patch i k => chart i k p.val) :=
    (chart i k).continuousOn.domRestrict
  rw [continuous_iff_continuousAt]
  intro p
  have hp : chart i k p.val ∈ parameters k := by
    change chart i k p.val ∈ (parameters k : Set ℂ)
    rw [← chart_target i k]
    exact (chart i k).map_source p.property
  change ContinuousAt (fun q : FrameRegularity.Patch i k =>
    sourceCoefficient n i k (chart i k q.val)) p
  exact ContinuousAt.comp' (g := sourceCoefficient n i k)
    (f := fun q : FrameRegularity.Patch i k => chart i k q.val)
    (source_analytic n i k _ hp).continuousAt hx.continuousAt

theorem beltrami_continuous (n : Fin 3) (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)
    (hr : ∀ i k, Continuous (rho i k)) (hp : ∀ i k p, 0 < rho i k p)
    (i : Bool) (k : Kind) : Continuous (beltrami n rho i k) :=
  (Complex.continuous_conj.comp (sourceField_continuous n i k)).div
    (Complex.continuous_ofReal.comp (hr i k)) (fun p => by exact_mod_cast ne_of_gt (hp i k p))



/-- The source quadratic field evaluated on actual real tangent vectors. Its
complex analytic chart coefficients were constructed above. -/
def localSourceTensor (n : Fin 3) (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) :
    TangentSpace Ic p →ₗ[ℝ] TangentSpace Ic p →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ (fun v w => sourceField n i k ⟨p, hp⟩ *
    LocalConformalFrame.coordinates i k p hp v * LocalConformalFrame.coordinates i k p hp w)
    (by intros; simp [map_add, add_mul, mul_add])
    (by intros; simp [map_smul, Complex.real_smul, mul_assoc, mul_left_comm])
    (by intros; simp [map_add, add_mul, mul_add])
    (by intros; simp [map_smul, Complex.real_smul, mul_assoc, mul_left_comm])

theorem localSourceTensor_agree (n : Fin 3) (i j : Bool) (k l : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (hq : p ∈ (chart j l).source) :
    localSourceTensor n i k p hp = localSourceTensor n j l p hq := by
  ext v w
  change sourceField n i k ⟨p, hp⟩ * LocalConformalFrame.coordinates i k p hp v *
    LocalConformalFrame.coordinates i k p hp w =
    sourceField n j l ⟨p, hq⟩ * LocalConformalFrame.coordinates j l p hq v *
      LocalConformalFrame.coordinates j l p hq w
  rw [FrameChange.coordinates_change i j k l p hp hq v,
    FrameChange.coordinates_change i j k l p hp hq w]
  symm
  calc
    _ = (sourceField n j l ⟨p, hq⟩ * FrameChange.multiplier i j k l p ^ 2) *
        LocalConformalFrame.coordinates i k p hp v * LocalConformalFrame.coordinates i k p hp w := by ring
    _ = _ := by rw [sourceField_law n i j k l p hp hq]

def sourceTensor (n : Fin 3) (C : MeasurableFrame.Cover) (p : Space) :
    TangentSpace Ic p →ₗ[ℝ] TangentSpace Ic p →ₗ[ℝ] ℂ :=
  C.glue (fun j q => localSourceTensor n (C.side j) (C.kind j) q.val (C.cellLift j q).property) p

set_option backward.isDefEq.respectTransparency false in
theorem sourceTensor_in_chart (n : Fin 3) (C : MeasurableFrame.Cover) (i : Bool) (k : Kind)
    (p : Space) (hp : p ∈ (chart i k).source) :
    sourceTensor n C p = localSourceTensor n i k p hp := by
  obtain ⟨j, hj⟩ := C.mem_cell p
  unfold sourceTensor
  rw [C.glue_of_mem _ hj]
  exact localSourceTensor_agree n (C.side j) i (C.kind j) k p (C.cellLift j ⟨p, hj⟩).property hp

theorem sourceTensor_independent (n : Fin 3) (C D : MeasurableFrame.Cover) (p : Space) :
    sourceTensor n C p = sourceTensor n D p := by
  obtain ⟨i, k, hp⟩ := CurveAtlas.cover p
  rw [sourceTensor_in_chart n C i k p hp, sourceTensor_in_chart n D i k p hp]

theorem complex_inner (z w : ℂ) : inner ℝ z w = (conj z * w).re := by
  simp [Complex.inner, Complex.mul_re]
  <;> ring

/-- The source normalization is 2g(Bv,w)=2Re(q(v,w)) for mu=conj(q)/rho.
It does not assert that the specified metric is hyperbolic or that q is normalized. -/
theorem strain_algebra (q z w : ℂ) (rho : ℝ) (hr : rho ≠ 0) :
    rho * inner ℝ (conj q / (rho : ℂ) * conj z) w = (q * z * w).re := by
  have hrc : (rho : ℂ) ≠ 0 := by exact_mod_cast hr
  rw [complex_inner]
  calc
    _ = ((rho : ℂ) * (conj (conj q / (rho : ℂ) * conj z) * w)).re := by
      simp [Complex.mul_re]
    _ = _ := by
      congr 1
      simp only [map_mul, map_div₀, Complex.conj_conj, Complex.conj_ofReal]
      field_simp [hrc]
      <;> ring

theorem strain_actual (n : Fin 3) (C : MeasurableFrame.Cover)
    (rho : ∀ i k, FrameRegularity.Patch i k → ℝ) (hr : FrameChange.Compatible rho)
    (hp : ∀ i k p, 0 < rho i k p) (p : Space) (v w : TangentSpace Ic p) :
    2 * FrameChange.assembledMetric C rho p (BeltramiTensor.tensor (beltrami n rho) C p v) w =
      2 * (sourceTensor n C p v w).re := by
  obtain ⟨i, k, hi⟩ := CurveAtlas.cover p
  rw [FrameChange.assembledMetric_in_chart C rho hr i k p hi,
    BeltramiTensor.tensor_in_chart (beltrami n rho) (beltrami_compatible n rho hr hp) C i k p hi,
    sourceTensor_in_chart n C i k p hi, LocalConformalFrame.metric_apply, BeltramiTensor.coordinates_local]
  change 2 * (rho i k ⟨p, hi⟩ * inner ℝ
    (conj (sourceField n i k ⟨p, hi⟩) / (rho i k ⟨p, hi⟩ : ℂ) *
      conj (LocalConformalFrame.coordinates i k p hi v)) (LocalConformalFrame.coordinates i k p hi w)) = _
  rw [strain_algebra _ _ _ _ (ne_of_gt (hp i k ⟨p, hi⟩))]
  rfl



theorem infinity_coordinate : chart true .zero infinity = 0 := by
  let a : Affine := ⟨(0, 0), by norm_num [InfinityChart.curve]⟩
  have ha : a ∈ locus .zero := by
    change (0 : ℂ) ∈ BranchChart.baseDomain
    simp [BranchChart.baseDomain]
  change chart true .zero (inclusion true a) = 0
  rw [chart_apply, affine_at .zero (⟨a, ha⟩ : locus .zero)]
  simp [coordinate, BranchChart.coordinate, a]

/-- A nonzero quadratic tensor at the actual added infinity point, with a
mixed imaginary value and a subunit local Beltrami value for specified rho=16. -/
theorem source_tensor_model :
    let z := LocalConformalFrame.coordinates true .zero infinity infinity_chart
    let v := z.symm 1
    let w := z.symm I
    sourceTensor 0 MeasurableFrame.canonicalCover infinity v v = -4 ∧
    sourceTensor 0 MeasurableFrame.canonicalCover infinity v w = -4 * I ∧
    conj (sourceField 0 true .zero ⟨infinity, infinity_chart⟩) / (16 : ℂ) = -1 / 4 ∧
    2 * LocalConformalFrame.metric true .zero infinity infinity_chart 16
      (BeltramiTensor.localTensor true .zero infinity infinity_chart (-1 / 4) v) v = -8 := by
  dsimp only
  have hq : sourceField 0 true .zero ⟨infinity, infinity_chart⟩ = -4 := by
    unfold sourceField
    rw [infinity_coordinate]
    change coefficient 0 true .zero 0 - coefficient 2 true .zero 0 = -4
    rw [branch_models.2.1, branch_models.2.2.1]
    norm_num
  have hv : ∀ v w, sourceTensor 0 MeasurableFrame.canonicalCover infinity v w =
      -4 * LocalConformalFrame.coordinates true .zero infinity infinity_chart v *
        LocalConformalFrame.coordinates true .zero infinity infinity_chart w := by
    intro v w
    rw [sourceTensor_in_chart 0 MeasurableFrame.canonicalCover true .zero infinity infinity_chart]
    change sourceField 0 true .zero ⟨infinity, infinity_chart⟩ * _ * _ = _
    rw [hq]
  rw [hv, hv]
  simp only [ContinuousLinearEquiv.apply_symm_apply, hq]
  have hc4 : conj (4 : ℂ) = 4 := by
    change conj ((4 : ℝ) : ℂ) = ((4 : ℝ) : ℂ)
    exact Complex.conj_ofReal 4
  norm_num [LocalConformalFrame.metric_apply, BeltramiTensor.coordinates_local,
    Complex.inner, Complex.mul_re, Complex.mul_im, hc4]

end Bolza.QuadraticDifferential
