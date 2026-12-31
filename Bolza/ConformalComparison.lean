/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.KernelForm
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section
noncomputable section
namespace Bolza.ConformalComparison
open Complex MeasureTheory
open scoped ENNReal InnerProductSpace

/-- Continuous endpoint convention at the degenerate interval. -/
def secant (b : ℝ) : ℝ := if b = 0 then 2 else (Real.exp (2 * b) - 1) / b

theorem secant_zero : secant 0 = 2 := by simp [secant]

theorem secant_pos {b : ℝ} (hb : 0 ≤ b) : 0 < secant b := by
  by_cases hz : b = 0
  · simp [secant, hz]
  · rw [secant, if_neg hz]
    apply div_pos _ (lt_of_le_of_ne hb (Ne.symm hz))
    have h := Real.exp_lt_exp.mpr (show (0 : ℝ) < 2 * b by positivity)
    simpa only [Real.exp_zero, sub_pos] using h

theorem exp_secant {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (htb : t ≤ b) :
    Real.exp (2 * t) - 1 ≤ secant b * t := by
  by_cases hz : b = 0
  · have ht0 : t = 0 := by linarith
    simp [hz, ht0, secant]
  · have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hz)
    have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 * b))
      (show 0 ≤ 1 - t / b by rw [sub_nonneg]; exact (div_le_one hbp).mpr htb)
      (div_nonneg ht hb) (show 1 - t / b + t / b = 1 by ring)
    have ha : (1 - t / b) * 0 + (t / b) * (2 * b) = 2 * t := by field_simp [hz] <;> ring
    simp only [smul_eq_mul, ha, Real.exp_zero, mul_one] at h
    rw [secant, if_neg hz]
    calc
      _ ≤ t / b * (Real.exp (2 * b) - 1) := by linarith
      _ = _ := by ring

/-- The weak curvature equation has this density in the shifted kernel form. -/
def density (m phi cs : ℝ) : ℝ := m + (1 - m) * (1 - Real.exp (2 * phi) + cs * phi)

theorem density_ge {b t m : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (htb : t ≤ b) (hm : m ≤ 1) :
    m ≤ density m t (secant b) := by
  have hs := exp_secant hb ht htb
  unfold density
  nlinarith [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ 1 - Real.exp (2 * t) + secant b * t by linarith)]

theorem density_minorant {m h phi : ℝ} (hm : m ≤ 1) (hh : h ≤ phi) :
    (1 - m) * (1 + 2 * h) ≤ (1 - m) * Real.exp (2 * phi) := by
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hm)
  linarith [Real.add_one_le_exp (2 * phi)]

variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable (vol : Measure X) (d : V →ₗ[ℝ] (X → ℂ)) (hd : ∀ u, MemLp (d u) 2 vol)
  (e : V →ₗ[ℝ] (X → ℝ)) (he : ∀ u, MemLp (e u) 2 vol)
  (hN : ∀ u, GradientForm.energy vol (d u) + 2 * MassWeak.mass vol e he u u = ‖u‖ ^ 2)
  (mu : X → ℂ) (k : ℝ) (hk : 0 ≤ k) (hk1 : k < 1)
  (hmu : AEStronglyMeasurable mu vol) (hm : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k)
  (cs : ℝ) (hcs : 0 < cs)

local notation "F" => KernelForm.coerciveForm vol d hd e he hN mu k hk hk1 hmu hm cs hcs
local notation "S" => KernelForm.solution vol d hd e he hN mu k hk hk1 hmu hm cs hcs

/-- Both the nonlinear energy and the weighted mass obey the negative-part
test identity, derived from pointwise values and weak gradient chain rules. -/
theorem negative_pairing (u n : V)
    (hen : ∀ᵐ x ∂vol, e n x = min (e u x) 0)
    (hchain : ∀ᵐ x ∂vol, d n x = if e u x < 0 then d u x else 0) :
    (F).form u n = (F).form n n := by
  rw [KernelForm.form_apply, KernelForm.form_apply,
    NonlinearForm.deformed_negative_pairing vol d mu
      (NonlinearForm.deformed_memLp d hd mu k hk hk1 hmu hm) (fun u => e u) u n hchain]
  congr 1
  apply integral_congr_ae
  filter_upwards [hen] with x hx
  rw [hx]
  by_cases hu : e u x ≤ 0
  · rw [min_eq_left hu]
  · rw [min_eq_right (le_of_not_ge hu)]; ring

theorem nonneg_of_negative_test (u n : V)
    (hen : ∀ᵐ x ∂vol, e n x = min (e u x) 0)
    (hchain : ∀ᵐ x ∂vol, d n x = if e u x < 0 then d u x else 0)
    (hweak : (F).form u n ≤ 0) : ∀ᵐ x ∂vol, 0 ≤ e u x := by
  rw [negative_pairing vol d hd e he hN mu k hk hk1 hmu hm cs hcs u n hen hchain] at hweak
  have hc := (F).coercive n
  have hn : n = 0 := by
    have hp := (F).c_pos
    by_contra hn
    have hnp : 0 < ‖n‖ := norm_pos_iff.mpr hn
    have hpos := mul_pos (mul_pos hp hnp) hnp
    exact (not_lt_of_ge (hc.trans hweak)) hpos
  filter_upwards [hen] with x hx
  have hz : e n x = 0 := by rw [hn]; simp
  exact min_eq_right_iff.mp (hx.symm.trans hz)

variable (neg : V → V)
  (heneg : ∀ u, ∀ᵐ x ∂vol, e (neg u) x = min (e u x) 0)
  (hchain : ∀ u, ∀ᵐ x ∂vol, d (neg u) x = if e u x < 0 then d u x else 0)

include heneg hchain in
theorem solution_nonneg (g : X → ℝ) (hg : MemLp g 2 vol) (hg0 : ∀ᵐ x ∂vol, 0 ≤ g x) :
    ∀ᵐ x ∂vol, 0 ≤ e (S g hg) x := by
  let u := S g hg
  apply nonneg_of_negative_test vol d hd e he hN mu k hk hk1 hmu hm cs hcs
    u (neg u) (heneg u) (hchain u)
  have hw : (F).form u (neg u) = ∫ x, g x * e (neg u) x ∂vol := by
    exact ((F).solve_weak (MassWeak.load vol d e he hN g hg) (neg u)).trans
      (MassWeak.load_apply vol d e he hN g hg (neg u))
  rw [hw]
  apply integral_nonpos_of_ae
  filter_upwards [hg0, heneg u] with x hx hn
  rw [hn]
  exact mul_nonpos_of_nonneg_of_nonpos hx (min_le_right _ _)

include heneg hchain in
/-- Comparison with a genuine weak density supersolution, with no sign
conclusion assumed. Its L² condition makes all load differences legitimate. -/
theorem solution_le_of_density (g rho : X → ℝ) (hg : MemLp g 2 vol) (hrho : MemLp rho 2 vol)
    (hgr : ∀ᵐ x ∂vol, g x ≤ rho x) (phi : V)
    (hphi : ∀ v, (F).form phi v = ∫ x, rho x * e v x ∂vol) :
    ∀ᵐ x ∂vol, e (S g hg) x ≤ e phi x := by
  let u := S g hg
  let a := phi - u
  let n := neg a
  have hsign : ∀ᵐ x ∂vol, 0 ≤ e a x := by
    apply nonneg_of_negative_test vol d hd e he hN mu k hk hk1 hmu hm cs hcs
      a n (heneg a) (hchain a)
    have hu : (F).form u n = ∫ x, g x * e n x ∂vol :=
      ((F).solve_weak (MassWeak.load vol d e he hN g hg) n).trans
        (MassWeak.load_apply vol d e he hN g hg n)
    change (F).form (phi - u) n ≤ 0
    rw [map_sub, IsSubApply.sub_apply, hphi n, hu,
      ← integral_sub (f := fun x => rho x * e n x) (g := fun x => g x * e n x)
        (hrho.integrable_mul (he n)) (hg.integrable_mul (he n))]
    apply integral_nonpos_of_ae
    filter_upwards [hgr, heneg a] with x hx hn
    change rho x * e (neg a) x - g x * e (neg a) x ≤ 0
    rw [hn]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx) (min_le_right (e a x) 0)]
  filter_upwards [hsign] with x hx
  change 0 ≤ e (phi - u) x at hx
  simpa only [map_sub, Pi.sub_apply, sub_nonneg] using hx

include heneg hchain in
theorem conformal_bounds_of_memLp (b : ℝ) (hb : 0 ≤ b) (hcs_eq : cs = secant b)
    (hf : MemLp (MassWeak.forcing mu) 2 vol) (phi : V)
    (hphib : ∀ᵐ x ∂vol, 0 ≤ e phi x ∧ e phi x ≤ b)
    (hrho : MemLp (fun x => density (‖mu x‖ ^ 2) (e phi x) cs) 2 vol)
    (hphi : ∀ v, (F).form phi v = ∫ x, density (‖mu x‖ ^ 2) (e phi x) cs * e v x ∂vol) :
    ∀ᵐ x ∂vol, 0 ≤ e (S (MassWeak.forcing mu) hf) x ∧
      e (S (MassWeak.forcing mu) hf) x ≤ e phi x := by
  have hlo := solution_nonneg vol d hd e he hN mu k hk hk1 hmu hm cs hcs neg heneg hchain
    (MassWeak.forcing mu) hf (Filter.Eventually.of_forall (fun x => sq_nonneg ‖mu x‖))
  have hgr : ∀ᵐ x ∂vol, MassWeak.forcing mu x ≤ density (‖mu x‖ ^ 2) (e phi x) cs := by
    filter_upwards [hm, hphib] with x hx ht
    have hm1 : ‖mu x‖ ^ 2 ≤ 1 := by
      have hnorm : ‖mu x‖ < 1 := hx.trans_lt hk1
      nlinarith [norm_nonneg (mu x)]
    rw [hcs_eq]
    exact density_ge hb ht.1 ht.2 hm1
  exact hlo.and (solution_le_of_density vol d hd e he hN mu k hk hk1 hmu hm cs hcs neg heneg hchain
    (MassWeak.forcing mu) _ hf hrho hgr phi hphi)

include he hk1 hmu hm hcs in
/-- On finite volume the bounded conformal factor supplies the missing L² load,
rather than requiring integrability of the weak PDE density as an adapter. -/
theorem density_memLp [IsFiniteMeasure vol] (b : ℝ) (hb : 0 ≤ b) (hcs_eq : cs = secant b)
    (phi : V) (hphib : ∀ᵐ x ∂vol, 0 ≤ e phi x ∧ e phi x ≤ b) :
    MemLp (fun x => density (‖mu x‖ ^ 2) (e phi x) cs) 2 vol := by
  have hm2 := hmu.aemeasurable.norm.pow_const (2 : ℕ)
  have hep := (he phi).aestronglyMeasurable.aemeasurable
  have hexp := Real.continuous_exp.measurable.comp_aemeasurable
    ((aemeasurable_const (b := (2 : ℝ))).fun_mul hep)
  have hmeas : AEStronglyMeasurable (fun x => density (‖mu x‖ ^ 2) (e phi x) cs) vol := by
    exact (hm2.fun_add ((aemeasurable_const.fun_sub hm2).fun_mul
      ((aemeasurable_const.fun_sub hexp).fun_add (aemeasurable_const.fun_mul hep)))).aestronglyMeasurable
  apply MemLp.of_bound hmeas (k ^ 2 + 1 + cs * b)
  filter_upwards [hm, hphib] with x hx ht
  have hm2b : ‖mu x‖ ^ 2 ≤ k ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ k + ‖mu x‖ by linarith [norm_nonneg (mu x)])]
  -- The finite-radius hypotheses give |mu|<1; retain this fact explicitly.
  have hm1 : ‖mu x‖ ^ 2 ≤ 1 := by
    have hn := hx.trans_lt hk1
    nlinarith [norm_nonneg (mu x)]
  have hlo : ‖mu x‖ ^ 2 ≤ density (‖mu x‖ ^ 2) (e phi x) cs := by
    rw [hcs_eq]; exact density_ge hb ht.1 ht.2 hm1
  have hr : 0 ≤ 1 - Real.exp (2 * e phi x) + cs * e phi x := by
    have hs := exp_secant hb ht.1 ht.2
    rw [← hcs_eq] at hs
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg ((sq_nonneg _).trans hlo)]
  unfold density
  have hp := mul_le_mul_of_nonneg_left ht.2 hcs.le
  nlinarith [Real.exp_pos (2 * e phi x),
    mul_nonneg (sq_nonneg ‖mu x‖) hr]

include heneg hchain in
theorem conformal_bounds [IsFiniteMeasure vol] (b : ℝ) (hb : 0 ≤ b) (hcs_eq : cs = secant b)
    (phi : V) (hphib : ∀ᵐ x ∂vol, 0 ≤ e phi x ∧ e phi x ≤ b)
    (hphi : ∀ v, (F).form phi v = ∫ x, density (‖mu x‖ ^ 2) (e phi x) cs * e v x ∂vol) :
    ∀ᵐ x ∂vol, 0 ≤ e (S (MassWeak.forcing mu)
      (MassWeak.forcing_memLp vol mu k hk hmu hm)) x ∧
      e (S (MassWeak.forcing mu) (MassWeak.forcing_memLp vol mu k hk hmu hm)) x ≤ e phi x := by
  exact conformal_bounds_of_memLp vol d hd e he hN mu k hk hk1 hmu hm cs hcs neg heneg hchain
    b hb hcs_eq (MassWeak.forcing_memLp vol mu k hk hmu hm) phi hphib
    (density_memLp vol e he mu k hk1 hmu hm cs hcs b hb hcs_eq phi hphib) hphi

include hk1 hm in
/-- The geometric volume law is an explicit adapter. The lower measure is
constructed from the weak solution; no surface volume theorem is assumed proved. -/
theorem volume_minorant (area : Measure X) (h phi : X → ℝ)
    (hh : ∀ᵐ x ∂vol, h x ≤ phi x)
    (harea : area = vol.withDensity (fun x => ENNReal.ofReal (KernelForm.weight mu x * Real.exp (2 * phi x)))) :
    vol.withDensity (fun x => ENNReal.ofReal (KernelForm.weight mu x * (1 + 2 * h x))) ≤ area := by
  rw [harea]
  apply withDensity_mono
  filter_upwards [hm, hh] with x hx hhx
  apply ENNReal.ofReal_le_ofReal
  have hm1 : ‖mu x‖ ^ 2 ≤ 1 := by
    have hnorm : ‖mu x‖ < 1 := hx.trans_lt hk1
    nlinarith [norm_nonneg (mu x)]
  exact density_minorant hm1 hhx

include heneg hchain in
/-- The constructed solution supplies the lower density in the actual volume
comparison. The PDE, frame chain rule and volume law remain explicit adapters. -/
theorem conformal_minorant [IsFiniteMeasure vol] (b : ℝ) (hb : 0 ≤ b) (hcs_eq : cs = secant b)
    (phi : V) (hphib : ∀ᵐ x ∂vol, 0 ≤ e phi x ∧ e phi x ≤ b)
    (hphi : ∀ v, (F).form phi v = ∫ x, density (‖mu x‖ ^ 2) (e phi x) cs * e v x ∂vol)
    (area : Measure X)
    (harea : area = vol.withDensity (fun x => ENNReal.ofReal (KernelForm.weight mu x * Real.exp (2 * e phi x)))) :
    vol.withDensity (fun x => ENNReal.ofReal (KernelForm.weight mu x *
      (1 + 2 * e (S (MassWeak.forcing mu) (MassWeak.forcing_memLp vol mu k hk hmu hm)) x))) ≤ area := by
  apply volume_minorant vol mu k hk1 hm area _ (fun x => e phi x) _ harea
  exact (conformal_bounds vol d hd e he hN mu k hk hk1 hmu hm cs hcs neg heneg hchain
    b hb hcs_eq phi hphib hphi).mono (fun _ hx => hx.2)

end Bolza.ConformalComparison
