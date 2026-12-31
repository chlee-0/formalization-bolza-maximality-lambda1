/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.FormPullback
import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity
import Mathlib.Analysis.Complex.RealDeriv

/-! The full Poincaré disk coframe derivative of a function written in
the original Klein coordinates. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KleinDiskCoframe

open Complex
open scoped ComplexConjugate
open ThinPartFermi (Plane)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity (d)

def diskToKlein (z : ℂ) : Plane :=
  (2 * z.re / (1 + normSq z), 2 * z.im / (1 + normSq z))

def diskPoint (p : Plane) : ℂ :=
  (Complex.mk p.1 p.2) / ((1 + Real.sqrt (d p) : ℝ) : ℂ)

private theorem diskToKlein_hasFDerivAt (z : ℂ) :
    ∃ J : ℂ →L[ℝ] Plane, HasFDerivAt diskToKlein J z ∧
      ∀ v : ℂ, J v =
        let b := 1 + normSq z
        let c := z.re * v.re + z.im * v.im
        (2 * v.re / b - 4 * z.re * c / b ^ 2,
          2 * v.im / b - 4 * z.im * c / b ^ 2) := by
  have hR : HasFDerivAt (fun w : ℂ => w.re) Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have hI : HasFDerivAt (fun w : ℂ => w.im) Complex.imCLM z := Complex.imCLM.hasFDerivAt
  have hb : 0 < 1 + normSq z := add_pos_of_pos_of_nonneg zero_lt_one (normSq_nonneg z)
  have hb' : 1 + (z.re * z.re + z.im * z.im) ≠ 0 := by
    simpa only [normSq_apply] using hb.ne'
  have hk := ((hR.mul hR).add (hI.mul hI)).const_add 1
  have hd := ((hasDerivAt_id (1 + (z.re * z.re + z.im * z.im))).inv hb').comp_hasFDerivAt z hk
  have h₁ := (hR.const_mul 2).mul hd
  have h₂ := (hI.const_mul 2).mul hd
  have hh := h₁.prodMk h₂
  simp only [Pi.add_apply, Pi.mul_apply, Pi.inv_apply, Function.comp_apply, id_eq] at hh
  have hf : (fun w : ℂ =>
      (2 * w.re * (1 + (w.re * w.re + w.im * w.im))⁻¹,
       2 * w.im * (1 + (w.re * w.re + w.im * w.im))⁻¹)) = diskToKlein := by
    funext w
    simp only [diskToKlein, normSq_apply, div_eq_mul_inv]
  rw [hf] at hh
  refine ⟨_, hh, fun v => ?_⟩
  apply Prod.ext <;>
    simp [normSq_apply, IsAddApply.add_apply, IsSubApply.sub_apply,
      IsSMulApply.smul_apply, smul_eq_mul] <;>
    field_simp [hb'] <;> ring

private theorem diskPoint_readout (p : Plane) (hp : 0 < d p) :
    let z := diskPoint p
    diskToKlein z = p ∧ (1 - normSq z) / (1 + normSq z) = Real.sqrt (d p) := by
  let s := Real.sqrt (d p)
  have hs : 0 < s := Real.sqrt_pos.mpr hp
  have hs2 : s ^ 2 = 1 - p.1 ^ 2 - p.2 ^ 2 := by
    rw [Real.sq_sqrt hp.le]
    unfold d
    ring
  have hden : 0 < 1 + s := by linarith
  let z := diskPoint p
  change diskToKlein z = p ∧ (1 - normSq z) / (1 + normSq z) = s
  have hRe : z.re = p.1 / (1 + s) := by
    simp only [z, diskPoint, Complex.div_ofReal_re, s]
  have hIm : z.im = p.2 / (1 + s) := by
    simp only [z, diskPoint, Complex.div_ofReal_im, s]
  have hn : normSq z = (1 - s) / (1 + s) := by
    calc
      normSq z = (p.1 ^ 2 + p.2 ^ 2) / (1 + s) ^ 2 := by
        rw [normSq_apply, hRe, hIm]
        field_simp [hden.ne'] <;> ring
      _ = (1 - s) / (1 + s) := by
        apply (div_eq_div_iff (pow_ne_zero 2 hden.ne') hden.ne').mpr
        linear_combination (1 + s) * hs2
  have hsum : 1 + normSq z = 2 / (1 + s) := by
    rw [hn]
    field_simp [hden.ne'] <;> ring
  constructor
  · unfold diskToKlein
    rw [hRe, hIm, hsum]
    apply Prod.ext <;> dsimp only <;> field_simp [hden.ne']
  · rw [hsum, hn]
    field_simp [hden.ne'] <;> ring

/-- The coefficient uses the full gradient in the Poincaré orthonormal
coframe. The minus sign in the imaginary component is the Wirtinger
convention for `R_f`. -/
def fullCoframe (f : ℂ → ℝ) (z : ℂ) : ℂ :=
  (((1 - normSq z) / 2 : ℝ) : ℂ) *
    (Complex.ofReal (fderiv ℝ f z 1) - I * Complex.ofReal (fderiv ℝ f z I))

/-- Differentiate the actual Klein composite, then express the answer
in the disk coframe used in the quadrature. -/
theorem fullCoframe_of_klein {f : Plane → ℝ} {D : Plane →L[ℝ] ℝ} {p : Plane}
    (hp : 0 < d p) (hD : HasFDerivAt f D p) :
    let z := diskPoint p
    let a := D (1, 0)
    let b := D (0, 1)
    fullCoframe (f ∘ diskToKlein) z =
      (Real.sqrt (d p) : ℂ) *
        ((a : ℂ) - I * (b : ℂ) - conj z * ((p.1 * a + p.2 * b : ℝ) : ℂ)) := by
  let z := diskPoint p
  let A := D (1, 0)
  let B := D (0, 1)
  let k := 1 + normSq z
  have hk : 0 < k := add_pos_of_pos_of_nonneg zero_lt_one (normSq_nonneg z)
  obtain ⟨J, hJ, hJv⟩ := diskToKlein_hasFDerivAt z
  obtain ⟨hpz, hsz⟩ := diskPoint_readout p hp
  change diskToKlein z = p at hpz
  change (1 - normSq z) / k = Real.sqrt (d p) at hsz
  have hP : 2 * z.re / k = p.1 ∧ 2 * z.im / k = p.2 :=
    ⟨congrArg Prod.fst hpz, congrArg Prod.snd hpz⟩
  have hlin (q : Plane) : D q = q.1 * A + q.2 * B := by
    have he : q = q.1 • ((1, 0) : Plane) + q.2 • ((0, 1) : Plane) := by
      apply Prod.ext <;> simp [smul_eq_mul]
    calc
      D q = D (q.1 • ((1, 0) : Plane) + q.2 • ((0, 1) : Plane)) :=
        congrArg D he
      _ = q.1 * A + q.2 * B := by rw [map_add, map_smul, map_smul]; rfl
  have hDf : HasFDerivAt f D (diskToKlein z) := hpz.symm ▸ hD
  have hd : fderiv ℝ (f ∘ diskToKlein) z = D.comp J := (hDf.comp z hJ).fderiv
  have hsA : 2 * z.re = p.1 * k := (div_eq_iff hk.ne').mp hP.1
  have hsB : 2 * z.im = p.2 * k := (div_eq_iff hk.ne').mp hP.2
  have h₁ : D (J 1) = (2 / k) * (A - z.re * (p.1 * A + p.2 * B)) := by
    rw [hJv, hlin]
    simp only [one_re, one_im, mul_one, mul_zero, add_zero, zero_div,
      Prod.fst, Prod.snd]
    change (2 / k - 4 * z.re * z.re / k ^ 2) * A +
      (0 - 4 * z.im * z.re / k ^ 2) * B = _
    field_simp [hk.ne']
    linear_combination -(2 * z.re * A) * hsA - (2 * z.re * B) * hsB
  have h₂ : D (J I) = (2 / k) * (B - z.im * (p.1 * A + p.2 * B)) := by
    rw [hJv, hlin]
    simp only [I_re, I_im, mul_one, mul_zero, zero_add, zero_div,
      Prod.fst, Prod.snd]
    change (0 - 4 * z.re * z.im / k ^ 2) * A +
      (2 / k - 4 * z.im * z.im / k ^ 2) * B = _
    field_simp [hk.ne']
    linear_combination -(2 * z.im * A) * hsA - (2 * z.im * B) * hsB
  change fullCoframe (f ∘ diskToKlein) z =
    (Real.sqrt (d p) : ℂ) * ((A : ℂ) - I * (B : ℂ) -
      conj z * ((p.1 * A + p.2 * B : ℝ) : ℂ))
  unfold fullCoframe
  rw [hd]
  simp only [ContinuousLinearMap.comp_apply, h₁, h₂, ← hsz]
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
      I_re, I_im] <;>
    field_simp [hk.ne'] <;> ring

/-- The real pairing of two full coframe derivatives is the inverse Klein
metric applied to the corresponding scalar differentials. -/
theorem fullCoframe_pairing_of_klein {f g : Plane → ℝ} {D E : Plane →L[ℝ] ℝ}
    {p : Plane} (hp : 0 < d p) (hf : HasFDerivAt f D p) (hg : HasFDerivAt g E p) :
    let z := diskPoint p
    let a := D (1, 0)
    let b := D (0, 1)
    let c := E (1, 0)
    let e := E (0, 1)
    (fullCoframe (f ∘ diskToKlein) z * conj (fullCoframe (g ∘ diskToKlein) z)).re =
      d p * (a * c + b * e - (p.1 * a + p.2 * b) * (p.1 * c + p.2 * e)) := by
  let z := diskPoint p
  let a := D (1, 0)
  let b := D (0, 1)
  let c := E (1, 0)
  let e := E (0, 1)
  let u := p.1 * a + p.2 * b
  let v := p.1 * c + p.2 * e
  let k := 1 + normSq z
  have hk : 0 < k := add_pos_of_pos_of_nonneg zero_lt_one (normSq_nonneg z)
  obtain ⟨hpz, _⟩ := diskPoint_readout p hp
  have hx : 2 * z.re = p.1 * k :=
    (div_eq_iff hk.ne').mp (congrArg Prod.fst hpz)
  have hy : 2 * z.im = p.2 * k :=
    (div_eq_iff hk.ne').mp (congrArg Prod.snd hpz)
  have hu : a * z.re + b * z.im = k * u / 2 := by
    dsimp only [u]
    linear_combination (a / 2) * hx + (b / 2) * hy
  have hv : c * z.re + e * z.im = k * v / 2 := by
    dsimp only [v]
    linear_combination (c / 2) * hx + (e / 2) * hy
  change (fullCoframe (f ∘ diskToKlein) z * conj (fullCoframe (g ∘ diskToKlein) z)).re =
    d p * (a * c + b * e - u * v)
  rw [fullCoframe_of_klein hp hf, fullCoframe_of_klein hp hg]
  change (((Real.sqrt (d p) : ℂ) * ((a : ℂ) - I * (b : ℂ) - conj z * (u : ℂ))) *
      conj ((Real.sqrt (d p) : ℂ) * ((c : ℂ) - I * (e : ℂ) - conj z * (v : ℂ)))).re = _
  calc
    _ = (Real.sqrt (d p)) ^ 2 *
        ((a - z.re * u) * (c - z.re * v) + (b - z.im * u) * (e - z.im * v)) := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, I_re, I_im]
      ring
    _ = d p * (a * c + b * e - (a * z.re + b * z.im) * v -
        (c * z.re + e * z.im) * u + normSq z * u * v) := by
      rw [Real.sq_sqrt hp.le, Complex.normSq_apply]
      ring
    _ = _ := by
      rw [hu, hv]
      dsimp only [k]
      ring

/-- In the same orthonormal frame, replacing each Wirtinger coefficient
by half the full coframe derivative gives the factor used in quadrature. -/
theorem variation_fullCoframe (phase η A B : ℂ) (hphase : normSq phase = 1) :
    -8 * (I * η * (conj phase) ^ 2 * ((A / 2) * phase) * ((B / 2) * phase)).re =
      -2 * (I * η * A * B).re := by
  rw [FormPullback.phase_variation phase (I * η) (A / 2) (B / 2) hphase]
  have he : I * η * (A / 2) * (B / 2) = (1 / 4 : ℂ) * (I * η * A * B) := by ring
  rw [he, Complex.mul_re]
  norm_num [Complex.div_re] <;> ring

end Bolza.KYBall.KleinDiskCoframe

#print axioms Bolza.KYBall.KleinDiskCoframe.fullCoframe_of_klein
#print axioms Bolza.KYBall.KleinDiskCoframe.variation_fullCoframe
#print axioms Bolza.KYBall.KleinDiskCoframe.fullCoframe_pairing_of_klein
