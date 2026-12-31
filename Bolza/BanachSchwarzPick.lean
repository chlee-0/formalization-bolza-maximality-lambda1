/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
@[expose] public section
noncomputable section
open Metric Set
open scoped Topology ComplexConjugate
namespace Bolza.BanachSchwarzPick

theorem fraction_mono {a b r : ℝ} (ha : 0≤a) (hab : a≤b) (hr : 0≤r) (hr1 : r≤1) :
    (a+r)/(1+r*a) ≤ (b+r)/(1+r*b) := by
  have hb : 0≤b := ha.trans hab
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hs : 0≤1-r^2 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) hs]

theorem norm_from_pseudo {x a r : ℝ} (hx : 0≤x) (hx1 : x≤1)
    (ha : 0≤a) (ha1 : a≤1) (hr : 0≤r)
    (hp : (1-r^2*a^2)*x^2-2*(1-r^2)*a*x+a^2-r^2≤0) :
    x≤(a+r)/(1+r*a) := by
  by_contra hn
  have hfirst : 0<(1+r*a)*x-(a+r) := by
    have h := (div_lt_iff₀ (show 0<1+r*a by positivity)).mp (lt_of_not_ge hn)
    nlinarith
  have hax : 0≤1-a*x := by
    have h := mul_le_mul_of_nonneg_left hx1 ha
    nlinarith
  have hsecond : 0<(1-r*a)*x-(a-r) := by
    nlinarith [mul_nonneg hr hax]
  nlinarith [mul_pos hfirst hsecond]

theorem denominator_ne {a u : ℂ} (ha : ‖a‖<1) (hu : ‖u‖≤1) :
    1-conj a*u≠0 := by
  intro h
  have he : conj a*u=1 := (sub_eq_zero.mp h).symm
  have hn := congrArg norm he
  have hmul := mul_le_mul_of_nonneg_left hu (norm_nonneg a)
  simp only [norm_mul,Complex.norm_conj,norm_one] at hn
  nlinarith

theorem normSq_identity (a u : ℂ) :
    Complex.normSq (1-conj a*u)-Complex.normSq (u-a)=
      (1-Complex.normSq a)*(1-Complex.normSq u) := by
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.one_re,Complex.one_im]
  ring

theorem mobius_bound {a u : ℂ} (ha : ‖a‖<1) (hu : ‖u‖≤1) :
    ‖(u-a)/(1-conj a*u)‖≤1 := by
  rw [norm_div]
  apply (div_le_one (norm_pos_iff.mpr (denominator_ne ha hu))).mpr
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h := normSq_identity a u
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at h
  have h1 : 0≤1-‖a‖^2 := by nlinarith [norm_nonneg a]
  have h2 : 0≤1-‖u‖^2 := by nlinarith [norm_nonneg u]
  nlinarith [mul_nonneg h1 h2]


theorem norm_from_mobius {a u : ℂ} {r : ℝ} (ha : ‖a‖<1) (hu : ‖u‖≤1)
    (hr : 0≤r) (hr1 : r≤1) (h : ‖(u-a)/(1-conj a*u)‖≤r) :
    ‖u‖≤(‖a‖+r)/(1+r*‖a‖) := by
  have hn : ‖u-a‖≤r*‖1-conj a*u‖ :=
    (div_le_iff₀ (norm_pos_iff.mpr (denominator_ne ha hu))).mp (by simpa only [norm_div] using h)
  have hs := pow_le_pow_left₀ (norm_nonneg (u-a)) hn 2
  have hnum : ‖u-a‖^2=‖u‖^2+‖a‖^2-2*(u*conj a).re := by
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
      Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  have hden : ‖1-conj a*u‖^2=1+‖a‖^2*‖u‖^2-2*(u*conj a).re := by
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
      Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
      Complex.conj_re,Complex.conj_im,Complex.one_re,Complex.one_im]
    ring
  have hre : (u*conj a).re≤‖u‖*‖a‖ := by
    simpa only [norm_mul,Complex.norm_conj] using Complex.re_le_norm (u*conj a)
  have hp : 0≤1-r^2 := by nlinarith
  apply norm_from_pseudo (norm_nonneg u) hu (norm_nonneg a) ha.le hr
  rw [hnum,mul_pow,hden] at hs
  nlinarith [mul_nonneg hp (sub_nonneg.mpr hre)]

theorem scalar_growth {g : ℂ → ℂ} {a : ℝ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hb : ∀ w∈ball (0:ℂ) 1,‖g w‖≤1)
    (ha : 0≤a) (ha1 : a≤1) (hg0 : ‖g 0‖≤a) {z : ℂ} (hz : ‖z‖<1) :
    ‖g z‖≤(a+‖z‖)/(1+‖z‖*a) := by
  have hzm : z∈ball (0:ℂ) 1 := mem_ball_zero_iff.mpr hz
  by_cases heq : a=1
  · subst a
    simpa only [mul_one,add_comm (1:ℝ),div_self (by positivity : (‖z‖+1)≠0)] using hb z hzm
  have ha' : a<1 := lt_of_le_of_ne ha1 heq
  have hsmall : ‖g 0‖<1 := hg0.trans_lt ha'
  let h : ℂ → ℂ := fun w => (g w-g 0)/(1-conj (g 0)*g w)
  have hden : ∀ w∈ball (0:ℂ) 1,1-conj (g 0)*g w≠0 := fun w hw => denominator_ne hsmall (hb w hw)
  have hh : DifferentiableOn ℂ h (ball 0 1) :=
    (hg.sub_const (g 0)).div ((hg.const_mul (conj (g 0))).const_sub 1) hden
  have hmap : MapsTo h (ball 0 1) (closedBall 0 1) := by
    intro w hw
    simpa only [mem_closedBall_zero_iff] using mobius_bound hsmall (hb w hw)
  have hzero : h 0=0 := by simp [h]
  have hs := Complex.norm_le_norm_of_mapsTo_ball hh hmap hzero hz
  exact (norm_from_mobius hsmall (hb z hzm) (norm_nonneg z) hz.le hs).trans
    (fraction_mono (norm_nonneg (g 0)) hg0 (norm_nonneg z) hz.le)


theorem banach_growth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : ℂ → E} {a : ℝ} (hg : DifferentiableOn ℂ g (ball 0 1))
    (hb : ∀ w∈ball (0:ℂ) 1,‖g w‖≤1) (ha : 0≤a) (ha1 : a≤1)
    (hg0 : ‖g 0‖≤a) {z : ℂ} (hz : ‖z‖<1) :
    ‖g z‖≤(a+‖z‖)/(1+‖z‖*a) := by
  obtain ⟨L,hL,hLz⟩ := exists_dual_vector'' ℂ (g z)
  have hnorm (w : ℂ) : ‖L (g w)‖≤‖g w‖ :=
    (L.le_opNorm (g w)).trans (by simpa using mul_le_mul_of_nonneg_right hL (norm_nonneg (g w)))
  have hs := scalar_growth (L.differentiable.comp_differentiableOn hg)
    (fun w hw => (hnorm w).trans (hb w hw)) ha ha1 ((hnorm 0).trans hg0) hz
  simpa only [Function.comp_apply,hLz,norm_algebraMap',norm_norm] using hs

theorem banach_schwarz_pick_norm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E} {M α : ℝ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hf0 : f 0=0) (hM : 0<M)
    (hb : ∀ w∈ball (0:ℂ) 1,‖f w‖≤M) (hd : ‖deriv f 0‖≤α) (hαM : α≤M)
    {z : ℂ} (hz : ‖z‖<1) :
    ‖f z‖≤M*‖z‖*(α/M+‖z‖)/(1+‖z‖*(α/M)) := by
  have hα : 0≤α := (norm_nonneg _).trans hd
  let g : ℂ → E := fun w => (M:ℂ)⁻¹ • dslope f 0 w
  have hnorm (w : ℂ) : ‖g w‖=‖dslope f 0 w‖/M := by
    change ‖(M:ℂ)⁻¹ • dslope f 0 w‖=_
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hM]
    ring
  have hg : DifferentiableOn ℂ g (ball 0 1) :=
    ((Complex.differentiableOn_dslope (ball_mem_nhds (0:ℂ) zero_lt_one)).mpr hf).const_smul _
  have hmaps : MapsTo f (ball 0 1) (closedBall (f 0) M) := by
    intro w hw
    simpa only [hf0,mem_closedBall_zero_iff] using hb w hw
  have hgb (w : ℂ) (hw : w∈ball (0:ℂ) 1) : ‖g w‖≤1 := by
    rw [hnorm]
    apply (div_le_one hM).mpr
    simpa only [div_one] using Complex.norm_dslope_le_div_of_mapsTo_ball hf hmaps hw
  have hg0 : ‖g 0‖≤α/M := by
    rw [hnorm,dslope_same]
    exact div_le_div_of_nonneg_right hd hM.le
  have hgrow := banach_growth hg hgb (div_nonneg hα hM.le) ((div_le_one hM).mpr hαM) hg0 hz
  have hid := congrArg norm (sub_smul_dslope_of_zero hf0 z)
  simp only [sub_zero,norm_smul] at hid
  calc
    ‖f z‖=‖z‖*‖dslope f 0 z‖ := hid.symm
    _=M*‖z‖*‖g z‖ := by rw [hnorm]; field_simp
    _≤M*‖z‖*((α/M+‖z‖)/(1+‖z‖*(α/M))) :=
      mul_le_mul_of_nonneg_left hgrow (mul_nonneg hM.le (norm_nonneg z))
    _=M*‖z‖*(α/M+‖z‖)/(1+‖z‖*(α/M)) := by ring

theorem banach_schwarz_pick {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E} {M α r : ℝ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hf0 : f 0=0) (hM : 0<M)
    (hb : ∀ w∈ball (0:ℂ) 1,‖f w‖≤M) (hd : ‖deriv f 0‖≤α) (hαM : α≤M)
    (hr : 0≤r) (hr1 : r<1) :
    ‖f (r:ℂ)‖≤M*r*(α/M+r)/(1+r*(α/M)) := by
  have hz : ‖(r:ℂ)‖<1 := by simpa [Complex.norm_real,abs_of_nonneg hr] using hr1
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr] using
    banach_schwarz_pick_norm hf hf0 hM hb hd hαM hz

end Bolza.BanachSchwarzPick

run_cmd do
  for n in [
      ``Bolza.BanachSchwarzPick.fraction_mono,
      ``Bolza.BanachSchwarzPick.norm_from_pseudo,
      ``Bolza.BanachSchwarzPick.denominator_ne,
      ``Bolza.BanachSchwarzPick.normSq_identity,
      ``Bolza.BanachSchwarzPick.mobius_bound,
      ``Bolza.BanachSchwarzPick.norm_from_mobius,
      ``Bolza.BanachSchwarzPick.scalar_growth,
      ``Bolza.BanachSchwarzPick.banach_growth,
      ``Bolza.BanachSchwarzPick.banach_schwarz_pick_norm,
      ``Bolza.BanachSchwarzPick.banach_schwarz_pick] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in value"

#print Bolza.BanachSchwarzPick.fraction_mono
#print axioms Bolza.BanachSchwarzPick.fraction_mono
#print Bolza.BanachSchwarzPick.norm_from_pseudo
#print axioms Bolza.BanachSchwarzPick.norm_from_pseudo
#print Bolza.BanachSchwarzPick.denominator_ne
#print axioms Bolza.BanachSchwarzPick.denominator_ne
#print Bolza.BanachSchwarzPick.normSq_identity
#print axioms Bolza.BanachSchwarzPick.normSq_identity
#print Bolza.BanachSchwarzPick.mobius_bound
#print axioms Bolza.BanachSchwarzPick.mobius_bound
#print Bolza.BanachSchwarzPick.norm_from_mobius
#print axioms Bolza.BanachSchwarzPick.norm_from_mobius
#print Bolza.BanachSchwarzPick.scalar_growth
#print axioms Bolza.BanachSchwarzPick.scalar_growth
#print Bolza.BanachSchwarzPick.banach_growth
#print axioms Bolza.BanachSchwarzPick.banach_growth
#print Bolza.BanachSchwarzPick.banach_schwarz_pick_norm
#print axioms Bolza.BanachSchwarzPick.banach_schwarz_pick_norm
#print Bolza.BanachSchwarzPick.banach_schwarz_pick
#print axioms Bolza.BanachSchwarzPick.banach_schwarz_pick
