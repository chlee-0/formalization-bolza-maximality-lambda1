/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakTriple.AnnularCut
import TauCeti.Analysis.Normed.Module.FilledHull
import Bolza.PaperSkeleton.MetricPants.ReferenceArcContacts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Module-compatible port of the radial cut in Bolza.PeakDuplicate.RadialBanks. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesNestedRayCut

open Set Metric Topology TauCeti Bornology
open Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain (inside inside_open)
open Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Inputs (Seam)
open Bolza.PaperSkeleton.MetricPants.ReferenceArcContacts
open Bolza.PeakTriple.AnnularCut

private def radial (z : ℂ) (m t : ℝ) : ℂ := z + (↑(m * (t - 1 / 4)) : ℂ)

private theorem radial_continuous (z : ℂ) (m : ℝ) : Continuous (radial z m) :=
  continuous_const.add (Complex.continuous_ofReal.comp
    (continuous_const.mul (continuous_id.sub continuous_const)))

private theorem radial_injective (z : ℂ) {m : ℝ} (hm : m ≠ 0) :
    Function.Injective (radial z m) := by
  intro t u he
  have hr := congrArg Complex.re he
  simp only [radial, Complex.add_re, Complex.ofReal_re] at hr
  have he' := mul_left_cancel₀ hm (add_left_cancel hr)
  linarith only [he']

private theorem exit_contacts {O I : Set ℂ} (hO : IsJordanCurve O) (hI : IsJordanCurve I)
    (hOI : filledHull I ⊆ inside O) (f : Parameter → ℂ) (hf : Continuous f)
    (a b : Parameter) (hab : a ≤ b) (ha : f a ∈ inside I)
    (hb : f b ∉ filledHull O) :
    ∃ i o : Parameter, a < i ∧ i < o ∧ f i ∈ I ∧ f o ∈ O ∧
      ∀ t : Parameter, i < t → t < o → f t ∈ inside O \ filledHull I := by
  let outer := f ⁻¹' (inside O)ᶜ
  let inner := f ⁻¹' filledHull I
  have hOc : IsClosed (filledHull O) := hO.isClosed.isClosed_filledHull
  have hIc : IsClosed (filledHull I) := hI.isClosed.isClosed_filledHull
  obtain ⟨o, hao, _, ho, hbefore⟩ := first_contact (B := outer)
    ((inside_open hO).isClosed_compl.preimage hf) hab
    (show a ∉ outer from fun h => h (hOI ha.1))
    (show b ∈ outer from fun h => hb h.1)
  have hoH : f o ∈ filledHull O := by
    by_contra hn
    exact first_contact_not_open (B := outer) (U := f ⁻¹' (filledHull O)ᶜ)
      (hOc.isOpen_compl.preimage hf) (fun _ h h' => h h'.1) hao hbefore hn
  have hoO : f o ∈ O := by
    by_contra hn
    exact ho ⟨hoH, hn⟩
  obtain ⟨i, hai, hio, hi, hafter⟩ := last_contact (B := inner) (hIc.preimage hf) hao.le
    (show a ∈ inner from ha.1) (show o ∉ inner from fun h => ho (hOI h))
  have hi' : f i ∉ inside I := last_contact_not_open (B := inner) (U := f ⁻¹' inside I)
    ((inside_open hI).preimage hf) (fun _ h => h.1) hio hafter
  have hai' : a < i := lt_of_le_of_ne hai (fun he => hi' (he ▸ ha))
  have hiI : f i ∈ I := by
    by_contra hn
    exact hi' ⟨hi, hn⟩
  refine ⟨i, o, hai', hio, hiI, hoO, ?_⟩
  intro t hit hto
  exact ⟨not_not.mp (hbefore t (hai.trans hit.le) hto), hafter t hit hto.le⟩

/-- The last inner-hull contact before the first outer exit gives a
proper bank along either horizontal ray from the inner domain. -/
private theorem exists_radial_bank {O I : Set ℂ} (hO : IsJordanCurve O) (hI : IsJordanCurve I)
    (hOI : filledHull I ⊆ inside O) {z : ℂ} (hz : z ∈ inside I)
    {δ : ℝ} (hδ : |δ| = 1) :
    ∃ u ∈ I, ∃ v ∈ O, ∃ S : Seam (inside O \ filledHull I) u v,
      ∀ w ∈ range S.path, 0 < δ * (w.re - z.re) := by
  have hbounded : IsBounded (filledHull O) :=
    isBounded_filledHull.mpr hO.isCompact.isBounded
  obtain ⟨R, hR, hball⟩ := hbounded.subset_closedBall_lt 0 z
  let c := 4 * (R + 1)
  let m := δ * c
  have hc : 0 < c := by dsimp [c]; linarith
  have hδne : δ ≠ 0 := by
    intro he
    simp [he] at hδ
  have hm : m ≠ 0 := mul_ne_zero hδne hc.ne'
  let a : Parameter := ⟨1 / 4, by norm_num, by norm_num⟩
  let b : Parameter := ⟨1 / 2, by norm_num, by norm_num⟩
  let f (t : Parameter) := radial z m (t : ℝ)
  have hf : Continuous f := (radial_continuous z m).comp continuous_subtypeVal
  have ha : f a ∈ inside I := by
    change z + (↑(m * (1 / 4 - 1 / 4)) : ℂ) ∈ inside I
    simpa only [sub_self, mul_zero, Complex.ofReal_zero, add_zero] using hz
  have hb : f b ∉ filledHull O := by
    intro h
    have he := mem_closedBall.mp (hball h)
    change dist (z + (↑(m * (1 / 2 - 1 / 4)) : ℂ)) z ≤ R at he
    have hmul : m * (1 / 2 - 1 / 4) = δ * (R + 1) := by dsimp [m, c]; ring
    rw [hmul, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, hδ, one_mul, abs_of_pos (by linarith : 0 < R + 1)] at he
    linarith
  obtain ⟨i, o, hai, hio, hi, ho, hmid⟩ := exit_contacts hO hI hOI f hf a b
    (by change (1 : ℝ) / 4 ≤ 1 / 2; norm_num) ha hb
  let pos (t : unitInterval) : ℝ := i.val + (t : ℝ) * (o.val - i.val)
  have hpos : Continuous pos := continuous_const.add (continuous_subtypeVal.mul continuous_const)
  have hio' : (i : ℝ) < o := hio
  have hlo (t : unitInterval) : (i : ℝ) ≤ pos t :=
    le_add_of_nonneg_right (mul_nonneg t.property.1 (sub_nonneg.mpr hio'.le))
  have hhi (t : unitInterval) : pos t ≤ (o : ℝ) := by
    have ht := mul_le_of_le_one_left (sub_nonneg.mpr hio'.le) t.property.2
    change (i : ℝ) + (t : ℝ) * ((o : ℝ) - i) ≤ o
    linarith
  let p : Path (f i) (f o) :=
    ⟨⟨fun t => radial z m (pos t), (radial_continuous z m).comp hpos⟩,
      by change radial z m ((i : ℝ) + 0 * ((o : ℝ) - i)) = radial z m i; simp,
      by
        change radial z m ((i : ℝ) + 1 * ((o : ℝ) - i)) = radial z m o
        rw [show (i : ℝ) + 1 * ((o : ℝ) - i) = o from by ring]⟩
  refine ⟨f i, hi, f o, ho, ⟨p, ?_, ?_⟩, ?_⟩
  · intro t t' he
    have ht := radial_injective z hm (show radial z m (pos t) = radial z m (pos t') from he)
    change (i : ℝ) + (t : ℝ) * ((o : ℝ) - i) =
      (i : ℝ) + (t' : ℝ) * ((o : ℝ) - i) at ht
    exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.mpr hio'.ne') (add_left_cancel ht))
  · rintro _ ⟨⟨t, rfl⟩, hnot⟩
    have hti : (i : ℝ) < pos t := lt_of_le_of_ne (hlo t) (fun he =>
      hnot (Or.inl (congrArg (radial z m) he.symm)))
    have hto : pos t < (o : ℝ) := lt_of_le_of_ne (hhi t) (fun he =>
      hnot (Or.inr (congrArg (radial z m) he)))
    let q : Parameter := ⟨pos t, i.property.1.trans hti, hto.trans o.property.2⟩
    exact hmid q hti hto
  · rintro _ ⟨t, rfl⟩
    have hai' : (1 : ℝ) / 4 < i := hai
    have ht : 0 < pos t - 1 / 4 := sub_pos.mpr (hai'.trans_le (hlo t))
    have hδsq : δ ^ 2 = 1 := by rw [← sq_abs, hδ, one_pow]
    change 0 < δ * ((radial z m (pos t)).re - z.re)
    have he : δ * ((radial z m (pos t)).re - z.re) = δ ^ 2 * (c * (pos t - 1 / 4)) := by
      simp only [radial, Complex.add_re, Complex.ofReal_re, m]
      ring
    rw [he, hδsq, one_mul]
    exact mul_pos hc ht

/-- Two opposite rays furnish a planar annular cut. The strip on each
ray is chosen between its last inner contact and first outer exit. -/
theorem exists_nested_ray_cut {O I : Set ℂ} (hO : IsJordanCurve O) (hI : IsJordanCurve I)
    (hOI : filledHull I ⊆ inside O) : ∃ P : Cut, P.outer = O ∧ P.inner = I := by
  obtain ⟨z, hz⟩ := hI.isConnected_filledHull_sdiff.nonempty
  obtain ⟨u, hu, v, hv, A, ha⟩ := exists_radial_bank hO hI hOI hz
    (δ := 1) (by norm_num)
  obtain ⟨u', hu', v', hv', B, hb⟩ := exists_radial_bank hO hI hOI hz
    (δ := -1) (by norm_num)
  have hdis : Disjoint (range A.path) (range B.path) := disjoint_left.mpr fun w hw hw' => by
    have h := ha w hw
    have h' := hb w hw'
    linarith
  have hOut : v ≠ v' := fun he =>
    disjoint_left.mp hdis A.path.target_mem_range (he.symm ▸ B.path.target_mem_range)
  have hIn : u ≠ u' := fun he =>
    disjoint_left.mp hdis A.path.source_mem_range (he.symm ▸ B.path.source_mem_range)
  obtain ⟨α⟩ := exists_rim_arcs hO hv hv' hOut
  obtain ⟨β⟩ := exists_rim_arcs hI hu hu' hIn
  let A' : Seam (inside O \ filledHull I) v u :=
    ⟨A.path.symm, A.injective.comp unitInterval.symm_involutive.injective, by
      rw [Path.symm_range, pair_comm]
      exact A.proper⟩
  exact ⟨⟨O, I, v, v', u, u', α, β, hOI, A', B, by
    change Disjoint (range A.path.symm) (range B.path)
    rwa [Path.symm_range]⟩, rfl, rfl⟩

end Bolza.G4TorusSidesNestedRayCut
