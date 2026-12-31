/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaDiskBanks
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaRimSigns

open Set Metric
open scoped Topology

private theorem sphere_real_ends {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) (hi : w.im = 0) :
    w = -1 ∨ w = 1 := by
  have hn := mem_sphere_zero_iff_norm.mp hw
  have hz : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [hi])
  rw [hz, Complex.norm_real, Real.norm_eq_abs] at hn
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hn with h | h
  · exact Or.inr (hz.trans (by rw [h, Complex.ofReal_one]))
  · exact Or.inl (hz.trans (by rw [h, Complex.ofReal_neg, Complex.ofReal_one]))

private theorem rim_inner_of_ne_ends {α : Path (-1 : ℂ) 1} {t : unitInterval}
    (h₀ : α t ≠ -1) (h₁ : α t ≠ 1) : t ∈ Ioo (0 : unitInterval) 1 := by
  refine ⟨lt_of_le_of_ne t.property.1 ?_, lt_of_le_of_ne t.property.2 ?_⟩
  · intro ht
    exact h₀ ((congrArg α ht.symm).trans α.source)
  · intro ht
    exact h₁ ((congrArg α ht).trans α.target)

private theorem rim_sign {α : Path (-1 : ℂ) 1} (hi : Function.Injective α)
    (hs : range α ⊆ sphere 0 1) :
    (∀ t ∈ Ioo (0 : unitInterval) 1, 0 < (α t).im) ∨
      (∀ t ∈ Ioo (0 : unitInterval) 1, (α t).im < 0) := by
  let f (t : unitInterval) := (α t).im
  have hf : Continuous f := Complex.continuous_im.comp α.continuous
  have hn (t : unitInterval) (ht : t ∈ Ioo (0 : unitInterval) 1) : f t ≠ 0 := by
    intro he
    rcases sphere_real_ends (hs (mem_range_self t)) he with h | h
    · exact ht.1.ne' (hi (h.trans α.source.symm))
    · exact ht.2.ne (hi (h.trans α.target.symm))
  exact isPreconnected_Ioo.mapsTo_Ioi_or_Iio hf.continuousOn hn

private theorem rim_meets_imaginary {α : Path (-1 : ℂ) 1}
    (hs : range α ⊆ sphere 0 1) :
    ∃ t ∈ Ioo (0 : unitInterval) 1, (α t).re = 0 ∧ ((α t).im = 1 ∨ (α t).im = -1) := by
  let f (t : unitInterval) := (α t).re
  have hf : Continuous f := Complex.continuous_re.comp α.continuous
  have hI : (0 : ℝ) ∈ Icc (f 0) (f 1) := by
    change (α 0).re ≤ 0 ∧ 0 ≤ (α 1).re
    rw [α.source, α.target]
    norm_num
  obtain ⟨t, ht⟩ := intermediate_value_univ (0 : unitInterval) 1 hf hI
  have ht' : (α t).re = 0 := ht
  have hint := rim_inner_of_ne_ends (α := α)
    (fun e => by rw [e] at ht'; norm_num at ht')
    (fun e => by rw [e] at ht'; norm_num at ht')
  have hz : α t = ((α t).im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [ht', Complex.mul_re, Complex.mul_im]
  have hn := mem_sphere_zero_iff_norm.mp (hs (mem_range_self t))
  rw [hz, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at hn
  exact ⟨t, hint, ht', (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hn⟩

/-- An ideal-circle arc from −1 to 1 has one strict height sign in its
interior. The other arc in a two-arc split has the opposite sign. -/
theorem rim_height_product {α γ : Path (-1 : ℂ) 1}
    (hiα : Function.Injective α) (hiγ : Function.Injective γ)
    (hα : range α ⊆ sphere 0 1) (hγ : range γ ⊆ sphere 0 1)
    (hends : range α ∩ range γ = {(-1 : ℂ), 1})
    {s t : unitInterval} (hs : s ∈ Ioo (0 : unitInterval) 1) (ht : t ∈ Ioo (0 : unitInterval) 1) :
    (α s).im * (γ t).im < 0 := by
  obtain ⟨u, hu, hur, hui⟩ := rim_meets_imaginary hα
  obtain ⟨v, hv, hvr, hvi⟩ := rim_meets_imaginary hγ
  have hd : (α u).im ≠ (γ v).im := by
    intro he
    have he' : α u = γ v := Complex.ext (hur.trans hvr.symm) he
    have hm : α u ∈ ({(-1 : ℂ), 1} : Set ℂ) := by
      rw [← hends]
      exact ⟨mem_range_self u, ⟨v, he'.symm⟩⟩
    rcases Set.mem_insert_iff.mp hm with h | h
    · rw [h] at hur
      norm_num at hur
    · rw [Set.mem_singleton_iff.mp h] at hur
      norm_num at hur
  rcases rim_sign hiα hα with ha | ha <;> rcases rim_sign hiγ hγ with hg | hg
  · exfalso
    apply hd
    have h₁ := ha u hu
    have h₂ := hg v hv
    rcases hui with h | h <;> rcases hvi with k | k <;> linarith
  · exact mul_neg_of_pos_of_neg (ha s hs) (hg t ht)
  · exact mul_neg_of_neg_of_pos (ha s hs) (hg t ht)
  · exfalso
    apply hd
    have h₁ := ha u hu
    have h₂ := hg v hv
    rcases hui with h | h <;> rcases hvi with k | k <;> linarith

/-- Points away from the ends of the same ideal arc have heights of the
same strict sign. -/
theorem same_rim_height_product {α : Path (-1 : ℂ) 1} (hi : Function.Injective α)
    (hs : range α ⊆ sphere 0 1) {u v : ℂ}
    (hu : u ∈ range α) (hv : v ∈ range α)
    (hu' : u.im ≠ 0) (hv' : v.im ≠ 0) : 0 < u.im * v.im := by
  obtain ⟨s, rfl⟩ := hu
  obtain ⟨t, rfl⟩ := hv
  have h (q : unitInterval) (hq : (α q).im ≠ 0) : q ∈ Ioo (0 : unitInterval) 1 :=
    rim_inner_of_ne_ends (fun e => hq (by rw [e]; simp)) (fun e => hq (by rw [e]; simp))
  rcases rim_sign hi hs with hpos | hneg
  · exact mul_pos (hpos s (h s hu')) (hpos t (h t hv'))
  · exact mul_pos_of_neg_of_neg (hneg s (h s hu')) (hneg t (h t hv'))

/-- Points with nonzero height on opposite rim arcs have opposite signs. -/
theorem opposite_rim_height_of_mem {α γ : Path (-1 : ℂ) 1}
    (hiα : Function.Injective α) (hiγ : Function.Injective γ)
    (hα : range α ⊆ sphere 0 1) (hγ : range γ ⊆ sphere 0 1)
    (hends : range α ∩ range γ = {(-1 : ℂ), 1}) {u v : ℂ}
    (hu : u ∈ range α) (hv : v ∈ range γ) (hu' : u.im ≠ 0) (hv' : v.im ≠ 0) :
    u.im * v.im < 0 := by
  obtain ⟨s, rfl⟩ := hu
  obtain ⟨t, rfl⟩ := hv
  apply rim_height_product hiα hiγ hα hγ hends
  · exact rim_inner_of_ne_ends (fun e => hu' (by rw [e]; simp)) (fun e => hu' (by rw [e]; simp))
  · exact rim_inner_of_ne_ends (fun e => hv' (by rw [e]; simp)) (fun e => hv' (by rw [e]; simp))

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaRimSigns
