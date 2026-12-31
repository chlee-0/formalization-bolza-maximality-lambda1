/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartNativeHalfspaces
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.SupportingChordCrossing

open Set Topology
open ThinPartFermi (Plane)

def affinePoint (p q : Plane) (t : ℝ) : Plane := (1 - t) • p + t • q

def orient (p q r : Plane) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

private theorem orient_continuous : Continuous (fun u : Plane × Plane × Plane => orient u.1 u.2.1 u.2.2) := by
  unfold orient
  fun_prop

private theorem orient_affine (p q r s : Plane) (t : ℝ) :
    orient p q (affinePoint r s t) = (1 - t) * orient p q r + t * orient p q s := by
  simp only [orient, affinePoint, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem affinePoint_of_orient_zero {p q r : Plane} (hpq : p ≠ q) (h : orient p q r = 0) :
    ∃ t : ℝ, affinePoint p q t = r := by
  by_cases hx : q.1 = p.1
  · have hy : q.2 - p.2 ≠ 0 := sub_ne_zero.mpr fun he => hpq (Prod.ext hx.symm he.symm)
    have hr : r.1 = p.1 := by
      simp only [orient, hx, sub_self, zero_mul, zero_sub, neg_eq_zero] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hy)
    refine ⟨(r.2 - p.2) / (q.2 - p.2), Prod.ext ?_ ?_⟩
    · simp only [affinePoint, Prod.fst_add, Prod.smul_fst, smul_eq_mul, hx, hr]
      ring
    · simp only [affinePoint, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp [hy] <;> ring
  · have hdx := sub_ne_zero.mpr hx
    refine ⟨(r.1 - p.1) / (q.1 - p.1), Prod.ext ?_ ?_⟩
    · simp only [affinePoint, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      field_simp [hdx] <;> ring
    · simp only [affinePoint, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp [hdx]
      unfold orient at h
      nlinarith only [h]

private theorem orient_on_segment {p q w : Plane} (hw : w ∈ openSegment ℝ p q) : orient p q w = 0 := by
  rw [openSegment_eq_image] at hw
  obtain ⟨t, _, rfl⟩ := hw
  change orient p q (affinePoint p q t) = 0
  have h₀ : orient p q p = 0 := by simp [orient]
  have h₁ : orient p q q = 0 := by unfold orient; ring
  rw [orient_affine, h₀, h₁, mul_zero, mul_zero, add_zero]

private theorem weight_bounds (p q r : Plane) (t : ℝ) (he : affinePoint p q t = r)
    (f g : Plane → ℝ)
    (hf : f (affinePoint p q t) = (1 - t) * f p + t * f q)
    (hg : g (affinePoint p q t) = (1 - t) * g p + t * g q)
    (hf₀ : f p = 0) (hf₁ : 0 < f q) (hfr : 0 < f r)
    (hg₀ : 0 < g p) (hg₁ : g q = 0) (hgr : 0 < g r) : 0 < t ∧ t < 1 := by
  rw [he, hf₀, mul_zero, zero_add] at hf
  rw [he, hg₁, mul_zero, add_zero] at hg
  have hfr' : 0 < t * f q := hf ▸ hfr
  have hgr' : 0 < (1 - t) * g p := hg ▸ hgr
  exact ⟨pos_of_mul_pos_left hfr' hf₁.le, sub_pos.mp (pos_of_mul_pos_left hgr' hg₀.le)⟩

private theorem orient_ne_of_supports (f : Fin 4 → Plane → ℝ)
    (haf : ∀ i p q t, f i (affinePoint p q t) = (1 - t) * f i p + t * f i q)
    (v : Fin 4 → Plane) (hdiag : ∀ i, f i (v i) = 0)
    (hoff : ∀ i j, i ≠ j → 0 < f i (v j)) (j : Fin 4) (hj0 : j ≠ 0) (hj1 : j ≠ 1) :
    orient (v 0) (v 1) (v j) ≠ 0 := by
  have hv : v 0 ≠ v 1 := by
    intro he
    exact (hoff 0 1 (by norm_num)).ne' (he ▸ hdiag 0)
  intro he
  obtain ⟨t, ht⟩ := affinePoint_of_orient_zero hv he
  obtain ⟨ht₀, ht₁⟩ := weight_bounds _ _ _ t ht (f 0) (f 1) (haf 0 _ _ t) (haf 1 _ _ t)
    (hdiag 0) (hoff 0 1 (by norm_num)) (hoff 0 j hj0.symm)
    (hoff 1 0 (by norm_num)) (hdiag 1) (hoff 1 j hj1.symm)
  have h := haf j (v 0) (v 1) t
  rw [ht, hdiag j] at h
  exact (add_pos (mul_pos (sub_pos.mpr ht₁) (hoff j 0 hj0))
    (mul_pos ht₀ (hoff j 1 hj1))).ne' h.symm

private theorem orient_same_sign (f : Fin 4 → Plane → ℝ)
    (haf : ∀ i p q t, f i (affinePoint p q t) = (1 - t) * f i p + t * f i q)
    (p q : Fin 4 → Plane) (hd : ∀ i, f i (p i) = 0 ∧ f i (q i) = 0)
    (hs : ∀ i j, i ≠ j → 0 < f i (p j) ∧ 0 < f i (q j))
    (j : Fin 4) (hj0 : j ≠ 0) (hj1 : j ≠ 1) :
    (0 < orient (p 0) (p 1) (p j) ∧ 0 < orient (q 0) (q 1) (q j)) ∨
    (orient (p 0) (p 1) (p j) < 0 ∧ orient (q 0) (q 1) (q j) < 0) := by
  let v (s : unitInterval) (i : Fin 4) := affinePoint (p i) (q i) s
  have hcont (i : Fin 4) : Continuous (fun s : unitInterval => v s i) := by
    unfold v affinePoint
    fun_prop
  let d := fun s : unitInterval => orient (v s 0) (v s 1) (v s j)
  have hdcont : Continuous d := orient_continuous.comp ((hcont 0).prodMk ((hcont 1).prodMk (hcont j)))
  have hn (s : unitInterval) : d s ≠ 0 := by
    apply orient_ne_of_supports f haf (v s) ?_ ?_ j hj0 hj1
    · intro i
      change f i (affinePoint (p i) (q i) s) = 0
      rw [haf, (hd i).1, (hd i).2, mul_zero, mul_zero, add_zero]
    · intro i k hik
      change 0 < f i (affinePoint (p k) (q k) s)
      rw [haf]
      by_cases h : (s : ℝ) = 0
      · simpa only [h, sub_zero, one_mul, zero_mul, add_zero] using (hs i k hik).1
      · exact add_pos_of_nonneg_of_pos
          (mul_nonneg (sub_nonneg.mpr s.property.2) (hs i k hik).1.le)
          (mul_pos (lt_of_le_of_ne s.property.1 (Ne.symm h)) (hs i k hik).2)
  have hstart (i : Fin 4) : v 0 i = p i := by change affinePoint (p i) (q i) 0 = _; simp [affinePoint]
  have hend (i : Fin 4) : v 1 i = q i := by change affinePoint (p i) (q i) 1 = _; simp [affinePoint]
  rcases (isPreconnected_univ : IsPreconnected (univ : Set unitInterval)).mapsTo_Ioi_or_Iio
    hdcont.continuousOn (fun s _ => hn s) with hp | hm
  · have h₀ : 0 < d 0 := hp (mem_univ 0)
    have h₁ : 0 < d 1 := hp (mem_univ 1)
    exact Or.inl ⟨by simpa only [d, hstart] using h₀, by simpa only [d, hend] using h₁⟩
  · have h₀ : d 0 < 0 := hm (mem_univ 0)
    have h₁ : d 1 < 0 := hm (mem_univ 1)
    exact Or.inr ⟨by simpa only [d, hstart] using h₀, by simpa only [d, hend] using h₁⟩

/-- Sliding each of four endpoints along its own distinct supporting line
preserves the crossing of the two open chords. Positivity at the other
three supports excludes the collinear degeneracies during the slide. -/
theorem crossing_of_sliding_endpoints (f : Fin 4 → Plane → ℝ)
    (haf : ∀ i p q t, f i (affinePoint p q t) = (1 - t) * f i p + t * f i q)
    (p q : Fin 4 → Plane) (hd : ∀ i, f i (p i) = 0 ∧ f i (q i) = 0)
    (hs : ∀ i j, i ≠ j → 0 < f i (p j) ∧ 0 < f i (q j))
    (hcross : (openSegment ℝ (p 0) (p 1) ∩ openSegment ℝ (p 2) (p 3)).Nonempty) :
    (openSegment ℝ (q 0) (q 1) ∩ openSegment ℝ (q 2) (q 3)).Nonempty := by
  obtain ⟨w, hw₀, hw₁⟩ := hcross
  have h := orient_on_segment hw₀
  rw [openSegment_eq_image] at hw₁
  obtain ⟨u, hu, rfl⟩ := hw₁
  change orient (p 0) (p 1) (affinePoint (p 2) (p 3) u) = 0 at h
  rw [orient_affine] at h
  have hu₀ : 0 < u := hu.1
  have hu₁ : 0 < 1 - u := sub_pos.mpr hu.2
  let a := orient (q 0) (q 1) (q 2)
  let b := orient (q 0) (q 1) (q 3)
  have hab : (0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b) := by
    rcases orient_same_sign f haf p q hd hs 2 (by norm_num) (by norm_num) with h₂ | h₂ <;>
      rcases orient_same_sign f haf p q hd hs 3 (by norm_num) (by norm_num) with h₃ | h₃
    · exact False.elim ((add_pos (mul_pos hu₁ h₂.1) (mul_pos hu₀ h₃.1)).ne' h)
    · exact Or.inl ⟨h₂.2, h₃.2⟩
    · exact Or.inr ⟨h₂.2, h₃.2⟩
    · exact False.elim ((add_neg (mul_neg_of_pos_of_neg hu₁ h₂.1)
        (mul_neg_of_pos_of_neg hu₀ h₃.1)).ne h)
  let t := a / (a - b)
  have ht : t ∈ Ioo (0 : ℝ) 1 := by
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hpos : 0 < a - b := by linarith
      exact ⟨div_pos ha hpos, (div_lt_iff₀ hpos).mpr (by linarith)⟩
    · have hneg : a - b < 0 := by linarith
      exact ⟨div_pos_of_neg_of_neg ha hneg, (div_lt_iff_of_neg hneg).mpr (by linarith)⟩
  let v := affinePoint (q 2) (q 3) t
  have ht' : a - b ≠ 0 := by rcases hab with h | h <;> linarith [h.1, h.2]
  have hv : orient (q 0) (q 1) v = 0 := by
    change orient (q 0) (q 1) (affinePoint (q 2) (q 3) t) = 0
    rw [orient_affine]
    change (1 - t) * a + t * b = 0
    dsimp only [t]
    field_simp [ht'] <;> ring
  have hn : q 0 ≠ q 1 := fun h => ((hs 0 1 (by norm_num)).2).ne' (h ▸ (hd 0).2)
  obtain ⟨s, hv'⟩ := affinePoint_of_orient_zero hn hv
  have hpos (i : Fin 4) (h₂ : i ≠ 2) (h₃ : i ≠ 3) : 0 < f i v := by
    change 0 < f i (affinePoint (q 2) (q 3) t)
    rw [haf]
    exact add_pos (mul_pos (sub_pos.mpr ht.2) (hs i 2 h₂).2) (mul_pos ht.1 (hs i 3 h₃).2)
  have hs' := weight_bounds _ _ _ s hv' (f 0) (f 1) (haf 0 _ _ s) (haf 1 _ _ s)
    (hd 0).2 (hs 0 1 (by norm_num)).2 (hpos 0 (by norm_num) (by norm_num))
    (hs 1 0 (by norm_num)).2 (hd 1).2 (hpos 1 (by norm_num) (by norm_num))
  refine ⟨v, ?_, ?_⟩ <;> rw [openSegment_eq_image]
  · exact ⟨s, hs', hv'⟩
  · exact ⟨t, ht, rfl⟩

end Bolza.PaperSkeleton.MetricPants.SupportingChordCrossing
