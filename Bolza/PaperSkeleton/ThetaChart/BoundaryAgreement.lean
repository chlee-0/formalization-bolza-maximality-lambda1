/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Topology.Algebra.Order.Group

/-! Two homeomorphisms of the plane agree on the lower half-plane. Each conjugates a real Möbius
map of the upper half-plane to a holomorphic map of the common upper image. Then the two
holomorphic maps are equal. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ThetaChart.BoundaryAgreement

open Complex Filter Set Topology

/-- A continuous function on the plane that is zero off the open set `D`, holomorphic on `D` and small at infinity is zero. -/
theorem eq_zero_of_boundary {u : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D) (hne : D ≠ univ) (hu : Continuous u) (hoff : ∀ w ∉ D, u w = 0)
    (hd : DifferentiableOn ℂ u D) (hinf : Tendsto u (cocompact ℂ) (𝓝 0)) : ∀ w, u w = 0 := by
  by_contra! ⟨w₀, h₀⟩
  obtain ⟨m, hm⟩ := (continuous_norm.comp hu).exists_forall_ge' w₀ (by
    have := (hinf.norm).eventually_lt_const (show ‖(0 : ℂ)‖ < ‖u w₀‖ by simpa using h₀)
    exact this.mono fun _ h => h.le)
  have hm : ∀ y, ‖u y‖ ≤ ‖u m‖ := hm
  have m0 : 0 < ‖u m‖ := (norm_pos_iff.mpr h₀).trans_le (hm w₀)
  -- the points where the norm is maximal form an open and closed set
  let S : Set ℂ := {w | ‖u w‖ = ‖u m‖}
  have hS : IsClosed S := isClosed_eq (continuous_norm.comp hu) continuous_const
  have hO : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    have hwD : w ∈ D := by
      by_contra h
      have : ‖u w‖ = ‖u m‖ := hw
      rw [hoff w h, norm_zero] at this
      exact m0.ne this
    have ev := Complex.eventually_eq_of_isLocalMax_norm (f := u) (c := w) (by filter_upwards [hD.mem_nhds hwD] with y hy using hd.differentiableAt (hD.mem_nhds hy))
      (Eventually.of_forall fun y => (hm y).trans_eq hw.symm)
    exact ev.mono fun y hy => (congrArg norm hy).trans hw
  have hall : S = univ := IsClopen.eq_univ ⟨hS, hO⟩ ⟨m, rfl⟩
  obtain ⟨z, hz⟩ := (ne_univ_iff_exists_notMem D).mp hne
  have hzS : z ∈ S := hall.symm ▸ mem_univ z
  have : ‖u z‖ = ‖u m‖ := hzS
  rw [hoff z hz, norm_zero] at this
  exact m0.ne this

/-- The real Möbius map; its value at the pole is not used. -/
def real (a b c d : ℝ) (z : ℂ) : ℂ := (a * z + b) / (c * z + d)

theorem real_im {a b c d : ℝ} (h : a * d - b * c = 1) (z : ℂ) : (real a b c d z).im = z.im / normSq (c * z + d) := by
  rw [real, div_im]
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]
  rw [← sub_div]
  congr 1
  linear_combination z.im * h

/-- `1 / (e(γ z) - e(-i))`, and `0` at the pole of `γ`. -/
private def reading (e : ℂ → ℂ) (a b c d : ℝ) (z : ℂ) : ℂ := if (c : ℂ) * z + d = 0 then 0 else (e (real a b c d z) - e (-I))⁻¹

private theorem tendsto_reading {e : ℂ ≃ₜ ℂ} {a b c d : ℝ} {l : Filter ℂ} (h : Tendsto (real a b c d) l (cocompact ℂ)) :
    Tendsto (reading e a b c d) l (𝓝 0) := by
  have h1 : Tendsto (fun z => e (real a b c d z) - e (-I)) l (cocompact ℂ) := by
    have := (Homeomorph.subRight (e (-I))).isClosedEmbedding.tendsto_cocompact.comp (e.isClosedEmbedding.tendsto_cocompact.comp h)
    exact this
  have h2 : Tendsto (fun z => (e (real a b c d z) - e (-I))⁻¹) l (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact] at h1
    exact (Filter.tendsto_inv₀_cobounded (α := ℂ)).comp h1
  refine squeeze_zero_norm (fun z => ?_) (tendsto_norm_zero.comp h2)
  unfold reading
  split_ifs
  · simp
  · rfl

private theorem ne_pole {a b c d : ℝ} (h : a * d - b * c = 1) {z : ℂ} (hz : (c : ℂ) * z + d = 0) : (a : ℂ) * z + b ≠ 0 := by
  intro h2
  have h' : (a : ℂ) * d - b * c = 1 := by exact_mod_cast h
  have : (1 : ℂ) = 0 := by linear_combination -h' + a * hz - c * h2
  exact one_ne_zero this

private theorem continuousAt_reading (e : ℂ ≃ₜ ℂ) {a b c d : ℝ} (h : a * d - b * c = 1) {z : ℂ} (hz : 0 ≤ z.im) :
    ContinuousAt (reading e a b c d) z := by
  have hn : Continuous fun z : ℂ => (a : ℂ) * z + b := by fun_prop
  have hc : Continuous fun z : ℂ => (c : ℂ) * z + d := by fun_prop
  by_cases h0 : (c : ℂ) * z + d = 0
  · have hv : reading e a b c d z = 0 := if_pos h0
    rw [ContinuousAt, hv]
    -- near the pole, off the pole
    have hP : Tendsto (reading e a b c d) (𝓝 z ⊓ 𝓟 {w | (c : ℂ) * w + d ≠ 0}) (𝓝 0) := by
      apply tendsto_reading
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      have h1 : Tendsto (fun w : ℂ => ‖(a : ℂ) * w + b‖) (𝓝 z ⊓ 𝓟 {w | (c : ℂ) * w + d ≠ 0}) (𝓝 ‖(a : ℂ) * z + b‖) :=
        (hn.norm.tendsto z).mono_left inf_le_left
      have h2 : Tendsto (fun w : ℂ => ‖(c : ℂ) * w + d‖) (𝓝 z ⊓ 𝓟 {w | (c : ℂ) * w + d ≠ 0}) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have := (hc.norm.tendsto z).mono_left (inf_le_left (b := 𝓟 {w | (c : ℂ) * w + d ≠ 0}))
          rwa [h0, norm_zero] at this
        · exact mem_inf_of_right (mem_principal.mpr fun w hw => norm_pos_iff.mpr hw)
      have := h1.pos_mul_atTop (norm_pos_iff.mpr (ne_pole h h0)) h2.inv_tendsto_nhdsGT_zero
      refine this.congr fun w => ?_
      rw [real, norm_div, div_eq_mul_inv]; rfl
    rw [tendsto_def] at hP ⊢
    intro s hs
    have hs' := hP s hs
    rw [mem_inf_principal] at hs'
    filter_upwards [hs'] with w hw
    by_cases hw0 : (c : ℂ) * w + d = 0
    · change reading e a b c d w ∈ s
      rw [reading, if_pos hw0]; exact mem_of_mem_nhds hs
    · exact hw hw0
  · have hγ : ContinuousAt (real a b c d) z := hn.continuousAt.div hc.continuousAt h0
    have hne : e (real a b c d z) - e (-I) ≠ 0 := by
      rw [sub_ne_zero]
      intro he
      have := congrArg im (e.injective he)
      rw [real_im h, neg_im, I_im] at this
      have : 0 ≤ z.im / normSq ((c : ℂ) * z + d) := div_nonneg hz (normSq_nonneg _)
      linarith
    have : ContinuousAt (fun w => (e (real a b c d w) - e (-I))⁻¹) z := ((e.continuous.continuousAt.comp hγ).sub continuousAt_const).inv₀ hne
    refine this.congr ?_
    filter_upwards [hc.continuousAt.eventually_ne h0] with w hw
    rw [reading, if_neg hw]

/-- At infinity the reading has a limit that depends only on the values of `e` on the closed lower half-plane. -/
private theorem limit_reading (f g : ℂ ≃ₜ ℂ) (hfg : ∀ z : ℂ, z.im ≤ 0 → f z = g z) {a b c d : ℝ} (h : a * d - b * c = 1) :
    ∃ L : ℂ, Tendsto (reading f a b c d) (cocompact ℂ) (𝓝 L) ∧ Tendsto (reading g a b c d) (cocompact ℂ) (𝓝 L) := by
  by_cases h0 : c = 0
  · subst h0
    have hd : (d : ℂ) ≠ 0 := by
      intro h'
      have : d = 0 := by exact_mod_cast h'
      simp [this] at h
    have ha : (a : ℂ) ≠ 0 := by
      intro h'
      have : a = 0 := by exact_mod_cast h'
      simp [this] at h
    have hE : real a b 0 d = fun z => (a / d : ℂ) * z + b / d := by
      funext z; simp only [real, ofReal_zero, zero_mul, zero_add, add_div, mul_div_right_comm]
    have ht : Tendsto (real a b 0 d) (cocompact ℂ) (cocompact ℂ) := by
      rw [hE]
      exact (((Homeomorph.mulLeft₀ (a / d : ℂ) (div_ne_zero ha hd)).trans (Homeomorph.addRight (b / d : ℂ))).isClosedEmbedding).tendsto_cocompact
    exact ⟨0, tendsto_reading ht, tendsto_reading ht⟩
  · have hc : (c : ℂ) ≠ 0 := by exact_mod_cast h0
    have h' : (a : ℂ) * d - b * c = 1 := by exact_mod_cast h
    have hden : Tendsto (fun z : ℂ => (c : ℂ) * z + d) (cocompact ℂ) (cocompact ℂ) :=
      (((Homeomorph.mulLeft₀ (c : ℂ) hc).trans (Homeomorph.addRight (d : ℂ))).isClosedEmbedding).tendsto_cocompact
    have hinv : Tendsto (fun z : ℂ => ((c : ℂ) * z + d)⁻¹) (cocompact ℂ) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact] at hden ⊢
      exact (Filter.tendsto_inv₀_cobounded (α := ℂ)).comp hden
    have hne : ∀ᶠ z : ℂ in cocompact ℂ, (c : ℂ) * z + d ≠ 0 := hden.eventually (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact
    have hγ : Tendsto (real a b c d) (cocompact ℂ) (𝓝 (a / c)) := by
      have h1 : Tendsto (fun z : ℂ => (a / c : ℂ) - 1 / c * ((c : ℂ) * z + d)⁻¹) (cocompact ℂ) (𝓝 (a / c - 1 / c * 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
      rw [mul_zero, sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [hne] with z hz
      rw [real]
      field_simp
      linear_combination h'
    have him : ((a : ℂ) / c).im = 0 := by rw [← ofReal_div]; exact ofReal_im _
    have key (e : ℂ ≃ₜ ℂ) : Tendsto (reading e a b c d) (cocompact ℂ) (𝓝 (e (a / c) - e (-I))⁻¹) := by
      have hn : e (a / c) - e (-I) ≠ 0 := by
        rw [sub_ne_zero]
        intro he
        have := congrArg im (e.injective he)
        rw [him, neg_im, I_im] at this
        norm_num at this
      refine ((((e.continuous.tendsto _).comp hγ).sub tendsto_const_nhds).inv₀ hn).congr' ?_
      filter_upwards [hne] with z hz
      rw [reading, if_neg hz]; rfl
    refine ⟨_, key f, ?_⟩
    rw [hfg _ him.le, hfg (-I) (by simp)]
    exact key g

private def fold (z : ℂ) : ℂ := z.re + max z.im 0 * I

private theorem fold_im (z : ℂ) : (fold z).im = max z.im 0 := by simp [fold]

private theorem continuous_fold : Continuous fold := by unfold fold; fun_prop

private theorem fold_upper {z : ℂ} (h : 0 ≤ z.im) : fold z = z := by
  rw [fold, max_eq_left h]; exact re_add_im z

/-- Agreement on the open lower half-plane passes to the closed one. -/
theorem agree_closed (f g : ℂ ≃ₜ ℂ) (h : EqOn f g {z : ℂ | z.im < 0}) (z : ℂ) (hz : z.im ≤ 0) : f z = g z :=
  h.closure f.continuous g.continuous (by rw [closure_setOf_im_lt]; exact hz)

/-- The two upper images are the same set. -/
theorem upper_iff (f g : ℂ ≃ₜ ℂ) (hfg : ∀ z : ℂ, z.im ≤ 0 → f z = g z) (w : ℂ) : 0 < (f.symm w).im ↔ 0 < (g.symm w).im := by
  constructor <;> intro hw <;> by_contra! hn
  · have := hfg _ hn
    rw [g.apply_symm_apply] at this
    rw [← this, f.symm_apply_apply] at hw
    exact hn.not_gt hw
  · have := hfg _ hn
    rw [f.apply_symm_apply] at this
    rw [this, g.symm_apply_apply] at hw
    exact hn.not_gt hw

theorem den_ne {a b c d : ℝ} (h : a * d - b * c = 1) {z : ℂ} (hz : 0 < z.im) : (c : ℂ) * z + d ≠ 0 := by
  intro h0
  have h1 := congrArg im h0
  have h2 := congrArg re h0
  simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, zero_im, add_re, mul_re, sub_zero, zero_re] at h1 h2
  have c0 : c = 0 := (mul_eq_zero.mp h1).resolve_right hz.ne'
  subst c0
  have d0 : d = 0 := by linarith
  simp [d0] at h

/-- **Boundary agreement.** `f` and `g` agree on the closed lower half-plane, `γ` is a real Möbius map, `W₁` and `W₂` are holomorphic on the
upper image and conjugate to `γ` by `f` and `g`. Then `f ∘ γ ∘ f⁻¹ = g ∘ γ ∘ g⁻¹` there. -/
theorem conjugate_eq (f g : ℂ ≃ₜ ℂ) (hfg : ∀ z : ℂ, z.im ≤ 0 → f z = g z) {a b c d : ℝ} (h : a * d - b * c = 1) {W₁ W₂ : ℂ → ℂ}
    (hW₁ : DifferentiableOn ℂ W₁ (f '' {z | 0 < z.im})) (hW₂ : DifferentiableOn ℂ W₂ (g '' {z | 0 < z.im}))
    (e₁ : ∀ z : ℂ, 0 < z.im → W₁ (f z) = f (real a b c d z)) (e₂ : ∀ z : ℂ, 0 < z.im → W₂ (g z) = g (real a b c d z)) :
    ∀ w ∈ f '' {z | 0 < z.im}, W₁ w = W₂ w := by
  have hiff := upper_iff f g hfg
  have hlow (w : ℂ) (hw : ¬ 0 < (f.symm w).im) : f.symm w = g.symm w := by
    apply g.injective
    rw [← hfg _ (not_lt.mp hw), f.apply_symm_apply, g.apply_symm_apply]
  have hD : f '' {z : ℂ | 0 < z.im} = g '' {z : ℂ | 0 < z.im} := by
    ext w
    rw [f.image_eq_preimage_symm, g.image_eq_preimage_symm]
    exact hiff w
  have hopen : IsOpen (f '' {z : ℂ | 0 < z.im}) := f.isOpenMap _ (isOpen_lt continuous_const continuous_im)
  have hI (w : ℂ) (hw : w ∈ f '' {z : ℂ | 0 < z.im}) : 0 < (f.symm w).im ∧ 0 < (g.symm w).im := by
    obtain ⟨z, hz, rfl⟩ := hw
    have : 0 < (f.symm (f z)).im := by rw [f.symm_apply_apply]; exact hz
    exact ⟨this, (hiff _).mp this⟩
  have hden {z : ℂ} (hz : 0 < z.im) := den_ne h hz
  let u : ℂ → ℂ := fun w => reading f a b c d (fold (f.symm w)) - reading g a b c d (fold (g.symm w))
  have cont (e : ℂ ≃ₜ ℂ) : Continuous fun w => reading e a b c d (fold (e.symm w)) := by
    rw [continuous_iff_continuousAt]
    intro w
    exact ContinuousAt.comp (continuousAt_reading e h (by rw [fold_im]; exact le_max_right _ _)) (continuous_fold.comp e.symm.continuous).continuousAt
  have hreal {x : ℂ} (hx : x.im = 0) : reading f a b c d x = reading g a b c d x := by
    have : (real a b c d x).im ≤ 0 := by rw [real_im h, hx, zero_div]
    rw [reading, reading, hfg _ this, hfg (-I) (by simp)]
  have hoff : ∀ w ∉ f '' {z : ℂ | 0 < z.im}, u w = 0 := by
    intro w hw
    have hw' : ¬ 0 < (f.symm w).im := fun h' => hw ⟨_, h', f.apply_symm_apply w⟩
    change _ - _ = _
    rw [← hlow w hw', hreal (by rw [fold_im, max_eq_right (not_lt.mp hw')]), sub_self]
  have hval : ∀ w ∈ f '' {z : ℂ | 0 < z.im}, u w = (W₁ w - f (-I))⁻¹ - (W₂ w - g (-I))⁻¹ := by
    intro w hw
    obtain ⟨h1, h2⟩ := hI w hw
    change _ - _ = _
    rw [fold_upper h1.le, fold_upper h2.le, reading, reading, if_neg (hden h1), if_neg (hden h2), ← e₁ _ h1, ← e₂ _ h2, f.apply_symm_apply,
      g.apply_symm_apply]
  have hoffc (e : ℂ ≃ₜ ℂ) {z : ℂ} (hz : 0 < z.im) : e (real a b c d z) - e (-I) ≠ 0 := by
    rw [sub_ne_zero]
    intro he
    have := congrArg im (e.injective he)
    rw [real_im h, neg_im, I_im] at this
    have : 0 ≤ z.im / normSq ((c : ℂ) * z + d) := div_nonneg hz.le (normSq_nonneg _)
    linarith
  have n₁ : ∀ w ∈ f '' {z : ℂ | 0 < z.im}, W₁ w - f (-I) ≠ 0 := by
    rintro _ ⟨z, hz, rfl⟩; rw [e₁ z hz]; exact hoffc f hz
  have n₂ : ∀ w ∈ f '' {z : ℂ | 0 < z.im}, W₂ w - g (-I) ≠ 0 := by
    rw [hD]; rintro _ ⟨z, hz, rfl⟩; rw [e₂ z hz]; exact hoffc g hz
  have hdiff : DifferentiableOn ℂ u (f '' {z : ℂ | 0 < z.im}) := by
    refine DifferentiableOn.congr (((hW₁.sub_const _).inv n₁).sub (((hD ▸ hW₂).sub_const _).inv n₂)) hval
  have hne : f '' {z : ℂ | 0 < z.im} ≠ univ := by
    intro hU
    obtain ⟨z, hz, he⟩ : f (-I) ∈ f '' {z : ℂ | 0 < z.im} := hU ▸ mem_univ _
    rw [f.injective he] at hz
    simp at hz
    linarith
  have hinf : Tendsto u (cocompact ℂ) (𝓝 0) := by
    obtain ⟨L, hf, hg⟩ := limit_reading f g hfg h
    have h1 := (hf.comp f.symm.isClosedEmbedding.tendsto_cocompact).sub (hg.comp g.symm.isClosedEmbedding.tendsto_cocompact)
    rw [sub_self] at h1
    refine squeeze_zero_norm (fun w => ?_) (tendsto_norm_zero.comp h1)
    by_cases hw : w ∈ f '' {z : ℂ | 0 < z.im}
    · obtain ⟨h1, h2⟩ := hI w hw
      change ‖reading f a b c d (fold (f.symm w)) - reading g a b c d (fold (g.symm w))‖ ≤ _
      rw [fold_upper h1.le, fold_upper h2.le]; rfl
    · rw [hoff w hw, norm_zero]; exact norm_nonneg _
  have hz := eq_zero_of_boundary hopen hne ((cont f).sub (cont g)) hoff hdiff hinf
  intro w hw
  have : u w = 0 := hz w
  rw [hval w hw, sub_eq_zero, inv_inj, hfg (-I) (by simp)] at this
  exact sub_left_inj.mp this

end Bolza.PaperSkeleton.ThetaChart.BoundaryAgreement

#print axioms Bolza.PaperSkeleton.ThetaChart.BoundaryAgreement.eq_zero_of_boundary
#print axioms Bolza.PaperSkeleton.ThetaChart.BoundaryAgreement.conjugate_eq
