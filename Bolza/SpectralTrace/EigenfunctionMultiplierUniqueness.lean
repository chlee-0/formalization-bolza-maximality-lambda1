/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.EigenfunctionMultiplierOrigin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique

@[expose] public section

noncomputable section

namespace Bolza.SpectralTrace.EigenfunctionMultiplierUniqueness

open Set EigenfunctionMultiplierOrigin
open scoped NNReal Filter Topology

private noncomputable def radialField (a : ℝ → ℂ) (t : ℝ) (v : ℂ × ℂ) : ℂ × ℂ :=
  (t⁻¹ • v.2, ((t : ℂ) * a t) • v.1)

private theorem field_lipschitz {a : ℝ → ℂ} {t : ℝ} {K : ℝ≥0}
    (h₁ : ‖t⁻¹‖ ≤ (K : ℝ)) (h₂ : ‖(t : ℂ) * a t‖ ≤ (K : ℝ)) :
    LipschitzWith K (radialField a t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm, Prod.norm_def, Prod.norm_def]
  simp only [radialField, Prod.mk_sub_mk, Prod.fst_sub, Prod.snd_sub,
    ← smul_sub, norm_smul, max_le_iff]
  exact ⟨mul_le_mul h₁ (le_max_right _ _) (norm_nonneg _) K.coe_nonneg,
    mul_le_mul h₂ (le_max_left _ _) (norm_nonneg _) K.coe_nonneg⟩

private theorem exists_uniform_lipschitz {a : ℝ → ℂ} {c R : ℝ}
    (hc : 0 < c) (hcR : c ≤ R) (ha : ContinuousOn a (Icc c R)) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc c R, LipschitzWith K (radialField a t) := by
  have hInv : ContinuousOn (fun t : ℝ => t⁻¹) (Icc c R) := by
    intro t ht
    exact (continuousAt_inv₀ (hc.trans_le ht.1).ne').continuousWithinAt
  have hcont : ContinuousOn (fun t : ℝ => ‖t⁻¹‖ + ‖(t : ℂ) * a t‖) (Icc c R) :=
    hInv.norm.add ((Complex.continuous_ofReal.continuousOn.mul ha).norm)
  obtain ⟨u, _, hu⟩ := isCompact_Icc.exists_isMaxOn ⟨c, le_rfl, hcR⟩ hcont
  let K : ℝ≥0 := ⟨‖u⁻¹‖ + ‖(u : ℂ) * a u‖, add_nonneg (norm_nonneg _) (norm_nonneg _)⟩
  refine ⟨K, fun t ht => field_lipschitz ?_ ?_⟩
  · exact (le_add_of_nonneg_right (norm_nonneg ((t : ℂ) * a t))).trans (isMaxOn_iff.mp hu t ht)
  · exact (le_add_of_nonneg_left (norm_nonneg t⁻¹)).trans (isMaxOn_iff.mp hu t ht)

private theorem hasDerivAt_phase {a : ℝ → ℂ} {g : ℝ → ℂ} {s : Set ℝ} {t : ℝ}
    (hode : SolvesOn a g s) (ht : t ∈ s) (ht0 : t ≠ 0)
    (hd : HasDerivAt g (deriv g t) t)
    (hd' : HasDerivAt (deriv g) (deriv (deriv g) t) t) :
    HasDerivAt (fun r => (g r, r • deriv g r)) (radialField a t (g t, t • deriv g t)) t := by
  change HasDerivAt (fun r => (g r, r • deriv g r))
    (t⁻¹ • (t • deriv g t), ((t : ℂ) * a t) • g t) t
  rw [smul_smul, inv_mul_cancel₀ ht0, one_smul]
  exact hd.prodMk (hasDerivAt_flux hode ht ht0 hd')

/-- Away from zero, the pair `(g, r • g')` solves a Lipschitz first-order system.
Zero initial data at a positive radius propagate to the right endpoint. -/
theorem eq_zero_on_right {U : Set ℝ} {c R : ℝ} {a : ℝ → ℂ} {g : ℝ → ℂ}
    (hU : IsOpen U) (hRU : Icc 0 R ⊆ U) (hg : ContDiffOn ℝ 2 g U)
    (ha : ContinuousOn a (Icc 0 R)) (hode : SolvesOn a g (Ioo 0 R))
    (hc : 0 < c) (hcR : c ≤ R) (hgc : g c = 0) (hg'c : deriv g c = 0) :
    EqOn g (fun _ => 0) (Icc c R) := by
  have hsub : Icc c R ⊆ Icc 0 R := fun _ ht => ⟨hc.le.trans ht.1, ht.2⟩
  have hg' : ContDiffOn ℝ 1 (deriv g) U :=
    hg.deriv_of_isOpen hU (by simp only [one_add_one_eq_two, le_refl])
  let phase : ℝ → ℂ × ℂ := fun t => (g t, t • deriv g t)
  have hcont : ContinuousOn phase (Icc c R) :=
    (hg.continuousOn.mono (hsub.trans hRU)).prodMk
      (continuousOn_id.smul (hg'.continuousOn.mono (hsub.trans hRU)))
  have hphase (t : ℝ) (ht : t ∈ Ico c R) :
      HasDerivWithinAt phase (radialField a t (phase t)) (Ici t) t := by
    have ht' : t ∈ Ioo 0 R := ⟨hc.trans_le ht.1, ht.2⟩
    have htU : t ∈ U := hRU (Ioo_subset_Icc_self ht')
    have hd := (hg.differentiableOn two_ne_zero t htU).differentiableAt (hU.mem_nhds htU)
    have hd' := (hg'.differentiableOn_one t htU).differentiableAt (hU.mem_nhds htU)
    exact (hasDerivAt_phase hode ht' ht'.1.ne' hd.hasDerivAt hd'.hasDerivAt).hasDerivWithinAt
  have hzero (t : ℝ) (_ : t ∈ Ico c R) :
      HasDerivWithinAt (fun _ => (0 : ℂ × ℂ)) (radialField a t 0) (Ici t) t := by
    have hfield : radialField a t (0 : ℂ × ℂ) = 0 := by
      rw [radialField, Prod.zero_eq_mk]
      simp only [smul_zero]
    rw [hfield]
    exact (hasDerivAt_const t (0 : ℂ × ℂ)).hasDerivWithinAt
  have hinit : phase c = 0 := by simp only [phase, hgc, hg'c, smul_zero, Prod.mk_zero_zero]
  obtain ⟨K, hK⟩ := exists_uniform_lipschitz hc hcR (ha.mono hsub)
  have huniq := ODE_solution_unique_of_mem_Icc_right
    (s := fun _ => (univ : Set (ℂ × ℂ))) (v := radialField a)
    (fun t ht => (hK t (Ico_subset_Icc_self ht)).lipschitzOnWith)
    hcont hphase (fun _ _ => mem_univ _) continuousOn_const hzero (fun _ _ => mem_univ _) hinit
  intro t ht
  simpa only [phase, Prod.zero_eq_mk] using congrArg Prod.fst (huniq ht)

/-- Subtracting two radial solutions with the same coefficient preserves the equation. -/
theorem solvesOn_sub {a : ℝ → ℂ} {g h : ℝ → ℂ} {s U : Set ℝ}
    (hg : SolvesOn a g s) (hh : SolvesOn a h s) (hU : IsOpen U) (hs : s ⊆ U)
    (hgC : ContDiffOn ℝ 2 g U) (hhC : ContDiffOn ℝ 2 h U) :
    SolvesOn a (g - h) s := by
  have hg' : ContDiffOn ℝ 1 (deriv g) U :=
    hgC.deriv_of_isOpen hU (by simp only [one_add_one_eq_two, le_refl])
  have hh' : ContDiffOn ℝ 1 (deriv h) U :=
    hhC.deriv_of_isOpen hU (by simp only [one_add_one_eq_two, le_refl])
  have hdiff : EqOn (deriv (g - h)) (deriv g - deriv h) U := by
    intro t ht
    exact deriv_sub
      ((hgC.differentiableOn two_ne_zero t ht).differentiableAt (hU.mem_nhds ht))
      ((hhC.differentiableOn two_ne_zero t ht).differentiableAt (hU.mem_nhds ht))
  intro t ht
  have htU := hs ht
  have hsecond : deriv (deriv (g - h)) t = deriv (deriv g) t - deriv (deriv h) t :=
    ((Filter.eventuallyEq_of_mem (hU.mem_nhds htU) hdiff).deriv_eq).trans
      (deriv_sub
        ((hg'.differentiableOn_one t htU).differentiableAt (hU.mem_nhds htU))
        ((hh'.differentiableOn_one t htU).differentiableAt (hU.mem_nhds htU)))
  have hfirst : deriv (g - h) t = deriv g t - deriv h t := by
    simpa only [Pi.sub_apply] using hdiff htU
  change deriv (deriv (g - h)) t + t⁻¹ • deriv (g - h) t = a t • (g - h) t
  simp only [hsecond, hfirst, Pi.sub_apply, smul_sub, sub_add_sub_comm, hg t ht, hh t ht]

/-- The homogeneous radial solution with zero data at the origin vanishes
on the full closed interval. -/
theorem eq_zero_on_of_zero_origin_data {U : Set ℝ} {R : ℝ} {a : ℝ → ℂ} {g : ℝ → ℂ}
    (hU : IsOpen U) (hRU : Icc 0 R ⊆ U) (hR : 0 < R) (hg : ContDiffOn ℝ 2 g U)
    (ha : ContinuousOn a (Icc 0 R)) (hode : SolvesOn a g (Ioo 0 R))
    (h₀ : g 0 = 0) (h₀' : deriv g 0 = 0) :
    EqOn g (fun _ => 0) (Icc 0 R) := by
  obtain ⟨δ, hδ, hz⟩ := exists_eq_zero_on_near_origin hU hRU hR hg ha hode h₀ h₀'
  let c := δ / 2
  have hc : c ∈ Ioo 0 δ := by
    change 0 < δ / 2 ∧ δ / 2 < δ
    constructor <;> linarith [hδ.1]
  have hgc := hz (Ioo_subset_Icc_self hc)
  have hgc' : deriv g c = 0 := by
    have heq : g =ᶠ[𝓝 c] (fun _ => 0) := Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hc)
      (fun _ ht => hz (Ioo_subset_Icc_self ht))
    simpa only [deriv_const] using heq.deriv_eq
  have hright := eq_zero_on_right hU hRU hg ha hode hc.1 (hc.2.le.trans hδ.2) hgc hgc'
  intro t ht
  by_cases htc : t ≤ c
  · exact hz ⟨ht.1, htc.trans hc.2.le⟩
  · exact hright ⟨(lt_of_not_ge htc).le, ht.2⟩

/-- Two regular radial solutions with the same value and first derivative at
the origin coincide. In Hejhal's application both first derivatives are zero. -/
theorem eqOn_of_same_origin_data {U : Set ℝ} {R : ℝ} {a : ℝ → ℂ} {g h : ℝ → ℂ}
    (hU : IsOpen U) (hRU : Icc 0 R ⊆ U) (hR : 0 < R)
    (hg : ContDiffOn ℝ 2 g U) (hh : ContDiffOn ℝ 2 h U) (ha : ContinuousOn a (Icc 0 R))
    (hgode : SolvesOn a g (Ioo 0 R)) (hhode : SolvesOn a h (Ioo 0 R))
    (h₀ : g 0 = h 0) (h₀' : deriv g 0 = deriv h 0) : EqOn g h (Icc 0 R) := by
  have hzero : (0 : ℝ) ∈ U := hRU ⟨le_rfl, hR.le⟩
  have hd₀ : deriv (g - h) 0 = 0 := by
    rw [deriv_sub
      ((hg.differentiableOn two_ne_zero 0 hzero).differentiableAt (hU.mem_nhds hzero))
      ((hh.differentiableOn two_ne_zero 0 hzero).differentiableAt (hU.mem_nhds hzero)),
      h₀', sub_self]
  have hval₀ : (g - h) 0 = 0 := by simp only [Pi.sub_apply, h₀, sub_self]
  have hz := eq_zero_on_of_zero_origin_data hU hRU hR (hg.sub hh) ha
    (solvesOn_sub hgode hhode hU (Ioo_subset_Icc_self.trans hRU) hg hh) hval₀ hd₀
  intro t ht
  exact sub_eq_zero.mp (by simpa only [Pi.sub_apply] using hz ht)

end Bolza.SpectralTrace.EigenfunctionMultiplierUniqueness
