/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.ClosedGeodesicsVertical

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ClosedGeodesicsStraight

open Set Metric Topology Filter
open scoped UpperHalfPlane
open ThinPartFermi ClosedGeodesicsVertical

private theorem eq_vertical_on (ell : ℝ) (hell : 0 < ell) (F : ℝ → ℍ) (S : Set ℝ)
    (h : ∀ t ∈ S, ∀ u ∈ S, dist (F t) (F u) = ell * |t - u|)
    {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hFa : F a = lift ell (0, a)) (hFb : F b = lift ell (0, b)) :
    ∀ t ∈ S, F t = lift ell (0, t) := by
  intro t ht
  have he (u : ℝ) :
      dist (lift ell (0, t)) (lift ell (0, u)) = ell * |t - u| := by
    rw [axis_distance, abs_mul, abs_of_pos hell]
  have hd₁ := h t ht a ha
  have hd₂ := h t ht b hb
  rw [hFa, ← he a] at hd₁
  rw [hFb, ← he b] at hd₂
  refine eq_of_two_vertical_distances _ _ _ _ (vertical_coordinates ell a).1
    (vertical_coordinates ell b).1 (vertical_coordinates ell t).1 ?_ hd₁ hd₂
  rw [(vertical_coordinates ell a).2, (vertical_coordinates ell b).2]
  exact fun heq => hab (mul_left_cancel₀ hell.ne' (Real.exp_injective heq))

private theorem interior_eq_univ (ell : ℝ) (hell : 0 < ell) (F : ℝ → ℍ)
    (h : ∀ s : ℝ, ∃ r > 0, ∀ t ∈ ball s r, ∀ u ∈ ball s r,
      dist (F t) (F u) = ell * |t - u|)
    (hne : (interior {t | F t = lift ell (0, t)}).Nonempty) :
    ∀ t, F t = lift ell (0, t) := by
  let S := interior {t | F t = lift ell (0, t)}
  have hc : IsClosed S := by
    apply isClosed_of_closure_subset
    intro s hs
    obtain ⟨r, hr, hd⟩ := h s
    obtain ⟨a, ha, hsa⟩ := Metric.mem_closure_iff.mp hs r hr
    have har : a ∈ ball s r := mem_ball.mpr (by rwa [dist_comm])
    have hn : ball s r ∩ S ∈ 𝓝 a :=
      inter_mem (isOpen_ball.mem_nhds har) (isOpen_interior.mem_nhds ha)
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hn
    let b := a + δ / 2
    have hb : b ∈ ball s r ∩ S := hsub (by
      rw [mem_ball, Real.dist_eq, show b - a = δ / 2 by dsimp [b]; ring,
        abs_of_pos (half_pos hδ)]
      linarith)
    have hab : a ≠ b := by dsimp [b]; intro he; linarith
    exact mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (ball_mem_nhds s hr)
        (eq_vertical_on ell hell F (ball s r) hd har hb.1 hab
          (interior_subset ha) (interior_subset hb.2)))
  have hS : S = univ := IsClopen.eq_univ ⟨hc, isOpen_interior⟩ hne
  intro t
  have ht : t ∈ S := by
    rw [hS]
    exact mem_univ t
  exact interior_subset ht

/-- A locally constant-speed distance curve in the half-plane is a complete
oriented line. Two vertical distance probes continue the initial arc. -/
theorem straight_line (ell : ℝ) (hell : 0 < ell) (G : ℝ → ℍ)
    (h : ∀ s : ℝ, ∃ r > 0, ∀ t ∈ ball s r, ∀ u ∈ ball s r,
      dist (G t) (G u) = ell * |t - u|) :
    ∃ e : ℍ ≃ᵢ ℍ, ∀ t : ℝ, G t = e (lift ell (0, t)) := by
  obtain ⟨r, hr, hd⟩ := h 0
  let s := r / 2
  have hs : 0 < s := half_pos hr
  have hsball : s ∈ ball (0 : ℝ) r := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs]
    dsimp [s]
    linarith
  have h0s := hd 0 (mem_ball_self hr) s hsball
  rw [zero_sub, abs_neg, abs_of_pos hs] at h0s
  obtain ⟨e, he₀, he₁⟩ := pair_normalization ell s hell hs (G 0) (G s) h0s
  let F := e.symm ∘ G
  have hF (v : ℝ) : ∃ ρ > 0, ∀ t ∈ ball v ρ, ∀ u ∈ ball v ρ,
      dist (F t) (F u) = ell * |t - u| := by
    obtain ⟨ρ, hρ, hv⟩ := h v
    exact ⟨ρ, hρ, fun t ht u hu => (e.symm.dist_eq _ _).trans (hv t ht u hu)⟩
  have hball : ball (0 : ℝ) r ⊆ {t | F t = lift ell (0, t)} := by
    apply eq_vertical_on ell hell F (ball 0 r)
      (fun t ht u hu => (e.symm.dist_eq _ _).trans (hd t ht u hu))
      (mem_ball_self hr) hsball hs.ne
    · exact (congrArg e.symm he₀.symm).trans (e.symm_apply_apply _)
    · exact (congrArg e.symm he₁.symm).trans (e.symm_apply_apply _)
  have heq := interior_eq_univ ell hell F hF
    ⟨0, mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (ball_mem_nhds 0 hr) hball)⟩
  exact ⟨e, fun t => (e.apply_symm_apply (G t)).symm.trans (congrArg e (heq t))⟩

end Bolza.PaperSkeleton.ClosedGeodesicsStraight
