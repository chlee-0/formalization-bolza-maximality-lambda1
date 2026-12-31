/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.ClosedGeodesicsVertical
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientArcStraight

open Filter Metric Set Topology
open ThinPartFermi ClosedGeodesicsVertical
open scoped UpperHalfPlane

private theorem two_anchor_continuation (ell : ℝ) (hell : 0 < ell) (e : ℍ ≃ᵢ ℍ)
    (c : ℝ) (F : ℝ → ℍ) (U : Set ℝ)
    (h : ∀ s ∈ U, ∀ t ∈ U, dist (F s) (F t) = ell * |s - t|)
    {a b : ℝ} (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b)
    (hFa : F a = e (lift ell (0, a - c))) (hFb : F b = e (lift ell (0, b - c))) :
    ∀ s ∈ U, F s = e (lift ell (0, s - c)) := by
  let V (t : ℝ) := lift ell (0, t - c)
  intro s hs
  have hdist (t : ℝ) (ht : t ∈ U) (he : F t = e (V t)) :
      dist (e.symm (F s)) (V t) = dist (V s) (V t) := by
    calc
      _ = dist (F s) (e (V t)) := by
        rw [← e.dist_eq (e.symm (F s)) (V t), e.apply_symm_apply]
      _ = ell * |s - t| := by rw [← he, h s hs t ht]
      _ = _ := by
        change ell * |s - t| = dist (lift ell (0, s - c)) (lift ell (0, t - c))
        rw [axis_distance, abs_mul, abs_of_pos hell, show s - c - (t - c) = s - t by ring]
  have hneq : (V a).im ≠ (V b).im := by
    change (lift ell (0, a - c)).im ≠ (lift ell (0, b - c)).im
    rw [(vertical_coordinates ell (a - c)).2, (vertical_coordinates ell (b - c)).2]
    intro he
    exact hab (by linarith only [mul_left_cancel₀ hell.ne' (Real.exp_injective he)])
  have heq := eq_of_two_vertical_distances (V a) (V b) (e.symm (F s)) (V s)
    (vertical_coordinates ell (a - c)).1 (vertical_coordinates ell (b - c)).1
    (vertical_coordinates ell (s - c)).1 hneq (hdist a ha hFa) (hdist b hb hFb)
  exact (e.apply_symm_apply (F s)).symm.trans (congrArg e heq)

private theorem extend_agreement (ell : ℝ) (hell : 0 < ell) (e : ℍ ≃ᵢ ℍ)
    (c : ℝ) (F : ℝ → ℍ)
    (hlocal : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ r > 0, ball t r ⊆ Ioo 0 1 ∧
      ∀ s ∈ ball t r, ∀ u ∈ ball t r, dist (F s) (F u) = ell * |s - u|)
    (hstart : (Ioo (0 : ℝ) 1 ∩ interior {t | F t = e (lift ell (0, t - c))}).Nonempty) :
    EqOn F (fun t => e (lift ell (0, t - c))) (Ioo 0 1) := by
  let S := interior {t | F t = e (lift ell (0, t - c))}
  have hrel : closure S ∩ Ioo (0 : ℝ) 1 ⊆ S := by
    rintro t ⟨ht, htI⟩
    obtain ⟨r, hr, _, hd⟩ := hlocal t htI
    obtain ⟨a, ha, hta⟩ := Metric.mem_closure_iff.mp ht r hr
    have har : a ∈ ball t r := mem_ball.mpr (by rwa [dist_comm])
    have hn : ball t r ∩ S ∈ 𝓝 a :=
      inter_mem (isOpen_ball.mem_nhds har) (isOpen_interior.mem_nhds ha)
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hn
    let b := a + δ / 2
    have hb : b ∈ ball t r ∩ S := hsub (by
      rw [mem_ball, Real.dist_eq, show b - a = δ / 2 by dsimp [b]; ring,
        abs_of_pos (half_pos hδ)]
      linarith only [hδ])
    have hab : a ≠ b := by
      dsimp only [b]
      intro he
      linarith only [he, hδ]
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (ball_mem_nhds t hr)
      (two_anchor_continuation ell hell e c F _ hd har hb.1 hab
        (interior_subset ha) (interior_subset hb.2)))
  exact ((isPreconnected_Ioo : IsPreconnected (Ioo (0 : ℝ) 1)).subset_of_closure_inter_subset
    isOpen_interior hstart hrel).trans interior_subset

/-- Local constant speed on the open interval develops onto one complete
half-plane line. Continuity fixes the development at the two endpoints. -/
theorem straight_on_unitInterval (ell : ℝ) (hell : 0 < ell) (F : ℝ → ℍ) (hF : Continuous F)
    (hlocal : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ r > 0, ball t r ⊆ Ioo 0 1 ∧
      ∀ s ∈ ball t r, ∀ u ∈ ball t r, dist (F s) (F u) = ell * |s - u|) :
    ∃ G : ℝ → ℍ, Isometry G ∧ ∀ t ∈ Icc (0 : ℝ) 1, F t = G (ell * t) := by
  let c : ℝ := 1 / 2
  have hc : c ∈ Ioo 0 1 := by norm_num [c]
  obtain ⟨r, hr, _, hd⟩ := hlocal c hc
  let b := c + r / 2
  have hrc : 0 < r / 2 := half_pos hr
  have hb : b ∈ ball c r := by
    rw [mem_ball, Real.dist_eq, show b - c = r / 2 by dsimp only [b]; ring, abs_of_pos hrc]
    exact half_lt_self hr
  have hcb := hd c (mem_ball_self hr) b hb
  rw [show c - b = -(r / 2) by dsimp only [b]; ring, abs_neg, abs_of_pos hrc] at hcb
  obtain ⟨e, he₀, he₁⟩ := pair_normalization ell (r / 2) hell hrc (F c) (F b) hcb
  have hball : ball c r ⊆ {t | F t = e (lift ell (0, t - c))} :=
    two_anchor_continuation ell hell e c F _ hd (mem_ball_self hr) hb
      (by intro he; dsimp only [b] at he; linarith only [he, hr])
      (by rw [sub_self, he₀])
      (by rw [show b - c = r / 2 by dsimp only [b]; ring, he₁])
  have hstart : (Ioo (0 : ℝ) 1 ∩ interior {t | F t = e (lift ell (0, t - c))}).Nonempty :=
    ⟨c, hc, mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (ball_mem_nhds c hr) hball)⟩
  have hcont : Continuous (fun t : ℝ => e (lift ell (0, t - c))) :=
    e.continuous.comp ((lift_continuous ell).comp
      (continuous_const.prodMk (continuous_id.sub continuous_const)))
  have heq := (extend_agreement ell hell e c F hlocal hstart).closure hF hcont
  rw [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)] at heq
  let G (t : ℝ) := e (lift ell (0, t / ell - c))
  refine ⟨G, Isometry.of_dist_eq (fun s t => ?_), fun t ht => ?_⟩
  · change dist (e (lift ell (0, s / ell - c))) (e (lift ell (0, t / ell - c))) = dist s t
    rw [e.dist_eq, axis_distance, Real.dist_eq]
    congr 1
    field_simp [hell.ne'] <;> ring
  · change F t = e (lift ell (0, ell * t / ell - c))
    rw [show ell * t / ell = t by field_simp [hell.ne']]
    exact heq ht

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientArcStraight
