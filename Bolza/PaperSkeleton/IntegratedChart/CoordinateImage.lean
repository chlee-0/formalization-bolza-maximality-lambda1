/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.BallImage
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The image step of the integrated chart in the space of the lower Schwarzian. The checked closed-ball theorem `BallImage.exists_preimage_norm_lt`
applies with the coordinate space as target, so a topology on marked surfaces is not necessary. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.CoordinateImage

open Metric Set Topology Filter Degree BallImage

section Abstract
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A homeomorphism from the Euclidean six-space that keeps the norm. -/
theorem exists_norm_homeomorph (hV : Module.finrank ℝ V = 6) : ∃ Φ : Model ≃ₜ V, ∀ x, ‖Φ x‖ = ‖x‖ := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ hV
  let L : V ≃L[ℝ] Model := ContinuousLinearEquiv.ofFinrankEq (by rw [hV, finrank_euclideanSpace_fin])
  let p : Seminorm ℝ Model := (normSeminorm ℝ V).comp L.symm.toLinearEquiv.toLinearMap
  have hp (x : Model) : p x = ‖L.symm x‖ := rfl
  have ht : p.ball 0 1 = L.symm ⁻¹' ball (0 : V) 1 := by
    ext x
    rw [Seminorm.mem_ball_zero, mem_preimage, mem_ball_zero_iff, hp]
  have n0 : p.ball 0 1 ∈ 𝓝 (0 : Model) := by
    rw [ht]
    exact L.symm.continuous.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact ball_mem_nhds _ one_pos)
  have hb : Bornology.IsVonNBounded ℝ (p.ball 0 1) := by
    rw [ht, NormedSpace.isVonNBounded_iff]
    refine (L.toContinuousLinearMap.lipschitzWith.isBounded_image (isBounded_ball (x := (0 : V)) (r := 1))).subset fun x hx => ⟨L.symm x, hx, L.apply_symm_apply x⟩
  have b0 : ball (0 : Model) 1 ∈ 𝓝 0 := ball_mem_nhds _ one_pos
  have bb : Bornology.IsVonNBounded ℝ (ball (0 : Model) 1) := NormedSpace.isVonNBounded_ball ℝ Model 1
  let ψ := gaugeRescaleHomeomorph (ball (0 : Model) 1) (p.ball 0 1) (convex_ball _ _) b0 bb (p.convex_ball 0 1) n0 hb
  refine ⟨ψ.trans L.symm.toHomeomorph, fun x => ?_⟩
  have h := gauge_gaugeRescale (ball (0 : Model) 1) (absorbent_nhds_zero n0) hb x
  rw [p.gauge_ball, gauge_unit_ball, hp] at h
  exact h

/-- **Image criterion between two normed spaces of real dimension six.** -/
theorem exists_preimage (hV : Module.finrank ℝ V = 6) (hW : Module.finrank ℝ W = 6) {r : ℝ} (hr : 0 < r) {f : V → W} (hf : ContinuousOn f (closedBall 0 r))
    {y : ℝ → W} (hy : ContinuousOn y (Icc 0 1)) (h0 : f 0 = y 0) (hone : ∀ x ∈ closedBall (0 : V) r, f x = y 0 → x = 0)
    (havoid : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, ‖x‖ = r → f x ≠ y s)
    {ε : ℝ} (hε : 0 < ε) (hinj : InjOn f (ball 0 ε)) {δ : ℝ} (hδ : 0 < δ) {h : W → V} (hh : ContinuousOn h (closedBall (y 0) δ))
    (hsec : ∀ w ∈ closedBall (y 0) δ, ‖h w‖ < r ∧ f (h w) = w) : ∃ x, ‖x‖ < r ∧ f x = y 1 := by
  obtain ⟨Φ, hΦ⟩ := exists_norm_homeomorph hV
  have : FiniteDimensional ℝ W := Module.finite_of_finrank_eq_succ hW
  let K : W ≃L[ℝ] Model := ContinuousLinearEquiv.ofFinrankEq (by rw [hW, finrank_euclideanSpace_fin])
  have mem (x : Ball r) : Φ x ∈ closedBall (0 : V) r := by
    rw [mem_closedBall_zero_iff, hΦ]
    exact mem_closedBall_zero_iff.mp x.property
  have hc : Continuous fun x : Ball r => f (Φ x) := hf.comp_continuous (Φ.continuous.comp continuous_subtype_val) mem
  let F : C(Ball r, Model) := ⟨fun x => K (f (Φ x)), K.continuous.comp hc⟩
  have Φ0 : Φ 0 = 0 := norm_eq_zero.mp (by rw [hΦ, norm_zero])
  have F0 : F (zeroPoint r hr) = K (y 0) := by
    change K (f (Φ 0)) = _
    rw [Φ0, h0]
  have hh0 : h (y 0) = 0 := by
    have := hsec (y 0) (mem_closedBall_self hδ.le)
    exact hone _ (mem_closedBall_zero_iff.mpr this.1.le) this.2
  -- a smaller ball on which `h` has values in the ball of injectivity
  obtain ⟨η, η0, hη⟩ : ∃ η, 0 < η ∧ ∀ w ∈ ball (y 0) η, w ∈ closedBall (y 0) δ ∧ ‖h w‖ < ε := by
    have h1 : ContinuousAt h (y 0) := hh.continuousAt (closedBall_mem_nhds _ hδ)
    have h2 : ∀ᶠ w in 𝓝 (y 0), w ∈ closedBall (y 0) δ ∧ ‖h w‖ < ε := by
      have h3 : ∀ᶠ w in 𝓝 (y 0), w ∈ closedBall (y 0) δ := closedBall_mem_nhds _ hδ
      have h4 := h1.norm
      rw [ContinuousAt, hh0, norm_zero] at h4
      exact h3.and (h4.eventually_lt_const hε)
    exact Metric.eventually_nhds_iff_ball.mp h2
  have hK : IsOpen (K.symm ⁻¹' ball (y 0) η) := isOpen_ball.preimage K.symm.continuous
  have back (m : Model) (hm : K.symm m ∈ ball (y 0) η) : Φ.symm (h (K.symm m)) ∈ closedBall (0 : Model) r := by
    rw [mem_closedBall_zero_iff, ← hΦ, Φ.apply_symm_apply]
    exact (hsec _ (hη _ hm).1).1.le
  classical
  let inv : Model → Ball r := fun m => if hm : K.symm m ∈ ball (y 0) η then ⟨Φ.symm (h (K.symm m)), back m hm⟩ else zeroPoint r hr
  have inv_val {m : Model} (hm : K.symm m ∈ ball (y 0) η) : (inv m : Model) = Φ.symm (h (K.symm m)) := congrArg Subtype.val (dite_eq_left hm)
  let e : OpenPartialHomeomorph (Ball r) Model :=
    { toFun := F
      invFun := inv
      source := {x | ‖Φ x‖ < ε ∧ f (Φ x) ∈ ball (y 0) η}
      target := K.symm ⁻¹' ball (y 0) η
      map_source' := fun x hx => by
        change K.symm (K (f (Φ x))) ∈ ball (y 0) η
        rw [K.symm_apply_apply]
        exact hx.2
      map_target' := fun m hm => by
        change ‖Φ (inv m)‖ < ε ∧ f (Φ (inv m)) ∈ _
        rw [inv_val hm, Φ.apply_symm_apply, (hsec _ (hη _ hm).1).2]
        exact ⟨(hη _ hm).2, hm⟩
      left_inv' := fun x hx => by
        have e1 : K.symm (F x) = f (Φ x) := K.symm_apply_apply _
        have hm : K.symm (F x) ∈ ball (y 0) η := by rw [e1]; exact hx.2
        apply Subtype.ext
        rw [inv_val hm, e1, Φ.symm_apply_eq]
        exact hinj (mem_ball_zero_iff.mpr (hη _ hx.2).2) (mem_ball_zero_iff.mpr hx.1) (hsec _ (hη _ hx.2).1).2
      right_inv' := fun m hm => by
        change K (f (Φ (inv m))) = m
        rw [inv_val hm, Φ.apply_symm_apply, (hsec _ (hη _ hm).1).2, K.apply_symm_apply]
      open_source := (isOpen_lt (Φ.continuous.comp continuous_subtype_val).norm continuous_const).inter (isOpen_ball.preimage hc)
      open_target := hK
      continuousOn_toFun := F.continuous.continuousOn
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine Continuous.subtype_mk (p := fun x => x ∈ closedBall (0 : Model) r) (f := fun m : (K.symm ⁻¹' ball (y 0) η : Set Model) => Φ.symm (h (K.symm m))) ?_ (fun m => back _ m.property) |>.congr fun m => ?_
        · exact Φ.symm.continuous.comp ((hh.mono fun w hw => (hη w hw).1).comp_continuous (K.symm.continuous.comp continuous_subtype_val) fun m => m.property)
        · exact Subtype.ext (inv_val m.property).symm }
  have hy' : Continuous fun t : unitInterval => K (y t) := K.continuous.comp (hy.comp_continuous continuous_subtype_val fun t => t.property)
  let γ : Path (F (zeroPoint r hr)) (K (y 1)) := { toFun := fun t => K (y t), continuous_toFun := hy', source' := F0.symm, target' := rfl }
  obtain ⟨x, hx, hx'⟩ := exists_preimage_norm_lt hr F (fun x hx => by
      have : K (f (Φ x)) = K (y 0) := (mem_singleton_iff.mp hx).trans F0
      refine mem_singleton_iff.mpr (Subtype.ext (Φ.injective ?_))
      change Φ x = Φ 0
      rw [Φ0, hone _ (mem x) (K.injective this)])
    (IsLocalHomeomorphOn.mk _ _ fun x hx => ⟨e, by
      rw [mem_singleton_iff.mp hx]
      change ‖Φ 0‖ < ε ∧ f (Φ 0) ∈ ball (y 0) η
      rw [Φ0, norm_zero, h0]
      exact ⟨hε, mem_ball_self η0⟩, fun _ _ => rfl⟩) γ
    (by
      rintro t ⟨x, hx, hxt⟩
      exact havoid t t.property (Φ x) (by rw [hΦ]; exact hx) (K.injective hxt))
  exact ⟨Φ x, by rw [hΦ]; exact hx, K.injective hx'⟩

end Abstract

end Bolza.PaperSkeleton.IntegratedChart.CoordinateImage

#print axioms Bolza.PaperSkeleton.IntegratedChart.CoordinateImage.exists_norm_homeomorph
#print axioms Bolza.PaperSkeleton.IntegratedChart.CoordinateImage.exists_preimage

#print axioms Bolza.PaperSkeleton.IntegratedChart.BallImage.exists_preimage_norm_lt
