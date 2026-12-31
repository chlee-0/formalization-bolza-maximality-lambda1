/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/
/- Modified for the Bolza formalization from RiemannDynamics at b3fa37cc0f18. -/
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Biholomorphic equivalences of plane domains

This excerpt retains the transfer of simple connectivity and the inverse
theorem for an injective holomorphic map between open subsets of ℂ.
-/

open Topology TopologicalSpace
open scoped Manifold ContDiff

namespace RiemannDynamics

/-! ## Topological transfer -/

/-- Simple connectivity is a topological invariant: it transfers along any
homeomorphism. -/
theorem simplyConnectedSpace_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (h : SimplyConnectedSpace X) :
    SimplyConnectedSpace Y := by
  have := h
  exact e.toHomotopyEquiv.symm.simplyConnectedSpace

/-- An injective holomorphic map between plane domains is a biholomorphism
onto its image: the inverse is automatically holomorphic. -/
theorem nonempty_diffeomorph_of_injOn_differentiableOn (U V : Opens ℂ)
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f U) (hinj : Set.InjOn f U)
    (himg : f '' U = V) :
    Nonempty (↥U ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ↥V) := by
  classical
  have hUo : IsOpen (U : Set ℂ) := U.isOpen
  have hVo : IsOpen (V : Set ℂ) := V.isOpen
  have hAn : AnalyticOnNhd ℂ f U := hf.analyticOnNhd hUo
  set g : ℂ → ℂ := Function.invFunOn f U
  have hex : ∀ w ∈ (V : Set ℂ), ∃ z ∈ (U : Set ℂ), f z = w := by
    intro w hw
    rw [← himg] at hw
    exact hw
  have hgU : ∀ w ∈ (V : Set ℂ), g w ∈ (U : Set ℂ) := fun w hw =>
    Function.invFunOn_mem (hex w hw)
  have hfg : ∀ w ∈ (V : Set ℂ), f (g w) = w := fun w hw =>
    Function.invFunOn_eq (hex w hw)
  have hgf : ∀ z ∈ (U : Set ℂ), g (f z) = z := fun z hz => hinj.leftInvOn_invFunOn hz
  have hfV : ∀ z ∈ (U : Set ℂ), f z ∈ (V : Set ℂ) := by
    intro z hz
    rw [← himg]
    exact Set.mem_image_of_mem f hz
  -- The local open-mapping property of `f` at every point of `U`.
  have hopen : ∀ z ∈ (U : Set ℂ), 𝓝 (f z) ≤ Filter.map f (𝓝 z) := by
    intro z hz
    rcases (hAn z hz).eventually_constant_or_nhds_le_map_nhds with hconst | hle
    · exfalso
      have h1 : ∀ᶠ z' in 𝓝[≠] z, f z' = f z ∧ z' ∈ (U : Set ℂ) :=
        (hconst.and (hUo.eventually_mem hz)).filter_mono nhdsWithin_le_nhds
      obtain ⟨z', ⟨hfz', hz'U⟩, hz'ne⟩ := (h1.and eventually_mem_nhdsWithin).exists
      exact hz'ne (Set.mem_singleton_iff.mpr (hinj hz'U hz hfz'))
    · exact hle
  -- `f` maps open subsets of `U` to open sets.
  have himgOpen : ∀ S : Set ℂ, S ⊆ (U : Set ℂ) → IsOpen S → IsOpen (f '' S) := by
    intro S hSU hSo
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨z, hzS, rfl⟩
    exact Filter.le_def.mp (hopen z (hSU hzS)) _
      (Filter.image_mem_map (hSo.mem_nhds hzS))
  -- The global inverse is continuous on `V`.
  have hgc : ∀ w ∈ (V : Set ℂ), ContinuousAt g w := by
    intro w hw
    have ht : Filter.Tendsto g (𝓝 w) (𝓝 (g w)) := by
      rw [Filter.tendsto_def]
      intro N hN
      have hSo : IsOpen (interior N ∩ (U : Set ℂ)) := isOpen_interior.inter hUo
      have hgwS : g w ∈ interior N ∩ (U : Set ℂ) :=
        ⟨mem_interior_iff_mem_nhds.mpr hN, hgU w hw⟩
      have hfSo : IsOpen (f '' (interior N ∩ (U : Set ℂ))) :=
        himgOpen _ Set.inter_subset_right hSo
      have hwfS : w ∈ f '' (interior N ∩ (U : Set ℂ)) := ⟨g w, hgwS, hfg w hw⟩
      refine Filter.mem_of_superset (hfSo.mem_nhds hwfS) ?_
      rintro w' ⟨z, hzS, rfl⟩
      rw [Set.mem_preimage, hgf z hzS.2]
      exact interior_subset hzS.1
    exact ht
  -- The global inverse is differentiable at every non-critical value.
  have hgd_nc : ∀ w ∈ (V : Set ℂ), deriv f (g w) ≠ 0 → DifferentiableAt ℂ g w := by
    intro w hw hder
    have hfd : HasDerivAt f (deriv f (g w)) (g w) :=
      ((hAn (g w) (hgU w hw)).differentiableAt).hasDerivAt
    have hev : ∀ᶠ y in 𝓝 w, f (g y) = y := by
      filter_upwards [hVo.mem_nhds hw] with y hy using hfg y hy
    exact (HasDerivAt.of_local_left_inverse (hgc w hw) hfd hder hev).differentiableAt
  -- Critical points of `f` are isolated in `U`.
  have hcrit : ∀ z ∈ (U : Set ℂ), ∀ᶠ z' in 𝓝[≠] z, deriv f z' ≠ 0 := by
    intro z hz
    rcases (hAn.deriv z hz).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
    · exfalso
      obtain ⟨r, hr0, hball⟩ :=
        Metric.eventually_nhds_iff_ball.mp (h0.and (hUo.eventually_mem hz))
      have hconst : ∀ z' ∈ Metric.ball z r, f z' = f z := by
        intro z' hz'
        refine Convex.is_const_of_fderivWithin_eq_zero (convex_ball z r)
          (hf.mono fun p hp => (hball p hp).2) ?_ hz' (Metric.mem_ball_self hr0)
        intro p hp
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hp]
        refine ContinuousLinearMap.ext_ring ?_
        rw [fderiv_apply_one_eq_deriv, (hball p hp).1]
        simp
      have hmem : z + ((r / 2 : ℝ) : ℂ) ∈ Metric.ball z r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by linarith)]
        linarith
      have heq : z + ((r / 2 : ℝ) : ℂ) = z :=
        hinj (hball _ hmem).2 hz (hconst _ hmem)
      have hr2 : ((r / 2 : ℝ) : ℂ) = 0 := by simpa using heq
      have : (r / 2 : ℝ) = 0 := by exact_mod_cast hr2
      linarith
    · exact hne
  -- The global inverse is differentiable everywhere on `V`
  -- (removable singularity at critical values).
  have hgd : ∀ w ∈ (V : Set ℂ), DifferentiableAt ℂ g w := by
    intro w hw
    by_cases hder : deriv f (g w) = 0
    swap
    · exact hgd_nc w hw hder
    have hz₀U : g w ∈ (U : Set ℂ) := hgU w hw
    obtain ⟨r, hr0, hball⟩ := Metric.eventually_nhds_iff_ball.mp
      ((eventually_nhdsWithin_iff.mp (hcrit (g w) hz₀U)).and (hUo.eventually_mem hz₀U))
    have hballU : Metric.ball (g w) r ⊆ (U : Set ℂ) := fun p hp => (hball p hp).2
    have hWo : IsOpen (f '' Metric.ball (g w) r) :=
      himgOpen _ hballU Metric.isOpen_ball
    have hwW : w ∈ f '' Metric.ball (g w) r :=
      ⟨g w, Metric.mem_ball_self hr0, hfg w hw⟩
    have hWV : f '' Metric.ball (g w) r ⊆ (V : Set ℂ) := by
      rw [← himg]
      exact Set.image_mono hballU
    have hoff : DifferentiableOn ℂ g (f '' Metric.ball (g w) r \ {w}) := by
      rintro w' ⟨⟨z', hz'b, rfl⟩, hw'ne⟩
      have hgz' : g (f z') = z' := hgf z' (hballU hz'b)
      have hz'ne : z' ∈ ({g w}ᶜ : Set ℂ) := by
        intro hmem
        refine hw'ne (Set.mem_singleton_iff.mpr ?_)
        rw [Set.mem_singleton_iff.mp hmem]
        exact hfg w hw
      refine ((hgd_nc (f z') (hWV ⟨z', hz'b, rfl⟩) ?_).differentiableWithinAt)
      rw [hgz']
      exact (hball z' hz'b).1 hz'ne
    have hgW : DifferentiableOn ℂ g (f '' Metric.ball (g w) r) :=
      (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
        (hWo.mem_nhds hwW)).mp ⟨hoff, hgc w hw⟩
    exact hgW.differentiableAt (hWo.mem_nhds hwW)
  have hgDiff : DifferentiableOn ℂ g (V : Set ℂ) := fun w hw =>
    (hgd w hw).differentiableWithinAt
  have hgAn : AnalyticOnNhd ℂ g V := hgDiff.analyticOnNhd hVo
  -- Bridge: a map into an open subtype is `ω`-smooth wherever its value part is analytic.
  have bridge : ∀ (W : Opens ℂ) (F : ℂ → ↥W) (z : ℂ),
      AnalyticAt ℂ (fun p => (F p : ℂ)) z → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω F z := by
    intro W F z hFa
    rw [contMDiffAt_iff]
    constructor
    · exact IsInducing.subtypeVal.continuousAt_iff.mpr hFa.continuousAt
    · simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm,
        Function.comp_id, modelWithCornersSelf_coe, Set.range_id, id_eq]
      rw [contDiffWithinAt_univ]
      exact hFa.contDiffAt
  refine ⟨{
      toFun := fun x => ⟨f x, hfV x x.2⟩
      invFun := fun y => ⟨g y, hgU y y.2⟩
      left_inv := fun x => Subtype.ext (hgf x x.2)
      right_inv := fun y => Subtype.ext (hfg y y.2)
      contMDiff_toFun := ?_
      contMDiff_invFun := ?_ }⟩
  · intro x
    have hxV : f ↑x ∈ (V : Set ℂ) := hfV ↑x x.2
    have key : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
        (fun x' : ↥U =>
          if h : f ↑x' ∈ (V : Set ℂ) then (⟨f ↑x', h⟩ : ↥V)
          else ⟨f ↑x, hxV⟩) x := by
      refine contMDiffAt_subtype_iff.mpr (bridge V
        (fun z =>
          if h : f z ∈ (V : Set ℂ) then (⟨f z, h⟩ : ↥V) else ⟨f ↑x, hxV⟩) ↑x ?_)
      refine (hAn ↑x x.2).congr ?_
      filter_upwards [hUo.mem_nhds x.2] with p hp
      rw [dif_pos (hfV p hp)]
    refine key.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x' => ?_)
    exact (dif_pos (hfV ↑x' x'.2)).symm
  · intro y
    have hyU : g ↑y ∈ (U : Set ℂ) := hgU ↑y y.2
    have key : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
        (fun y' : ↥V =>
          if h : g ↑y' ∈ (U : Set ℂ) then (⟨g ↑y', h⟩ : ↥U)
          else ⟨g ↑y, hyU⟩) y := by
      refine contMDiffAt_subtype_iff.mpr (bridge U
        (fun w =>
          if h : g w ∈ (U : Set ℂ) then (⟨g w, h⟩ : ↥U) else ⟨g ↑y, hyU⟩) ↑y ?_)
      refine (hgAn ↑y y.2).congr ?_
      filter_upwards [hVo.mem_nhds y.2] with p hp
      rw [dif_pos (hgU p hp)]
    refine key.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y' => ?_)
    exact (dif_pos (hgU ↑y' y'.2)).symm

end RiemannDynamics
