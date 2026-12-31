/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/
/- Added in the Bolza source tree relative to RiemannDynamics at b3fa37cc0f18. -/
import RiemannDynamics.Analysis.Sobolev.SobolevToACL

/-! # Almost-everywhere identification of weak directional derivatives -/

open MeasureTheory
open scoped ENNReal NNReal

namespace RiemannDynamics

set_option maxHeartbeats 400000 in
-- The proof inlines a horizontal core (Fubini transfer to `ℝ × ℝ`, per-line FTC and
-- difference-quotient uniqueness) and the `v = I` reduction through the coordinate
-- swap `σ`, so the elaboration is long and the heartbeat budget is raised.
/-- **Strong ⇄ weak directional derivative, a.e. bridge (`v ∈ {1, I}`).** For an
almost-everywhere-differentiable, locally integrable function `f` with a locally
integrable weak directional derivative `g` in the real direction `v ∈ {1, I}`, the
*classical* directional derivative `z ↦ (fderiv ℝ f z) v` agrees with `g` almost
everywhere.

Proof (converse-ACL route): apply the project's converse-of-ACL representative
theorem (`exists_aclHorizontal_of_hasWeakDirDeriv_one` for `v = 1`,
`exists_aclVertical_of_hasWeakDirDeriv_I` for `v = I`) to obtain a representative
`f' =ᵐ f` that is absolutely continuous on almost every line with line-derivative
`g`. Working in `ℝ × ℝ` coordinates, on almost every line the AC representative
satisfies, by the fundamental theorem of calculus, `f'(x+s) − f'(x) = ∫ₓ^{x+s} g`,
whose difference quotient tends to `g(x)` for a.e. `x` by the Lebesgue
differentiation theorem. Since `f' =ᵐ f`, the difference quotient of `f` agrees
with that of `f'` for a.e. shift `s` (Fubini), so it has the same limit `g(x)`.
But `f` is differentiable at `(x, y)`, so its difference quotient along the line
has the *full* limit `(fderiv ℝ f (x,y)) v`; uniqueness of limits forces
`(fderiv ℝ f (x,y)) v = g (x,y)`. -/
theorem fderiv_ae_eq_weakDirDeriv {f g : ℂ → ℂ} {v : ℂ}
    (hg : HasWeakDirDeriv v g f Set.univ) (hgloc : LocallyIntegrableOn g Set.univ)
    (hdiff : ∀ᵐ z, DifferentiableAt ℝ f z)
    (hv : v = 1 ∨ v = Complex.I) (hfloc : LocallyIntegrable f) :
    ∀ᵐ z, (fderiv ℝ f z) v = g z := by
  classical
  rw [locallyIntegrableOn_univ] at hgloc
  -- ============================================================
  -- A one-dimensional uniqueness fact: an a.e.-zero function with a derivative at a
  -- point where it vanishes has derivative `0` there. The difference quotient is
  -- identically `0` along the co-null (hence dense, punctured) set where the
  -- function vanishes, so the limit is `0`.
  -- ============================================================
  have aux : ∀ {D : ℝ → ℂ} {x : ℝ} {c : ℂ},
      D =ᵐ[volume] 0 → D x = 0 → HasDerivAt D c x → c = 0 := by
    intro D x c hD0 hDx hderiv
    -- The co-null set where `D` vanishes is dense; deleting `x` keeps it dense.
    have hSdense : Dense {b : ℝ | D b = 0} :=
      MeasureTheory.Measure.dense_of_ae (by filter_upwards [hD0] with b hb using hb)
    have hSx : Dense ({b : ℝ | D b = 0} \ {x}) := hSdense.sdiff_singleton x
    have hxmem : x ∈ closure ({b : ℝ | D b = 0} \ {x}) := hSx.closure_eq ▸ Set.mem_univ x
    have hNeBot : (nhdsWithin x ({b : ℝ | D b = 0} \ {x})).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp hxmem
    -- The slope tends to `c` along `𝓝[≠]x`, hence along the finer dense punctured filter.
    have htend : Filter.Tendsto (slope D x) (nhdsWithin x {x}ᶜ) (nhds c) :=
      hasDerivAt_iff_tendsto_slope.mp hderiv
    have hsub : ({b : ℝ | D b = 0} \ {x}) ⊆ ({x}ᶜ : Set ℝ) := fun b hb => by
      simp only [Set.mem_sdiff, Set.mem_singleton_iff] at hb
      simp [Set.mem_compl_iff, Set.mem_singleton_iff, hb.2]
    have htend' : Filter.Tendsto (slope D x)
        (nhdsWithin x ({b : ℝ | D b = 0} \ {x})) (nhds c) :=
      htend.mono_left (nhdsWithin_mono x hsub)
    -- On that set the slope is identically `0`.
    have hslope0 : Filter.Tendsto (slope D x)
        (nhdsWithin x ({b : ℝ | D b = 0} \ {x})) (nhds (0 : ℂ)) := by
      refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [self_mem_nhdsWithin] with b hb
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hb
      rw [slope_def_module, hb.1, hDx, sub_zero, smul_zero]
    exact tendsto_nhds_unique htend' hslope0
  -- ============================================================
  -- THE HORIZONTAL CORE: the statement for the direction `1`.
  -- ============================================================
  have core : ∀ {f g : ℂ → ℂ}, HasWeakDirDeriv 1 g f Set.univ → LocallyIntegrable g →
      (∀ᵐ z, DifferentiableAt ℝ f z) → LocallyIntegrable f →
      ∀ᵐ z, (fderiv ℝ f z) 1 = g z := by
    clear hg hgloc hdiff hv hfloc f g v
    intro f g hg hgL hdiff hfL
    -- The AC representative `f'` of `f` with horizontal line-derivative `g`.
    obtain ⟨f', hf'ae, hacl⟩ := exists_aclHorizontal_of_hasWeakDirDeriv_one hfL hgL hg
    -- Move to `ℝ × ℝ` through the volume-preserving real-coordinate equivalence.
    have hemb := Complex.measurableEquivRealProd.measurableEmbedding
    have hmp := Complex.volume_preserving_equiv_real_prod
    have hmpsymm : MeasurePreserving Complex.measurableEquivRealProd.symm
        (volume : Measure (ℝ × ℝ)) (volume : Measure ℂ) :=
      hmp.symm Complex.measurableEquivRealProd
    -- `f' =ᵐ f` on `ℂ`, transferred to `ℝ × ℝ` slices.
    have hf'ae2 : (fun p : ℝ × ℝ => f' ⟨p.1, p.2⟩) =ᵐ[volume.prod volume]
        (fun p : ℝ × ℝ => f ⟨p.1, p.2⟩) := by
      rw [← Measure.volume_eq_prod]
      have := hmpsymm.quasiMeasurePreserving.ae_eq_comp hf'ae
      filter_upwards [this] with p hp
      simpa [Complex.measurableEquivRealProd_symm_apply] using hp
    -- `f` differentiable a.e., transferred to `ℝ × ℝ`.
    have hdiff2 : ∀ᵐ p : ℝ × ℝ, DifferentiableAt ℝ f ⟨p.1, p.2⟩ := by
      have := hmpsymm.quasiMeasurePreserving.ae hdiff
      filter_upwards [this] with p hp
      simpa [Complex.measurableEquivRealProd_symm_apply] using hp
    -- Per-line a.e.-equality of the slices, from `hf'ae2` by Fubini.
    have hslice_eq : ∀ᵐ y : ℝ,
        (fun x : ℝ => f' ⟨x, y⟩) =ᵐ[volume] (fun x : ℝ => f ⟨x, y⟩) := by
      have hswap : (fun p : ℝ × ℝ => f' ⟨p.2, p.1⟩) =ᵐ[volume.prod volume]
          (fun p : ℝ × ℝ => f ⟨p.2, p.1⟩) := by
        have h := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
          (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae_eq hf'ae2
        simpa [Function.comp_def, Prod.swap] using h
      exact Measure.ae_ae_eq_of_ae_eq_uncurry hswap
    -- Per-line a.e.-`DifferentiableAt`, from `hdiff2` by Fubini.
    have hdiff_line : ∀ᵐ y : ℝ,
        ∀ᵐ x : ℝ, DifferentiableAt ℝ f ⟨x, y⟩ := by
      have hswap : ∀ᵐ p : ℝ × ℝ, DifferentiableAt ℝ f ⟨p.2, p.1⟩ := by
        have h := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
          (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae hdiff2
        simpa [Prod.swap] using! h
      exact MeasureTheory.Measure.ae_ae_of_ae_prod hswap
    -- The conclusion, assembled at the `ℝ × ℝ` level via the curried per-line facts.
    -- We first prove the per-line statement `∀ᵐ y, ∀ᵐ x, GOAL⟨x,y⟩`, then transfer
    -- back to `ℂ` through the measure-preserving equivalence.
    have hline : ∀ᵐ y : ℝ, ∀ᵐ x : ℝ, (fderiv ℝ f ⟨x, y⟩) 1 = g ⟨x, y⟩ := by
      filter_upwards [hacl, hslice_eq, hdiff_line] with y hy_acl hy_eq hy_diff
      obtain ⟨_, hy_deriv⟩ := hy_acl
      -- On this good line, the f'-slice has `HasDerivAt … (g⟨x,y⟩)` a.e.,
      -- `f` is differentiable, and the two slices agree a.e.
      filter_upwards [hy_deriv, hy_diff, hy_eq] with x hx_deriv hx_diff hx_eq
      -- (i) the `f`-slice has `HasDerivAt … ((fderiv ℝ f ⟨x,y⟩) 1)` (line direction 1).
      have hsliceF : HasDerivAt (fun t : ℝ => f ⟨t, y⟩) ((fderiv ℝ f ⟨x, y⟩) 1) x := by
        have haff : HasDerivAt (fun t : ℝ => (⟨t, y⟩ : ℂ)) (1 : ℂ) x := by
          have he : (fun t : ℝ => (⟨t, y⟩ : ℂ)) =
              fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I := by
            funext t; apply Complex.ext <;> simp
          rw [he]
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I)
        have hfd : HasFDerivAt f (fderiv ℝ f ⟨x, y⟩) ⟨x, y⟩ := hx_diff.hasFDerivAt
        simpa using! hfd.comp_hasDerivAt x haff
      -- (ii) the `f'`-slice has `HasDerivAt … (g⟨x,y⟩)`.
      -- (iii) the slices agree a.e. (in the line variable) and at `x`.
      -- The difference `D` is a.e. zero, vanishes at `x`, and has derivative
      -- `(fderiv ℝ f ⟨x,y⟩) 1 - g⟨x,y⟩`; by `aux` that derivative is `0`.
      have hDae : (fun t : ℝ => f ⟨t, y⟩ - f' ⟨t, y⟩) =ᵐ[volume] 0 := by
        filter_upwards [hy_eq] with t ht
        simp only [Pi.zero_apply]
        rw [ht]; ring
      have hDx : (fun t : ℝ => f ⟨t, y⟩ - f' ⟨t, y⟩) x = 0 := by
        change f ⟨x, y⟩ - f' ⟨x, y⟩ = 0; rw [hx_eq]; ring
      have hDderiv : HasDerivAt (fun t : ℝ => f ⟨t, y⟩ - f' ⟨t, y⟩)
          ((fderiv ℝ f ⟨x, y⟩) 1 - g ⟨x, y⟩) x := hsliceF.sub hx_deriv
      exact sub_eq_zero.mp (aux hDae hDx hDderiv)
    -- Transfer `∀ᵐ y, ∀ᵐ x, P⟨x,y⟩` back to `∀ᵐ z:ℂ, P z`.
    -- The predicate set is measurable once `g` is replaced by a strongly-measurable
    -- representative `g₀ =ᵐ g`; we prove the conclusion for `g₀` at the `ℝ × ℝ` level
    -- via `ae_prod_iff_ae_ae`, pull it back along the equivalence, then return to `g`.
    set g₀ : ℂ → ℂ := hgL.aestronglyMeasurable.mk g with hg₀_def
    have hg₀_ae : g =ᵐ[volume] g₀ := hgL.aestronglyMeasurable.ae_eq_mk
    have hg₀_meas : Measurable g₀ := hgL.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    -- The lifted predicate, with `g₀`, has a measurable set.
    have hLHSmeas : Measurable (fun p : ℝ × ℝ => (fderiv ℝ f ⟨p.1, p.2⟩) 1) :=
      (measurable_fderiv_apply_const ℝ f 1).comp Complex.measurableEquivRealProd.symm.measurable
    have hRHSmeas : Measurable (fun p : ℝ × ℝ => g₀ ⟨p.1, p.2⟩) :=
      hg₀_meas.comp Complex.measurableEquivRealProd.symm.measurable
    have hmeasSet : MeasurableSet
        {p : ℝ × ℝ | (fderiv ℝ f ⟨p.1, p.2⟩) 1 = g₀ ⟨p.1, p.2⟩} :=
      measurableSet_eq_fun hLHSmeas hRHSmeas
    -- The per-line statement upgraded from `g` to `g₀` (they agree a.e. per line).
    have hg₀_line : ∀ᵐ y : ℝ,
        (fun x : ℝ => g ⟨x, y⟩) =ᵐ[volume] (fun x : ℝ => g₀ ⟨x, y⟩) := by
      have hg₀2 : (fun p : ℝ × ℝ => g ⟨p.2, p.1⟩) =ᵐ[volume.prod volume]
          (fun p : ℝ × ℝ => g₀ ⟨p.2, p.1⟩) := by
        have hg₀prod : (fun p : ℝ × ℝ => g ⟨p.1, p.2⟩) =ᵐ[volume.prod volume]
            (fun p : ℝ × ℝ => g₀ ⟨p.1, p.2⟩) := by
          rw [← Measure.volume_eq_prod]
          have := hmpsymm.quasiMeasurePreserving.ae_eq_comp hg₀_ae
          filter_upwards [this] with p hp
          simpa [Complex.measurableEquivRealProd_symm_apply] using hp
        have h := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
          (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae_eq hg₀prod
        simpa [Function.comp_def, Prod.swap] using h
      exact Measure.ae_ae_eq_of_ae_eq_uncurry hg₀2
    have hline₀ : ∀ᵐ y : ℝ, ∀ᵐ x : ℝ, (fderiv ℝ f ⟨x, y⟩) 1 = g₀ ⟨x, y⟩ := by
      filter_upwards [hline, hg₀_line] with y hy hy₀
      filter_upwards [hy, hy₀] with x hx hx₀
      rw [hx, hx₀]
    have hprod : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
        (fderiv ℝ f ⟨p.1, p.2⟩) 1 = g₀ ⟨p.1, p.2⟩ := by
      rw [Measure.ae_prod_iff_ae_ae hmeasSet,
        Measure.ae_ae_comm (p := fun a b : ℝ => (fderiv ℝ f ⟨a, b⟩) 1 = g₀ ⟨a, b⟩) hmeasSet]
      exact hline₀
    have hprod' : ∀ᵐ p : ℝ × ℝ, (fderiv ℝ f ⟨p.1, p.2⟩) 1 = g₀ ⟨p.1, p.2⟩ := by
      rwa [← Measure.volume_eq_prod] at hprod
    have hcz₀ : ∀ᵐ z : ℂ, (fderiv ℝ f z) 1 = g₀ z := by
      have := hmp.quasiMeasurePreserving.ae hprod'
      filter_upwards [this] with z hz
      simpa [Complex.measurableEquivRealProd_apply] using hz
    filter_upwards [hcz₀, hg₀_ae] with z hz hz₀
    rw [hz, ← hz₀]
  -- ============================================================
  -- DISPATCH on the direction.
  -- ============================================================
  rcases hv with rfl | rfl
  · exact core hg hgloc hdiff hfloc
  · -- Reduce `v = I` to `v = 1` via the real/imaginary coordinate swap
    -- `σ z = I · conj z`, exactly as in `exists_aclVertical_of_hasWeakDirDeriv_I`.
    -- The rotation parameter is introduced as a genuine element of `Circle` (with its value
    -- recorded in `hcI`) so that `rotation_apply` matches at strict transparency.
    obtain ⟨cI, hcI⟩ : ∃ c : Circle, (c : ℂ) = Complex.I :=
      ⟨⟨Complex.I, by simp [Submonoid.unitSphere, Metric.sphere]⟩, rfl⟩
    set σ : ℂ ≃ₗᵢ[ℝ] ℂ := Complex.conjLIE.trans (rotation cI) with hσ_def
    have hσ_apply : ∀ z : ℂ, σ z = ⟨z.im, z.re⟩ := by
      intro z
      simp only [hσ_def, LinearIsometryEquiv.trans_apply, Complex.conjLIE_apply, rotation_apply,
        hcI]
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    have hσ_invol : ∀ z : ℂ, σ (σ z) = z := by
      intro z; rw [hσ_apply, hσ_apply]
    -- `σ · I = 1` (the only direction needed below): `σ⟨0,1⟩ = ⟨1,0⟩ = 1`.
    have hσ_I : (σ : ℂ →L[ℝ] ℂ) Complex.I = 1 := by
      have : σ Complex.I = 1 := by rw [hσ_apply]; apply Complex.ext <;> simp
      simpa using this
    -- `σ · 1 = I` (used to read off the conclusion at the end).
    have hσ_one : (σ : ℂ →L[ℝ] ℂ) (1 : ℂ) = Complex.I := by
      have : σ (1 : ℂ) = Complex.I := by rw [hσ_apply]; apply Complex.ext <;> simp
      simpa using this
    have hmp : MeasurePreserving σ volume volume := σ.measurePreserving
    have hemb : MeasurableEmbedding σ := σ.toMeasurableEquiv.measurableEmbedding
    -- Transfer the weak directional derivative to the direction `1`.
    have hweak : HasWeakDirDeriv 1 (fun z => g (σ z)) (fun z => f (σ z)) Set.univ := by
      intro ψ hψ_smooth hψ_cpt _
      have hchain : ∀ w : ℂ,
          (fderiv ℝ (fun z => ψ (σ z)) w) Complex.I = (fderiv ℝ ψ (σ w)) 1 := by
        intro w
        have hd1 : DifferentiableAt ℝ ψ (σ w) :=
          (hψ_smooth.differentiable (by norm_num)).differentiableAt
        have hσd : DifferentiableAt ℝ (fun z => σ z) w :=
          σ.toContinuousLinearEquiv.differentiableAt
        have he : (fun z => ψ (σ z)) = ψ ∘ (fun z => σ z) := rfl
        rw [he, fderiv_comp w hd1 hσd]
        have hσfd : fderiv ℝ (fun z => σ z) w = (σ : ℂ →L[ℝ] ℂ) :=
          (σ.toContinuousLinearEquiv.hasFDerivAt).fderiv
        rw [hσfd]
        simp only [ContinuousLinearMap.comp_apply]
        rw [hσ_I]
      have hψσ_smooth := hψ_smooth.comp σ.toContinuousLinearEquiv.contDiff
      have hψσ_cpt : HasCompactSupport (fun z => ψ (σ z)) := by
        have := hψ_cpt.comp_homeomorph σ.toHomeomorph
        simpa using! this
      have hH := hg (fun z => ψ (σ z)) hψσ_smooth hψσ_cpt (by simp)
      rw [show (fun z => ((fderiv ℝ (fun z => ψ (σ z)) z) Complex.I) • f z)
            = (fun z => ((fderiv ℝ ψ (σ z)) 1) • f z) from
            funext (fun z => by rw [hchain z])] at hH
      have hLHS : (∫ w, ((fderiv ℝ ψ w) 1) • f (σ w))
          = ∫ z, ((fderiv ℝ ψ (σ z)) 1) • f z := by
        have := MeasureTheory.integral_comp σ (fun w => ((fderiv ℝ ψ w) 1) • f (σ w))
        rw [← this]
        refine integral_congr_ae ?_; filter_upwards with z; rw [hσ_invol]
      have hRHS : (∫ w, ψ w • g (σ w)) = ∫ z, ψ (σ z) • g z := by
        have := MeasureTheory.integral_comp σ (fun w => ψ w • g (σ w))
        rw [← this]
        refine integral_congr_ae ?_; filter_upwards with z; rw [hσ_invol]
      rw [hLHS, hRHS]
      exact hH
    -- Local integrability of `f∘σ` and `g∘σ`, preserved by `σ`.
    have hLIcomp : ∀ {u : ℂ → ℂ}, LocallyIntegrable u volume →
        LocallyIntegrable (fun z => u (σ z)) volume := by
      intro u hu
      rw [MeasureTheory.locallyIntegrable_iff]
      intro K hK
      have hpre : (σ ⁻¹' (σ '' K)) = K := Set.preimage_image_eq _ σ.injective
      have hKimg : IsCompact (σ '' K) := hK.image σ.continuous
      have := (hmp.integrableOn_comp_preimage hemb (f := u) (s := σ '' K)).mpr
        (hu.integrableOn_isCompact hKimg)
      rwa [hpre] at this
    -- `f∘σ` differentiable a.e. (`σ` is a diffeo and measure-preserving).
    have hdiffσ : ∀ᵐ w, DifferentiableAt ℝ (fun z => f (σ z)) w := by
      have hpre := hmp.quasiMeasurePreserving.ae hdiff
      filter_upwards [hpre] with w hw
      exact hw.comp w σ.toContinuousLinearEquiv.differentiableAt
    -- Apply the horizontal core to `F := f∘σ`, `G := g∘σ`.
    have hcore := core hweak (hLIcomp hgloc) hdiffσ (hLIcomp hfloc)
    -- `(fderiv ℝ (f∘σ) w) 1 = (fderiv ℝ f (σ w)) (σ 1) = (fderiv ℝ f (σ w)) I`.
    have hkey : ∀ᵐ w, (fderiv ℝ f (σ w)) Complex.I = g (σ w) := by
      filter_upwards [hcore, hmp.quasiMeasurePreserving.ae hdiff] with w hw hwd
      have hσd : DifferentiableAt ℝ (fun z => σ z) w :=
        σ.toContinuousLinearEquiv.differentiableAt
      have hchainw : (fderiv ℝ (fun z => f (σ z)) w) (1 : ℂ)
          = (fderiv ℝ f (σ w)) Complex.I := by
        have he : (fun z => f (σ z)) = f ∘ (fun z => σ z) := rfl
        rw [he, fderiv_comp w hwd hσd]
        have hσfd : fderiv ℝ (fun z => σ z) w = (σ : ℂ →L[ℝ] ℂ) :=
          (σ.toContinuousLinearEquiv.hasFDerivAt).fderiv
        rw [hσfd]
        simp only [ContinuousLinearMap.comp_apply]
        rw [hσ_one]
      rw [← hchainw]; exact hw
    -- Change variables `w ↦ σ w` (measure-preserving involution) to conclude.
    have := hmp.quasiMeasurePreserving.ae hkey
    filter_upwards [this] with z hz
    rw [hσ_invol] at hz
    exact hz

end RiemannDynamics
