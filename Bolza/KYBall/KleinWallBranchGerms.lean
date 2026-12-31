/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinTrialWall

/-! Interior branch values determine the weak integrand and the seam differential. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KleinWallBranchGerms

open Filter MeasureTheory Set
open scoped ContDiff Topology
open ThinPartFermi (Plane)

private theorem ae_fst_ne (x : ℝ) : ∀ᵐ p : Plane ∂volume, p.1 ≠ x := by
  apply ae_iff.mpr
  simp only [not_not]
  have he : {p : Plane | p.1 = x} = ({x} : Set ℝ) ×ˢ (univ : Set ℝ) := by ext; simp
  change ((volume : Measure ℝ).prod volume) {p : Plane | p.1 = x} = 0
  rw [he, Measure.prod_prod, measure_singleton, zero_mul]

private theorem ae_snd_ne (x : ℝ) : ∀ᵐ p : Plane ∂volume, p.2 ≠ x := by
  apply ae_iff.mpr
  simp only [not_not]
  have he : {p : Plane | p.2 = x} = (univ : Set ℝ) ×ˢ ({x} : Set ℝ) := by ext; simp
  change ((volume : Measure ℝ).prod volume) {p : Plane | p.2 = x} = 0
  rw [he, Measure.prod_prod, measure_singleton, mul_zero]

theorem open_subset_closed {a b c h : ℝ} :
    Ioo a b ×ˢ Ioo c h ⊆ Icc ((a,c) : Plane) (b,h) := by
  intro p hp
  exact ⟨⟨hp.1.1.le, hp.2.1.le⟩, ⟨hp.1.2.le, hp.2.2.le⟩⟩

theorem ae_open_rectangle (a b c h : ℝ) :
    ∀ᵐ p ∂(volume : Measure Plane).restrict (Icc ((a,c) : Plane) (b,h)),
      p ∈ Ioo a b ×ˢ Ioo c h := by
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (ae_fst_ne a),
    ae_restrict_of_ae (ae_fst_ne b), ae_restrict_of_ae (ae_snd_ne c),
    ae_restrict_of_ae (ae_snd_ne h)] with p hp ha hb hc hh
  exact ⟨⟨lt_of_le_of_ne hp.1.1 ha.symm, lt_of_le_of_ne hp.2.1 hb⟩,
    ⟨lt_of_le_of_ne hp.1.2 hc.symm, lt_of_le_of_ne hp.2.2 hh⟩⟩

/-- Values on an open branch determine its germ at each interior point. -/
theorem ae_germ_of_open {U : Set Plane} {μ : Measure Plane} {f g : Plane → ℝ}
    (hU : IsOpen U) (he : EqOn f g U) (hμ : ∀ᵐ p ∂μ, p ∈ U) :
    ∀ᵐ p ∂μ, f =ᶠ[𝓝 p] g := by
  filter_upwards [hμ] with p hp
  filter_upwards [hU.mem_nhds hp] with q hq
  exact he hq

/-- The test pairs almost everywhere with the branch germ from the open
rectangle, even though the integration piece includes its edges. -/
theorem ae_germ_of_eqOn {a b c h : ℝ} {f g : Plane → ℝ}
    (he : EqOn f g (Ioo a b ×ˢ Ioo c h)) :
    ∀ᵐ p ∂(volume : Measure Plane).restrict (Icc ((a,c) : Plane) (b,h)), f =ᶠ[𝓝 p] g := by
  exact ae_germ_of_open (isOpen_Ioo.prod isOpen_Ioo) he (ae_open_rectangle a b c h)

/-- The derivatives of two C¹ functions that agree on an open set also
agree at every point of its closure where both functions are C¹. -/
theorem differential_of_eqOn_open {U : Set Plane} (hU : IsOpen U)
    {f g : Plane → ℝ} (he : EqOn f g U) {p : Plane} (hp : p ∈ closure U)
    (hf : ContDiffAt ℝ 1 f p) (hg : ContDiffAt ℝ 1 g p) :
    fderiv ℝ f p = fderiv ℝ g p := by
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hp
  have he' : fderiv ℝ f =ᶠ[𝓝[U] p] fderiv ℝ g := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hq' : f =ᶠ[𝓝 q] g := by
      filter_upwards [hU.mem_nhds hq] with u hu
      exact he hu
    exact hq'.fderiv_eq
  exact tendsto_nhds_unique_of_eventuallyEq
    (hf.fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
    (hg.fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt he'

/-- If both functions have continuous differentials at a boundary point, the
interior branch equality also forces their differentials to agree there. -/
theorem differential_of_eqOn {a b c h : ℝ} (hab : a < b) (hch : c < h)
    {f g : Plane → ℝ} (he : EqOn f g (Ioo a b ×ˢ Ioo c h))
    {p : Plane} (hp : p ∈ Icc ((a,c) : Plane) (b,h))
    (hf : ContDiffAt ℝ 1 f p) (hg : ContDiffAt ℝ 1 g p) :
    fderiv ℝ f p = fderiv ℝ g p := by
  have hp' : p ∈ closure (Ioo a b ×ˢ Ioo c h) := by
    rw [closure_prod_eq, closure_Ioo hab.ne, closure_Ioo hch.ne]
    exact ⟨⟨hp.1.1, hp.2.1⟩, ⟨hp.1.2, hp.2.2⟩⟩
  exact differential_of_eqOn_open (isOpen_Ioo.prod isOpen_Ioo) he hp' hf hg

end Bolza.KYBall.KleinWallBranchGerms

#print axioms Bolza.KYBall.KleinWallBranchGerms.ae_open_rectangle
#print axioms Bolza.KYBall.KleinWallBranchGerms.ae_germ_of_eqOn
#print axioms Bolza.KYBall.KleinWallBranchGerms.differential_of_eqOn

#print axioms Bolza.KYBall.KleinWallBranchGerms.ae_germ_of_open
#print axioms Bolza.KYBall.KleinWallBranchGerms.differential_of_eqOn_open
