/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinWallBranchGerms
import Bolza.KYBall.NativeKleinWallReadout
import Bolza.KYBall.NativeKleinWallTest

/-! Reduce the weak equation across a marked wall to the open branch readouts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeKleinWallInterior

open Filter GluedCurve MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold Topology UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open ThinPartFermi (Plane)
open NativeKleinMetric (point)
open NativeKleinPatch (chart inverse_germ)
open NativeTrialTestSupport (classicalGradient)
open Gap.GroundStateWeak (gradient)
open KleinWallBranchGerms (ae_open_rectangle ae_germ_of_eqOn differential_of_eqOn)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
variable (I : ℍ ≃ᵢ ℍ) (z : ℍ)

local notation "C" => chart G I z
local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "H" => Reference.H1 G A
local notation "val" => Reference.value G A

private theorem scalar_readout_contDiffAt (g : Space → ℝ) (hg : ContMDiff P IR 1 g)
    {p : Plane} (hp : p ∈ (C).target) : ContDiffAt ℝ 1 (g ∘ point G I) p := by
  have hC := NativeKleinPatchAtlas.chart_maximal G I z
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn] at hC
  have hinv : ContMDiffAt P P 1 (C).symm p :=
    (hC.2.contMDiffAt ((C).open_target.mem_nhds hp)).of_le (by simp)
  have he : g ∘ (C).symm =ᶠ[𝓝 p] g ∘ point G I :=
    (inverse_germ G I z hp).mono fun q hq => congrArg g hq
  exact (contMDiffAt_iff_contDiffAt.mp (hg.contMDiffAt.comp p hinv)).congr_of_eventuallyEq
    he.symm

/-- On a closed rectangle inside a marked chart, the two open branch formulas
suffice for the native weak equation when the scalar trial already has class C¹. -/
theorem weak_of_open_branches_ae
    (u v : H) (F : Lp ℝ 2 μ) (g t : Space → ℝ)
    (hg : ContMDiff P IR 1 g) (ht : ContMDiff P IR 1 t)
    (hu : ∀ᵐ y ∂μ, gradient G A u y = classicalGradient G g y)
    (hv : ∀ᵐ y ∂μ, gradient G A v y = classicalGradient G t y)
    (hval : ∀ᵐ y ∂μ, val v y = t y)
    {a m b c h : ℝ} (ham : a < m) (hmb : m < b) (hch : c < h)
    (hRect : Icc ((a,c) : Plane) (b,h) ⊆ (C).target)
    (hs : tsupport t ⊆ (C).symm '' (Ioo a b ×ˢ Ioo c h))
    (f₁ f₂ : Plane → ℝ)
    (hf₁ : ∀ p ∈ Icc ((a,c) : Plane) (m,h), ContDiffAt ℝ 2 f₁ p)
    (hf₂ : ∀ p ∈ Icc ((m,c) : Plane) (b,h), ContDiffAt ℝ 2 f₂ p)
    (hG₁ : EqOn (g ∘ point G I) f₁ (Ioo a m ×ˢ Ioo c h))
    (hG₂ : EqOn (g ∘ point G I) f₂ (Ioo m b ×ˢ Ioo c h))
    (hF₁ : ∀ᵐ p ∂volume.restrict (Icc ((a,c) : Plane) (m,h)),
      F ((C).symm p) = KleinTrialLaplacian.laplacian f₁ p)
    (hF₂ : ∀ᵐ p ∂volume.restrict (Icc ((m,c) : Plane) (b,h)),
      F ((C).symm p) = KleinTrialLaplacian.laplacian f₂ p) :
    Reference.energy G A u v = inner ℝ F (val v) := by
  obtain ⟨η,hη,hzero,hTest⟩ := NativeKleinWallReadout.test_readout G I z t ht hRect hs
  have h₁ : Icc ((a,c) : Plane) (m,h) ⊆ (C).target := fun p hp =>
    hRect ⟨hp.1, ⟨hp.2.1.trans hmb.le, hp.2.2⟩⟩
  have h₂ : Icc ((m,c) : Plane) (b,h) ⊆ (C).target := fun p hp =>
    hRect ⟨⟨ham.le.trans hp.1.1, hp.1.2⟩, hp.2⟩
  refine NativeKleinWallTest.weak_across_chart_wall G A I z u v F g t hg ht hu hv hval
    ham.le hmb.le hch.le f₁ f₂ η hη h₁ h₂ ?_ hf₁ hf₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro y hy
    obtain ⟨p,hp,rfl⟩ := hs hy
    rcases le_or_gt p.1 m with hpm | hpm
    · exact Or.inl ⟨p, ⟨⟨hp.1.1.le,hp.2.1.le⟩,⟨hpm,hp.2.2.le⟩⟩, rfl⟩
    · exact Or.inr ⟨p, ⟨⟨hpm.le,hp.2.1.le⟩,⟨hp.1.2.le,hp.2.2.le⟩⟩, rfl⟩
  · exact fun y => hzero (a,y) fun hp => (lt_irrefl a) hp.1.1
  · exact fun y => hzero (b,y) fun hp => (lt_irrefl b) hp.1.2
  · exact fun x => hzero (x,c) fun hp => (lt_irrefl c) hp.2.1
  · exact fun x => hzero (x,h) fun hp => (lt_irrefl h) hp.2.2
  · intro y hy
    have hy₁ : ((m,y) : Plane) ∈ Icc ((a,c) : Plane) (m,h) :=
      ⟨⟨ham.le, hy.1⟩, ⟨le_rfl, hy.2⟩⟩
    have hy₂ : ((m,y) : Plane) ∈ Icc ((m,c) : Plane) (b,h) :=
      ⟨⟨le_rfl, hy.1⟩, ⟨hmb.le, hy.2⟩⟩
    have hg' := scalar_readout_contDiffAt G I z g hg (h₁ hy₁)
    exact (differential_of_eqOn ham hch hG₁ hy₁ hg'
      ((hf₁ _ hy₁).of_le (by norm_num))).symm.trans
      (differential_of_eqOn hmb hch hG₂ hy₂ hg' ((hf₂ _ hy₂).of_le (by norm_num)))
  · exact ae_germ_of_eqOn hG₁
  · exact ae_germ_of_eqOn hG₂
  · filter_upwards [ae_restrict_mem (measurableSet_Icc.union measurableSet_Icc)] with p hp
    exact hTest p (hp.elim (h₁ ·) (h₂ ·))
  · exact hF₁
  · exact hF₂

/-- Pointwise load formulas on the two open halves give the same weak identity. -/
theorem weak_of_open_branches
    (u v : H) (F : Lp ℝ 2 μ) (g t : Space → ℝ)
    (hg : ContMDiff P IR 1 g) (ht : ContMDiff P IR 1 t)
    (hu : ∀ᵐ y ∂μ, gradient G A u y = classicalGradient G g y)
    (hv : ∀ᵐ y ∂μ, gradient G A v y = classicalGradient G t y)
    (hval : ∀ᵐ y ∂μ, val v y = t y)
    {a m b c h : ℝ} (ham : a < m) (hmb : m < b) (hch : c < h)
    (hRect : Icc ((a,c) : Plane) (b,h) ⊆ (C).target)
    (hs : tsupport t ⊆ (C).symm '' (Ioo a b ×ˢ Ioo c h))
    (f₁ f₂ : Plane → ℝ)
    (hf₁ : ∀ p ∈ Icc ((a,c) : Plane) (m,h), ContDiffAt ℝ 2 f₁ p)
    (hf₂ : ∀ p ∈ Icc ((m,c) : Plane) (b,h), ContDiffAt ℝ 2 f₂ p)
    (hG₁ : EqOn (g ∘ point G I) f₁ (Ioo a m ×ˢ Ioo c h))
    (hG₂ : EqOn (g ∘ point G I) f₂ (Ioo m b ×ˢ Ioo c h))
    (hF₁ : EqOn (F ∘ (C).symm) (KleinTrialLaplacian.laplacian f₁) (Ioo a m ×ˢ Ioo c h))
    (hF₂ : EqOn (F ∘ (C).symm) (KleinTrialLaplacian.laplacian f₂) (Ioo m b ×ˢ Ioo c h)) :
    Reference.energy G A u v = inner ℝ F (val v) :=
  weak_of_open_branches_ae G A I z u v F g t hg ht hu hv hval
    ham hmb hch hRect hs f₁ f₂ hf₁ hf₂ hG₁ hG₂
    ((ae_open_rectangle a m c h).mono fun p hp => hF₁ hp)
    ((ae_open_rectangle m b c h).mono fun p hp => hF₂ hp)

end Bolza.KYBall.NativeKleinWallInterior

#print axioms Bolza.KYBall.NativeKleinWallInterior.weak_of_open_branches

#print axioms Bolza.KYBall.NativeKleinWallInterior.weak_of_open_branches_ae
