/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinAffineWallFlux
import Bolza.KYBall.NativeKleinWallInterior
import Batteries.Tactic.OpenPrivate

/-! Local native weak tests on two affine branch rectangles. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeAffineWallInterior

open Filter GluedCurve MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Manifold UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open ThinPartFermi (Plane)
open NativeKleinMetric (point)
open NativeKleinPatch (chart)
open KleinAffineWallFlux (affine)
open KleinWallBranchGerms (open_subset_closed ae_open_rectangle ae_germ_of_open differential_of_eqOn_open)
open NativeTrialTestSupport (classicalGradient)
open Gap.GroundStateWeak (gradient)

open private affine_image_null from Bolza.KYBall.KleinAffineWallFlux
open private scalar_readout_contDiffAt from Bolza.KYBall.NativeKleinWallInterior

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

private def affineHomeomorph (M : Plane ≃L[ℝ] Plane) (o : Plane) : Plane ≃ₜ Plane :=
  M.toHomeomorph.trans (Homeomorph.addRight o)

private theorem affine_eq_homeomorph (M : Plane ≃L[ℝ] Plane) (o : Plane) :
    affine M o = affineHomeomorph M o := rfl

private theorem open_affine_rectangle (M : Plane ≃L[ℝ] Plane) (o : Plane) (a b c h : ℝ) :
    IsOpen (affine M o '' (Ioo a b ×ˢ Ioo c h)) := by
  rw [affine_eq_homeomorph]
  exact (affineHomeomorph M o).isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo)

theorem ae_open_affine_rectangle (M : Plane ≃L[ℝ] Plane) (o : Plane) (a b c h : ℝ) :
    ∀ᵐ p ∂(volume : Measure Plane).restrict (affine M o '' Icc ((a,c) : Plane) (b,h)),
      p ∈ affine M o '' (Ioo a b ×ˢ Ioo c h) := by
  let U := Ioo a b ×ˢ Ioo c h
  let S := Icc ((a,c) : Plane) (b,h)
  have hU : MeasurableSet U := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have hnull : (volume : Measure Plane) (Uᶜ ∩ S) = 0 := by
    have h := ae_iff.mp (ae_open_rectangle a b c h)
    change (volume : Measure Plane).restrict S Uᶜ = 0 at h
    rwa [Measure.restrict_apply hU.compl] at h
  apply ae_iff.mpr
  change (volume : Measure Plane).restrict (affine M o '' S) (affine M o '' U)ᶜ = 0
  rw [Measure.restrict_apply (open_affine_rectangle M o a b c h).measurableSet.compl]
  apply measure_mono_null (t := affine M o '' (Uᶜ ∩ S))
    _ (affine_image_null M o (hU.compl.inter measurableSet_Icc) hnull)
  rintro _ ⟨hnot, q, hq, rfl⟩
  exact ⟨q, ⟨fun hq' => hnot ⟨q, hq', rfl⟩, hq⟩, rfl⟩

private theorem closure_open_affine_rectangle (M : Plane ≃L[ℝ] Plane) (o : Plane)
    {a b c h : ℝ} (hab : a < b) (hch : c < h) :
    closure (affine M o '' (Ioo a b ×ˢ Ioo c h)) = affine M o '' Icc ((a,c) : Plane) (b,h) := by
  rw [affine_eq_homeomorph, ← (affineHomeomorph M o).image_closure, closure_prod_eq,
    closure_Ioo hab.ne, closure_Ioo hch.ne]
  have he : Icc a b ×ˢ Icc c h = Icc ((a,c) : Plane) (b,h) := by
    ext q
    exact ⟨fun hq => ⟨⟨hq.1.1, hq.2.1⟩, ⟨hq.1.2, hq.2.2⟩⟩,
      fun hq => ⟨⟨hq.1.1, hq.2.1⟩, ⟨hq.1.2, hq.2.2⟩⟩⟩
  rw [he]

variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
variable (I : ℍ ≃ᵢ ℍ) (z : ℍ)

local notation "C" => chart G I z
local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "H" => Reference.H1 G A
local notation "val" => Reference.value G A

/-- The affine wall weak equation from the values on its open halves.
The supplied load readouts are almost everywhere in the original Klein measure. -/
theorem weak_of_open_branches_ae
    (u v : H) (L : Lp ℝ 2 μ) (g t : Space → ℝ)
    (hg : ContMDiff P IR 1 g) (ht : ContMDiff P IR 1 t)
    (hu : ∀ᵐ y ∂μ, gradient G A u y = classicalGradient G g y)
    (hv : ∀ᵐ y ∂μ, gradient G A v y = classicalGradient G t y)
    (hval : ∀ᵐ y ∂μ, val v y = t y)
    {a m b c h : ℝ} (M : Plane ≃L[ℝ] Plane) (o : Plane)
    (ham : a < m) (hmb : m < b) (hch : c < h)
    (f₁ f₂ : Plane → ℝ) :
    let B := affine M o
    let R₁ := B '' Icc ((a,c) : Plane) (m,h)
    let R₂ := B '' Icc ((m,c) : Plane) (b,h)
    let U₁ := B '' (Ioo a m ×ˢ Ioo c h)
    let U₂ := B '' (Ioo m b ×ˢ Ioo c h)
    B '' Icc ((a,c) : Plane) (b,h) ⊆ (C).target →
    tsupport t ⊆ (C).symm '' (B '' (Ioo a b ×ˢ Ioo c h)) →
    (∀ p ∈ R₁, ContDiffAt ℝ 2 f₁ p) →
    (∀ p ∈ R₂, ContDiffAt ℝ 2 f₂ p) →
    EqOn (g ∘ point G I) f₁ U₁ →
    EqOn (g ∘ point G I) f₂ U₂ →
    (∀ᵐ p ∂volume.restrict R₁, L ((C).symm p) = KleinTrialLaplacian.laplacian f₁ p) →
    (∀ᵐ p ∂volume.restrict R₂, L ((C).symm p) = KleinTrialLaplacian.laplacian f₂ p) →
    Reference.energy G A u v = inner ℝ L (val v) := by
  intro B R₁ R₂ U₁ U₂ hRect hs hf₁ hf₂ hG₁ hG₂ hL₁ hL₂
  have hb : Continuous B := M.continuous.add continuous_const
  have hsc : B '' (Ioo a b ×ˢ Ioo c h) ⊆ B '' Icc ((a,c) : Plane) (b,h) :=
    image_mono open_subset_closed
  obtain ⟨η, hη, hzero, hTest⟩ := NativeKleinWallReadout.test_readout_of_closed G I z t ht
    (isCompact_Icc.image hb).isClosed hsc hRect hs
  have hB : Function.Injective B := by
    change Function.Injective (affine M o)
    rw [affine_eq_homeomorph]
    exact (affineHomeomorph M o).injective
  have h₁ : R₁ ⊆ (C).target := by
    rintro _ ⟨p,hp,rfl⟩
    exact hRect ⟨p, ⟨hp.1, ⟨hp.2.1.trans hmb.le, hp.2.2⟩⟩, rfl⟩
  have h₂ : R₂ ⊆ (C).target := by
    rintro _ ⟨p,hp,rfl⟩
    exact hRect ⟨p, ⟨⟨ham.le.trans hp.1.1, hp.1.2⟩, hp.2⟩, rfl⟩
  have hOut (p : Plane) (hp : p ∉ Ioo a b ×ˢ Ioo c h) : η (B p) = 0 :=
    hzero _ (by
      rintro ⟨q, hq, he⟩
      exact hp (hB he ▸ hq))
  have hMem : MeasurableSet (R₁ ∪ R₂) :=
    ((isCompact_Icc.image hb).union (isCompact_Icc.image hb)).isClosed.measurableSet
  refine KleinAffineWallFlux.weak_across_chart_wall G A I z u v L g t hg ht hu hv hval
    M o ham.le hmb.le hch.le f₁ f₂ η hη h₁ h₂ ?_ hf₁ hf₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hL₁ hL₂
  · intro x hx
    obtain ⟨_, ⟨p,hp,rfl⟩,rfl⟩ := hs hx
    rcases le_or_gt p.1 m with hm | hm
    · exact Or.inl ⟨B p, ⟨p, ⟨⟨hp.1.1.le,hp.2.1.le⟩,⟨hm,hp.2.2.le⟩⟩, rfl⟩, rfl⟩
    · exact Or.inr ⟨B p, ⟨p, ⟨⟨hm.le,hp.2.1.le⟩,⟨hp.1.2.le,hp.2.2.le⟩⟩, rfl⟩, rfl⟩
  · exact fun y => hOut (a,y) fun hp => (lt_irrefl a) hp.1.1
  · exact fun y => hOut (b,y) fun hp => (lt_irrefl b) hp.1.2
  · exact fun x => hOut (x,c) fun hp => (lt_irrefl c) hp.2.1
  · exact fun x => hOut (x,h) fun hp => (lt_irrefl h) hp.2.2
  · intro y hy
    have hy₁ : B (m,y) ∈ R₁ := ⟨(m,y), ⟨⟨ham.le,hy.1⟩,⟨le_rfl,hy.2⟩⟩, rfl⟩
    have hy₂ : B (m,y) ∈ R₂ := ⟨(m,y), ⟨⟨le_rfl,hy.1⟩,⟨hmb.le,hy.2⟩⟩, rfl⟩
    have hcl₁ : B (m,y) ∈ closure U₁ := (closure_open_affine_rectangle M o ham hch).symm ▸ hy₁
    have hcl₂ : B (m,y) ∈ closure U₂ := (closure_open_affine_rectangle M o hmb hch).symm ▸ hy₂
    have hreg := scalar_readout_contDiffAt G I z g hg (h₁ hy₁)
    exact (differential_of_eqOn_open (open_affine_rectangle M o a m c h) hG₁ hcl₁ hreg
      ((hf₁ _ hy₁).of_le (by norm_num))).symm.trans
      (differential_of_eqOn_open (open_affine_rectangle M o m b c h) hG₂ hcl₂ hreg
        ((hf₂ _ hy₂).of_le (by norm_num)))
  · exact ae_germ_of_open (open_affine_rectangle M o a m c h) hG₁ (ae_open_affine_rectangle M o a m c h)
  · exact ae_germ_of_open (open_affine_rectangle M o m b c h) hG₂ (ae_open_affine_rectangle M o m b c h)
  · exact (ae_restrict_mem hMem).mono fun p hp => hTest p (hp.elim (fun h => h₁ h) (fun h => h₂ h))

end Bolza.KYBall.NativeAffineWallInterior

#print axioms Bolza.KYBall.NativeAffineWallInterior.ae_open_affine_rectangle
#print axioms Bolza.KYBall.NativeAffineWallInterior.weak_of_open_branches_ae
