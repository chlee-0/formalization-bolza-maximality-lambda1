/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinVertexLocalSmooth
import Bolza.KYBall.NativeCayleyWeak
import Bolza.KYBall.NativeDiskTest

/-! Remove one point from the native weak test equation on an embedded disk.
The conformal transport keeps the native L² load and the Dirichlet pairing.
The cutoff limit is the one in `KleinVertexLocalSmooth`.

This supplies the vertex step in the piecewise integration by parts for the
reflected KY trial.
-/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.NativeWeakVertexRemoval

open Filter GluedCurve MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Manifold Topology UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open ThinPartCayleySchwarz (fromDisk fromDisk_ofComplex fromDisk_zero inverseExpr inverseExpr_pos
  inverseExpr_analyticAt)
open RadialCoordinates (diskRadius)
open EuclideanRadialPair (pairing)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "H" => Reference.H1 G A
local notation "val" => Reference.value G A
local notation "D" => Reference.energy G A
local notation "lift" => Reference.lift G A
local notation "upper" => UpperHalfPlane.upperHalfPlaneSet
local notation "pull" => fun (z : ℍ) (t : Space → ℝ) =>
  t ∘ G.projection ∘ UpperHalfPlane.ofComplex ∘ inverseExpr z
local notation "densityLoad" => fun (z : ℍ) (d : Space → ℝ) (w : ℂ) =>
  WPDiskMeanValue.density w * d (G.projection (fromDisk z w))

private theorem radius_lt_unit {r : ℝ} (hr : r < 1) : diskRadius r < diskRadius 1 :=
  (WPDiskEmbedding.tanh_lt_tanh_iff (r / 2) (1 / 2)).mpr (by linarith)

private theorem pull_contDiffOn (z : ℍ) {n : ℕ∞ω} {t : Space → ℝ}
    (ht : ContDiffOn ℝ n (t ∘ G.projection ∘ UpperHalfPlane.ofComplex) upper) :
    ContDiffOn ℝ n (pull z t) (ball (0 : ℂ) 1) := by
  intro w hw
  have hw' := mem_ball_zero_iff.mp hw
  exact ((ht.contDiffAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds
    (inverseExpr_pos z w hw'))).comp w
      (((inverseExpr_analyticAt z w hw').restrict_scalars ℝ).of_le (by simp))).contDiffWithinAt

private theorem pull_test (z : ℍ) {r : ℝ} (hr : r < 1) (t : Space → ℝ)
    (ht : Reference.Smooth t) (hs : tsupport t ⊆ G.projection '' ball z r) :
    ∃ η : ℂ → ℝ, ContDiff ℝ ∞ η ∧ tsupport η ⊆ ball (0 : ℂ) (diskRadius r) ∧
      EqOn (pull z t) η (ball (0 : ℂ) (diskRadius r)) := by
  let U := ball (0 : ℂ) (diskRadius r)
  let B := closedBall (0 : ℂ) (diskRadius r)
  let p := G.projection ∘ fromDisk z
  let K := p ⁻¹' tsupport t ∩ B
  let η : ℂ → ℝ := U.indicator (pull z t)
  have hsmall : ∀ w ∈ B, ‖w‖ < diskRadius 1 := fun w hw =>
    (mem_closedBall_zero_iff.mp hw).trans_lt (radius_lt_unit hr)
  have hp : ContinuousOn p B := by
    intro w hw
    have hcoord := WPDiskVolume.fromDisk_real_analyticAt z w
      ((hsmall w hw).trans (Real.tanh_lt_one _))
    exact ((G.localDiffeo (fromDisk z w)).contMDiffAt.continuousAt.comp
      hcoord.continuousAt).continuousWithinAt
  obtain ⟨C, hC, heC⟩ := continuousOn_iff_isClosed.mp hp (tsupport t) (isClosed_tsupport t)
  have hK : IsClosed K := by
    change IsClosed (p ⁻¹' tsupport t ∩ B)
    rw [heC]
    exact hC.inter isClosed_closedBall
  have hKU : K ⊆ U := by
    intro w hw
    have hw₁ := hsmall w hw.2
    have hw' := hw₁.trans (Real.tanh_lt_one _)
    have hwu := (WPDiskEmbedding.fromDisk_ball_iff z w hw' 1).mpr hw₁
    obtain ⟨v, hv, he⟩ := hs hw.1
    have hvu : v ∈ ball z 1 := mem_ball.mpr ((mem_ball.mp hv).trans hr)
    have heq : v = fromDisk z w := DiskEmbedding.unit_disk_injective G z hvu hwu he
    rw [heq] at hv
    exact mem_ball_zero_iff.mpr ((WPDiskEmbedding.fromDisk_ball_iff z w hw' r).mp hv)
  have hηK : tsupport η ⊆ K := by
    apply closure_minimal _ hK
    intro w hw
    change η w ≠ 0 at hw
    have hwU : w ∈ U := by
      by_contra hout
      exact hw (indicator_of_notMem hout _)
    have hwB : w ∈ B := ball_subset_closedBall hwU
    have he : η w = t (p w) := by
      rw [show η w = pull z t w from indicator_of_mem hwU _]
      change t (G.projection (UpperHalfPlane.ofComplex (inverseExpr z w))) =
        t (G.projection (fromDisk z w))
      rw [← fromDisk_ofComplex z w ((hsmall w hwB).trans (Real.tanh_lt_one _))]
    exact ⟨subset_tsupport t (show t (p w) ≠ 0 from he ▸ hw), hwB⟩
  refine ⟨η, contDiff_iff_contDiffAt.mpr ?_, hηK.trans hKU, fun _ hw =>
    (indicator_of_mem hw (pull z t)).symm⟩
  intro w
  by_cases hw : w ∈ tsupport η
  · have hwU := hKU (hηK hw)
    have hw₁ : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr
      ((mem_ball_zero_iff.mp hwU).trans (Real.tanh_lt_one _))
    apply ((pull_contDiffOn G z (NativeUpperSmooth.contDiffOn G ht)).contDiffAt
      (isOpen_ball.mem_nhds hw₁)).congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds hwU] with v hv
    exact indicator_of_mem hv _
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hw)

private theorem extend_punctured_test (z : ℍ) {r : ℝ} (hr : r < 1) (θ : ℂ → ℝ)
    (hθ : ContDiff ℝ ∞ θ) (hz : θ =ᶠ[𝓝 (0 : ℂ)] (fun _ => 0))
    (hs : tsupport θ ⊆ ball (0 : ℂ) (diskRadius r)) :
    ∃ t : Space → ℝ, Reference.Smooth t ∧ tsupport t ⊆ G.projection '' (ball z r \ {z}) ∧
      EqOn (pull z t) θ (ball (0 : ℂ) (diskRadius r)) := by
  have hR := radius_lt_unit hr
  obtain ⟨t, ht, hSupp, he⟩ := NativeDiskTest.exists_test_supported G
    (DiskEmbedding.bolza_injRadiusAtLeastOne G) z (R := diskRadius r) hR θ hθ.contDiffOn (fun w _ hw =>
      image_eq_zero_of_notMem_tsupport (fun hm => hw (ball_subset_closedBall (hs hm))))
  refine ⟨t, ht, ?_, ?_⟩
  · intro y hy
    obtain ⟨w, hw, rfl⟩ := hSupp hy
    have hwR := mem_ball_zero_iff.mp (hs hw.2)
    have hw' := hwR.trans (Real.tanh_lt_one _)
    refine ⟨fromDisk z w, ⟨(WPDiskEmbedding.fromDisk_ball_iff z w hw' r).mpr hwR, ?_⟩, rfl⟩
    intro hcenter
    have hEq : fromDisk z w = fromDisk z 0 :=
      (mem_singleton_iff.mp hcenter).trans (fromDisk_zero z).symm
    have hw0 : w = 0 := calc
      w = ThinPartCayleySchwarz.toDisk z (fromDisk z w) :=
        (WPDiskEmbedding.toDisk_fromDisk z w hw').symm
      _ = ThinPartCayleySchwarz.toDisk z (fromDisk z 0) :=
        congrArg (fun v : ℍ => ThinPartCayleySchwarz.toDisk z v) hEq
      _ = 0 := WPDiskEmbedding.toDisk_fromDisk z 0 (by norm_num)
    exact (notMem_tsupport_iff_eventuallyEq.mpr hz) (hw0 ▸ hw.2)
  · intro w hw
    have hw₁ := (mem_ball_zero_iff.mp hw).trans hR
    have hw' := hw₁.trans (Real.tanh_lt_one _)
    change t (G.projection (UpperHalfPlane.ofComplex (inverseExpr z w))) = θ w
    rw [← fromDisk_ofComplex z w hw',
      he _ ((WPDiskEmbedding.fromDisk_ball_iff z w hw' 1).mpr hw₁),
      WPDiskEmbedding.toDisk_fromDisk z w hw']

private theorem transport (z : ℍ) {r : ℝ} (hr : r ≤ 1)
    (u : H) (f d t : Space → ℝ) (hd : MemLp d 2 μ)
    (hu : (val u : Space → ℝ) =ᵐ[μ] f)
    (hf : ContDiffOn ℝ 1 (f ∘ G.projection ∘ UpperHalfPlane.ofComplex) upper)
    (ht : Reference.Smooth t) (hs : tsupport t ⊆ G.projection '' ball z r)
    (θ : ℂ → ℝ) (he : EqOn (pull z t) θ (ball (0 : ℂ) (diskRadius r))) :
    let U := ball (0 : ℂ) (diskRadius r)
    IntegrableOn (fun w => densityLoad z d w * θ w) U ∧
      ((D u (lift t ht) = inner ℝ (hd.toLp d) (val (lift t ht))) ↔
        (∫ w in U, pairing (pull z f) θ w) = ∫ w in U, densityLoad z d w * θ w) := by
  intro U
  have h := NativeCayleyWeak.energy_eq_iff_flat G A
    (DiskEmbedding.bolza_injRadiusAtLeastOne G) z hr u f d t hd hu hf ht hs
  have hload : EqOn (fun w => densityLoad z d w * pull z t w)
      (fun w => densityLoad z d w * θ w) U := by
    intro w hw
    exact congrArg (fun s : ℝ => densityLoad z d w * s) (he hw)
  have hp : EqOn (pairing (pull z f) (pull z t)) (pairing (pull z f) θ) U := by
    intro w hw
    have hGerm : pull z t =ᶠ[𝓝 w] θ := by
      filter_upwards [isOpen_ball.mem_nhds hw] with v hv
      exact he hv
    unfold pairing
    rw [hGerm.fderiv_eq]
  have hU : MeasurableSet U := measurableSet_ball
  have hae : ∀ᵐ w ∂(volume : Measure ℂ).restrict U, w ∈ U := ae_restrict_mem hU
  refine ⟨h.1.congr (hae.mono fun _ hw => hload hw), ?_⟩
  rw [← setIntegral_congr_fun hU hp, ← setIntegral_congr_fun hU hload]
  exact h.2

/-- Remove the centre of a small native disk from the support restriction in
the weak equation. The centre is `G.projection z`. The same native H¹ trial
and L² load appear on both sides of the implication. The real-atlas smooth
test interface agrees with `NativeSmoothTestPatching.weak_of_cover_tsupport`. -/
theorem weak_of_punctured (z : ℍ) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (u : H) (F : Lp ℝ 2 μ) (f : Space → ℝ) (hf : ContMDiff P IR 1 f)
    (hu : (val u : Space → ℝ) =ᵐ[μ] f)
    (hweak : ∀ (v : H) (t : Space → ℝ), ContMDiff P IR ∞ t →
      tsupport t ⊆ G.projection '' (ball z r \ {z}) →
      t =ᵐ[μ] (val v : Space → ℝ) → D u v = inner ℝ F (val v))
    (v : H) (t : Space → ℝ) (ht : ContMDiff P IR ∞ t)
    (hs : tsupport t ⊆ G.projection '' ball z r)
    (hv : t =ᵐ[μ] (val v : Space → ℝ)) : D u v = inner ℝ F (val v) := by
  have ht' : Reference.Smooth t := ht.comp (ThinPartRealModel.identity_to_real.of_le (by simp))
  have htlift : (val (lift t ht') : Space → ℝ) =ᵐ[μ] t :=
    T3AxialBaseline.liftSmooth_ae G A t ht'
  have hv' : lift t ht' = v := by
    apply Subtype.ext
    change val (lift t ht') = val v
    exact Lp.ext (Filter.EventuallyEq.trans htlift hv)
  let d : Space → ℝ := F
  have hd : MemLp d 2 μ := Lp.memLp F
  have hd' : hd.toLp d = F := Lp.toLp_coeFn F hd
  have hf' := NativeUpperSmooth.contDiffOn_of_contMDiff G hf
  obtain ⟨η, hη, hSupp, he⟩ := pull_test G z hr₁ t ht' hs
  have h := transport G A z hr₁.le u f d t hd hu hf' ht' hs η he
  rw [← hv', ← hd']
  apply h.2.mpr
  have hC : ContDiffOn ℝ 1 (pull z f) (ball (0 : ℂ) (diskRadius 1)) :=
    (pull_contDiffOn G z hf').mono fun w hw => mem_ball_zero_iff.mpr
      ((mem_ball_zero_iff.mp hw).trans (Real.tanh_lt_one _))
  apply KleinVertexLocalSmooth.weak_of_punctured (RadialCoordinates.radius_pos hr)
    (radius_lt_unit hr₁) _ η _ hC hη h.1
  intro θ hθ hz hSub
  obtain ⟨χ, hχ, hχSupp, hχEq⟩ := extend_punctured_test G z hr₁ θ hθ hz (hSub.trans hSupp)
  have hχlift : (val (lift χ hχ) : Space → ℝ) =ᵐ[μ] χ :=
    T3AxialBaseline.liftSmooth_ae G A χ hχ
  have hχweak := hweak (lift χ hχ) χ (ThinPartRealModel.scalar_smooth χ hχ) hχSupp
    (Filter.EventuallyEq.symm hχlift)
  have hχSupp' : tsupport χ ⊆ G.projection '' ball z r := hχSupp.trans (image_mono diff_subset)
  exact (transport G A z hr₁.le u f d χ hd hu hf' hχ hχSupp' θ hχEq).2.mp
    (by simpa only [hd'] using hχweak)

end Bolza.KYBall.NativeWeakVertexRemoval
