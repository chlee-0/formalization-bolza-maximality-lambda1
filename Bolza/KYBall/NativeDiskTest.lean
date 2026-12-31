/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.DiskEmbedding
import Bolza.KYBall.Reference

/-! Extension of a compactly supported Cayley test to the actual
Bolza surface. The native weak equation may test its smooth H1 lift. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.NativeDiskTest

open Filter GluedCurve Metric Set Topology
open scoped ContDiff Manifold UpperHalfPlane
open ThinPartCayleySchwarz (toDisk fromDisk fromDisk_toDisk)
open WPNativeBolzaEvaluation (Geometry)

/-- Extend a smooth scalar from the embedded unit disk. A strict bound
on its support puts the zero extension's entire closed support inside
the chart. The extension agrees with the scalar throughout the disk. -/
theorem exists_test_supported (G : Geometry) (hG : DiskEmbedding.injRadiusAtLeastOne G)
    (z : ℍ) {R : ℝ} (hR : R < Real.tanh (1 / 2)) (φ : ℂ → ℝ)
    (hφ : ContDiffOn ℝ ∞ φ (ball 0 (Real.tanh (1 / 2))))
    (hzero : ∀ u ∈ ball (0 : ℂ) (Real.tanh (1 / 2)), u ∉ closedBall 0 R → φ u = 0) :
    ∃ t : Space → ℝ, Reference.Smooth t ∧
      tsupport t ⊆ (G.projection ∘ fromDisk z) '' (closedBall 0 R ∩ tsupport φ) ∧
      ∀ w ∈ ball z 1, t (G.projection w) = φ (toDisk z w) := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold 𝓘(ℝ, ThinPartFermi.Plane) ω Space := ThinPartRealModel.analytic_manifold
  let hgap : ∀ g : G.group, g ≠ 1 → 2 ≤ dist z ((g : ℍ ≃ᵢ ℍ) z) :=
    fun g hg => hG g hg z
  let D := WPDiskVolume.complexChart G.group G.projection G.quotient G.projection_eq
    z 2 1 hgap (by norm_num)
  have hsource : D.source = ball (0 : ℂ) (Real.tanh (1 / 2)) := rfl
  have hD (u : ℂ) : D u = G.projection (fromDisk z u) := rfl
  have hlocal (u : ℂ) (hu : u ∈ D.source) :
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ThinPartFermi.Plane) ω D u :=
    WPDiskVolume.complexParameter_localDiffeomorph G.projection G.localDiffeo z u
      ((mem_ball_zero_iff.mp (hsource ▸ hu)).trans (Real.tanh_lt_one _))
  have hsmall : closedBall (0 : ℂ) R ⊆ D.source := by
    rw [hsource]
    exact fun _ hu => mem_ball.mpr ((mem_closedBall.mp hu).trans_lt hR)
  let t : Space → ℝ := D.target.indicator (φ ∘ D.symm)
  have ht (x : Space) (hx : x ∈ D.target) :
      t =ᶠ[nhds x] φ ∘ D.symm := by
    filter_upwards [D.open_target.mem_nhds hx] with y hy
    exact indicator_of_mem hy _
  let K : Set ℂ := closedBall 0 R ∩ tsupport φ
  have hKsmall : K ⊆ D.source := inter_subset_left.trans hsmall
  have hK : IsCompact (D '' K) :=
    ((isCompact_closedBall (0 : ℂ) R).inter_right (isClosed_tsupport φ)).image_of_continuousOn
      (D.continuousOn.mono hKsmall)
  have hs : tsupport t ⊆ D '' K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    change t x ≠ 0 at hx
    have htarget : x ∈ D.target := by
      by_contra hn
      exact hx (indicator_of_notMem hn _)
    refine ⟨D.symm x, ?_, D.right_inv htarget⟩
    have hvalue : t x = φ (D.symm x) := indicator_of_mem htarget _
    have hne : φ (D.symm x) ≠ 0 := by simpa only [hvalue] using hx
    exact ⟨by
      by_contra hn
      exact hne (hzero _ (hsource ▸ D.map_target htarget) hn),
      subset_closure hne⟩
  refine ⟨t, ?_, ?_, ?_⟩
  · apply contMDiff_of_tsupport
    intro x hx
    have htarget : x ∈ D.target := by
      obtain ⟨u, hu, rfl⟩ := hs hx
      exact D.map_source (hKsmall hu)
    have hinv := (WPDiskVolume.inverse_smooth D hlocal).contMDiffAt
      (D.open_target.mem_nhds htarget)
    have hinv' := (hinv.of_le (by simp : (∞ : ℕ∞ω) ≤ ω)).comp x
      (ThinPartRealModel.identity_to_real.contMDiffAt.of_le (by simp : (∞ : ℕ∞ω) ≤ ω))
    have hf := (hφ.contDiffAt (isOpen_ball.mem_nhds (hsource ▸ D.map_target htarget))).contMDiffAt
    exact (hf.comp x hinv').congr_of_eventuallyEq (ht x htarget)
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := hs hx
    exact ⟨u, hu, (hD u).symm⟩
  · intro w hw
    have hu : toDisk z w ∈ D.source := by
      rw [hsource, mem_ball_zero_iff]
      exact (WPDiskEmbedding.toDisk_ball_iff z w 1).mpr hw
    have himage : D (toDisk z w) = G.projection w := by
      rw [hD, fromDisk_toDisk]
    rw [← himage, show t (D (toDisk z w)) = φ (D.symm (D (toDisk z w))) from
      indicator_of_mem (D.map_source hu) _, D.left_inv hu]

/-- Extend a smooth scalar from the embedded unit disk. A strict bound
on its support puts the zero extension's entire closed support inside
the chart. The extension agrees with the scalar throughout the disk. -/
theorem exists_test (G : Geometry) (hG : DiskEmbedding.injRadiusAtLeastOne G)
    (z : ℍ) {R : ℝ} (hR : R < Real.tanh (1 / 2)) (φ : ℂ → ℝ)
    (hφ : ContDiffOn ℝ ∞ φ (ball 0 (Real.tanh (1 / 2))))
    (hzero : ∀ u ∈ ball (0 : ℂ) (Real.tanh (1 / 2)), u ∉ closedBall 0 R → φ u = 0) :
    ∃ t : Space → ℝ, Reference.Smooth t ∧
      tsupport t ⊆ G.projection '' ball z 1 ∧
      ∀ w ∈ ball z 1, t (G.projection w) = φ (toDisk z w) := by
  obtain ⟨t, ht, hs, hEq⟩ := exists_test_supported G hG z hR φ hφ hzero
  refine ⟨t, ht, ?_, hEq⟩
  intro x hx
  obtain ⟨u, hu, rfl⟩ := hs hx
  have hr : ‖u‖ < Real.tanh (1 / 2) :=
    mem_ball_zero_iff.mp (mem_ball.mpr ((mem_closedBall.mp hu.1).trans_lt hR))
  exact ⟨fromDisk z u, (WPDiskEmbedding.fromDisk_ball_iff z u
    (hr.trans (Real.tanh_lt_one _)) 1).mpr hr, rfl⟩

end Bolza.KYBall.NativeDiskTest

#print axioms Bolza.KYBall.NativeDiskTest.exists_test
#print axioms Bolza.KYBall.NativeDiskTest.exists_test_supported
