/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.HLineMinMax
import Bolza.KYBall.FirstEigenRepresentative
import Bolza.SpectralTrace.RotationGapSpectrum

/-! Extend a native weak load identity from eigenfunction tests to the full
H¹ domain by uniqueness for the actual shifted resolvent. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeWeakEigenTests

open Bundle GluedCurve MeasureTheory WPNativeBolzaEvaluation
open scoped ContDiff InnerProductSpace Manifold UpperHalfPlane
open SpectralTrace.EigenRegularityNative (eigenspaceAt)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "D" => Reference.energy G A
local notation "val" => Reference.value G A
local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback

/-- Testing against the actual eigenfunctions suffices for the native
weak equation. The test family includes the constant mode. -/
theorem weak_of_eigen_tests (u : Reference.H1 G A) (f : Lp ℝ 2 μ)
    (htest : ∀ (eigenvalue : ℝ) (t : Reference.H1 G A),
      val t ∈ eigenspaceAt G A eigenvalue → D u t = inner ℝ f (val t)) :
    ∀ t : Reference.H1 G A, D u t = inner ℝ f (val t) := by
  letI := gR
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
    (T3NativeWPCover.surjective G)
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, ThinPartFermi.Plane) 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace 𝓘(ℝ, ThinPartFermi.Plane) p) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  obtain ⟨b, level, k, hzero, hpos, hk, hEig, hmem, _⟩ :=
    SpectralTrace.RotationGapSpectrum.exists_basis G A
  let F := f + val u
  let z := ThinPartSourceOperator.shiftedElement G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG A F
  let w := ThinPartSourceOperator.h1Lift G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG A z
  have hVal : val w = ThinPartSourceOperator.resolvent G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A F :=
    ThinPartSourceOperator.h1Lift_value G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A z
  have hΔ : ThinPartSourceOperator.laplace G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A z = F - val w := by
    rw [hVal, eq_sub_iff_add_eq]
    exact ThinPartSourceOperator.shifted_inverse G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A F
  have hw (t : Reference.H1 G A) : D w t = inner ℝ (F - val w) (val t) := by
    rw [HLineMinMax.energy_eq_dirichlet, ← hΔ]
    exact ThinPartSourceOperator.laplace_weak G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A z t
  have hSym (x y : Reference.H1 G A) : D x y = D y x :=
    LocalMaximalitySourceRayleigh.energy_symmetric G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A x y
  have hPair (n : ℕ) (t : Reference.H1 G A) : D t (k n) = level n * inner ℝ (b n) (val t) := by
    rw [hSym, HLineMinMax.energy_eq_dirichlet, hEig, real_inner_smul_left]
  have he : val u = val w := by
    apply b.repr.injective
    ext n
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]
    have hlevel : 0 ≤ level n := by
      cases n with
      | zero => exact hzero.ge
      | succ n => exact (hpos n).le
    apply mul_left_cancel₀ (show level n + 1 ≠ 0 by positivity)
    have hk' : val (k n) = b n := hk n
    have hTrial := htest (level n) (k n) (by rw [hk']; exact hmem n)
    have hLoad := hw (k n)
    change D w (k n) = inner ℝ (f + val u - val w) (val (k n)) at hLoad
    rw [hPair, hk'] at hTrial
    rw [hPair, hk', inner_sub_left, inner_add_left,
      real_inner_comm (b n) (val u), real_inner_comm (b n) (val w)] at hLoad
    linear_combination hTrial - hLoad
  have huw : u = w := Subtype.ext he
  intro t
  rw [huw, hw]
  change inner ℝ (f + val u - val w) (val t) = inner ℝ f (val t)
  rw [he, add_sub_cancel_right]

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "CR" => 𝓘(ℝ, ℂ)
local notation "CC" => 𝓘(ℂ, ℂ)
local notation "IR" => 𝓘(ℝ, ℝ)

private theorem smooth_of_lift {g : Space → ℝ}
    (hg : ContDiffOn ℝ ∞ ((g ∘ G.projection) ∘ UpperHalfPlane.ofComplex)
      UpperHalfPlane.upperHalfPlaneSet) : ContMDiff P IR ∞ g := by
  have hLift : ContMDiff CR IR ∞ (g ∘ G.projection) := by
    intro z
    have hC : ContMDiffAt CC CC ω (fun w : ℍ => (w : ℂ)) z :=
      UpperHalfPlane.contMDiff_coe z
    have hR : ContMDiffAt CR CR ω (fun w : ℍ => (w : ℂ)) z := by
      rw [← contMDiffWithinAt_univ] at hC ⊢
      have h := contMDiffWithinAt_iff.mp hC
      exact contMDiffWithinAt_iff.mpr ⟨h.1, h.2.restrict_scalars ℝ⟩
    have hFlat := (hg.contDiffAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)).contMDiffAt
    simpa only [Function.comp_def, UpperHalfPlane.ofComplex_apply] using
      hFlat.comp z (hR.of_le (by simp))
  intro p
  obtain ⟨z, rfl⟩ := T3NativeWPCover.surjective G p
  let L := G.localDiffeo z
  have hInv := L.contMDiffAt_localInverse.of_le (show (∞ : ℕ∞ω) ≤ ω by simp)
  refine ((hLift _).comp _ hInv).congr_of_eventuallyEq ?_
  filter_upwards [L.localInverse_eventuallyEq_right] with y hy
  exact congrArg g hy.symm

/-- Testing the native weak equation against smooth native scalars suffices.
For each counted eigenfunction the smooth scalar and the tested H¹ element
represent the same native L² class. -/
theorem weak_of_smooth_tests (u : Reference.H1 G A) (f : Lp ℝ 2 μ)
    (htest : ∀ (t : Reference.H1 G A) (g : Space → ℝ), ContMDiff P IR ∞ g →
      g =ᵐ[μ] (val t : Space → ℝ) → D u t = inner ℝ f (val t)) :
    ∀ t : Reference.H1 G A, D u t = inner ℝ f (val t) := by
  apply weak_of_eigen_tests G A u f
  intro e t ht
  obtain ⟨g, _, hvalue, hLift, _⟩ :=
    FirstEigenRepresentative.exists_representative_at G A ht
  exact htest t g (smooth_of_lift G hLift) hvalue

end Bolza.KYBall.NativeWeakEigenTests

#print axioms Bolza.KYBall.NativeWeakEigenTests.weak_of_eigen_tests
#print axioms Bolza.KYBall.NativeWeakEigenTests.weak_of_smooth_tests
