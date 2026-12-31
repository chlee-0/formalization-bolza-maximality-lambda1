/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeWeakEigenTests
import Bolza.KYBall.OctagonTrialC1Admission
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Localized smooth scalar tests assemble on the compact native surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeSmoothTestPatching

open Bundle GluedCurve MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Manifold UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "H" => Reference.H1 G A
local notation "val" => Reference.value G A
local notation "D" => Reference.energy G A

/-- A cover of the closed support suffices for the smooth weak test.
All localized tests are admitted in the same full native H¹ space. -/
theorem weak_of_cover_tsupport {ι : Type*}
    (U : ι → Set Space) (hOpen : ∀ i, IsOpen (U i))
    (u : H) (F : Lp ℝ 2 μ)
    (hlocal : ∀ (i : ι) (v : H) (g : Space → ℝ), ContMDiff P IR ∞ g →
      tsupport g ⊆ U i → g =ᵐ[μ] (val v : Space → ℝ) →
      D u v = inner ℝ F (val v))
    (t : H) (g : Space → ℝ) (hg : ContMDiff P IR ∞ g)
    (hCover : tsupport g ⊆ ⋃ i, U i)
    (hValue : g =ᵐ[μ] (val t : Space → ℝ)) :
    D u t = inner ℝ F (val t) := by
  classical
  letI : CompactSpace Space := CurveAtlas.topology_model.1
  letI : T2Space Space := CurveAtlas.topology_model.2.1
  letI : IsManifold P ∞ Space := IsManifold.of_le (n := ω) (by simp)
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  obtain ⟨s, hs⟩ := (isClosed_tsupport g).isCompact.elim_finite_subcover U hOpen hCover
  have hc : tsupport g ⊆ ⋃ i : s, U i.val := by
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hs hy)
    obtain ⟨his, hyi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i, his⟩, hyi⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate P (isClosed_tsupport g)
    (fun i : s => U i.val) (fun i => hOpen i.val) hc
  let χ (i : s) : Space → ℝ := fun p => g p * ρ i p
  have hχ (i : s) : ContMDiff P IR ∞ (χ i) := hg.mul (ρ i).contMDiff
  have hSupp (i : s) : tsupport (χ i) ⊆ U i.val :=
    tsupport_mul_subset_right.trans (hρ i)
  have hχ₁ (i : s) : ContMDiff P IR 1 (χ i) := (hχ i).of_le (by simp)
  choose v hv using (fun i : s =>
    OctagonTrialC1Admission.reference_admission G.group G.disjoint
      (ThinPartIsometryAnalytic.groups_analytic G.group) G A (χ i) (hχ₁ i))
  have hSum : val (∑ i, v i) = ∑ i, val (v i) :=
    map_sum (LocalMaximalitySourceRayleigh.valueLinear G.group G.disjoint
      G.projection G.quotient G.projection_eq G.localDiffeo
      (LocalMaximalityCurveDensityRegularity.cover_isometry
        G.metric G.projection G.localDiffeo G.pullback) A) v Finset.univ
  have hEq : (∑ i, v i) = t := by
    apply Subtype.ext
    change val (∑ i, v i) = val t
    rw [hSum]
    apply Lp.ext
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => val (v i)),
      ae_all_iff.mpr hv, hValue] with p hp hVp hGp
    rw [hp, ← hGp]
    calc
      _ = ∑ i, χ i p := Finset.sum_congr rfl (fun i _ => hVp i)
      _ = g p * ∑ i : s, ρ i p := (Finset.mul_sum _ _ _).symm
      _ = g p := by
        by_cases hmem : p ∈ tsupport g
        · have hOne := ρ.sum_eq_one hmem
          rw [finsum_eq_sum_of_fintype] at hOne
          rw [hOne, mul_one]
        · rw [image_eq_zero_of_notMem_tsupport hmem, zero_mul]
  rw [← hEq, map_sum, hSum, inner_sum]
  exact Finset.sum_congr rfl (fun i _ =>
    hlocal i.val (v i) (χ i) (hχ i) (hSupp i) (Filter.EventuallyEq.symm (hv i)))

/-- A cover by open test patches suffices for global smooth tests.
All localized tests are admitted in the same full native H¹ space. -/
theorem weak_of_local_smooth_tests {ι : Type*}
    (U : ι → Set Space) (hOpen : ∀ i, IsOpen (U i))
    (hCover : (univ : Set Space) ⊆ ⋃ i, U i)
    (u : H) (F : Lp ℝ 2 μ)
    (hlocal : ∀ (i : ι) (v : H) (g : Space → ℝ), ContMDiff P IR ∞ g →
      tsupport g ⊆ U i → g =ᵐ[μ] (val v : Space → ℝ) →
      D u v = inner ℝ F (val v))
    (t : H) (g : Space → ℝ) (hg : ContMDiff P IR ∞ g)
    (hValue : g =ᵐ[μ] (val t : Space → ℝ)) :
    D u t = inner ℝ F (val t) :=
  weak_of_cover_tsupport G A U hOpen u F hlocal t g hg (subset_univ _ |>.trans hCover) hValue

/-- Local identities for supported smooth tests give the full native H¹
weak equation, including the constant test. -/
theorem weak_of_open_cover {ι : Type*}
    (U : ι → Set Space) (hOpen : ∀ i, IsOpen (U i))
    (hCover : (univ : Set Space) ⊆ ⋃ i, U i)
    (u : H) (F : Lp ℝ 2 μ)
    (hlocal : ∀ (i : ι) (v : H) (g : Space → ℝ), ContMDiff P IR ∞ g →
      tsupport g ⊆ U i → g =ᵐ[μ] (val v : Space → ℝ) →
      D u v = inner ℝ F (val v)) :
    ∀ t : H, D u t = inner ℝ F (val t) :=
  NativeWeakEigenTests.weak_of_smooth_tests G A u F
    (weak_of_local_smooth_tests G A U hOpen hCover u F hlocal)

end Bolza.KYBall.NativeSmoothTestPatching

#print axioms Bolza.KYBall.NativeSmoothTestPatching.weak_of_local_smooth_tests
#print axioms Bolza.KYBall.NativeSmoothTestPatching.weak_of_open_cover
#print axioms Bolza.KYBall.NativeSmoothTestPatching.weak_of_cover_tsupport
