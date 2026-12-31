/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.JoinCorrectorTransport
import Bolza.KYBall.EnergySymmetry
import Bolza.KYBall.TripleGram
import Bolza.AntipodalFrame

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.JoinEnergyGram

open GluedCurve MeasureTheory WPNativeBolzaEvaluation Bundle
open JoinCorrectorTransport
open scoped Manifold BigOperators ContDiff

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "H" => Reference.H1 G A
local notation "val" => Reference.value G A

/-- The native mass pairs the odd frame with an even corrector. -/
theorem orthogonal (P : Inputs.Frame G A) (x : Budgets.Triple) (i j : Fin 3) :
    Reference.mass G A (EnergyFrame.phi P i) (EnergyFrame.corrector P x j) = 0 := by
  obtain ⟨R, ch, hVal, _, hMass, hMap, _, _, _, _, _⟩ :=
    AntipodalFrame.antipodal_frame G A
  have hVal' (u : H) : (val (R u) : Space → ℝ) =ᵐ[μ] fun p => val u (ch.map p) := by
    filter_upwards [hVal u] with p hp
    simpa only [hMap p] using hp
  have hOdd : R (EnergyFrame.phi P i) = -(EnergyFrame.phi P i) := by
    simpa only [neg_one_mul, neg_one_smul, EnergyFrame.phi] using
      lift_pullback ch R hVal' (P.phi i) (P.phi i) (P.smooth i) (P.smooth i) (-1)
        (fun p => by simp only [hMap p, P.odd, neg_one_mul])
  have hEven : R (z P j) = z P j := by
    simpa only [one_smul] using lift_pullback ch R hVal' (Inputs.Z P j) (Inputs.Z P j)
      (Inputs.smooth_Z P j) (Inputs.smooth_Z P j) 1
      (fun p => by simp only [hMap p, Inputs.Z, P.odd, neg_sq, one_mul])
  have hU : R (EnergyFrame.corrector P x j) = EnergyFrame.corrector P x j := by
    change R (-(x j • z P j)) = -(x j • z P j)
    rw [map_neg, map_smul, hEven]
  have h : Reference.mass G A (R (EnergyFrame.phi P i)) (R (EnergyFrame.corrector P x j)) =
      Reference.mass G A (EnergyFrame.phi P i) (EnergyFrame.corrector P x j) :=
    hMass _ _
  rw [hOdd, hU, map_neg, LinearMap.neg_apply] at h
  linarith only [h]

theorem full_permutation (M : Fin 3 → Fin 3 → ℝ)
    (hc : ∀ i j, M i j = M (i + 2) (j + 2)) (hs : M 1 0 = M 0 1)
    (σ : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    M (σ i) (σ j) = M i j := by
  have hdiag (a : Fin 3) : M a a = M 0 0 := by
    fin_cases a
    · rfl
    · exact hc 1 1
    · exact (hc 2 2).trans (hc 1 1)
  have hoff (a b : Fin 3) (hab : a ≠ b) : M a b = M 0 1 := by
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · rfl
    · exact (hc 0 2).trans ((hc 2 1).trans hs)
    · exact hs
    · exact (hab rfl).elim
    · exact hc 1 2
    · exact (hc 2 0).trans (hc 1 2)
    · exact (hc 2 1).trans hs
    · exact (hab rfl).elim
  by_cases hij : i = j
  · subst j
    exact (hdiag (σ i)).trans (hdiag i).symm
  · exact (hoff _ _ (fun h => hij (σ.injective h))).trans (hoff i j hij).symm

private theorem contraction (P : Inputs.Frame G A) (b : Reference.Bilin G A)
    (hc : ∀ i j, b (z P i) (z P j) = b (z P (i + 2)) (z P (j + 2)))
    (hs : b (z P 1) (z P 0) = b (z P 0) (z P 1)) (x e : Budgets.Triple) :
    WeightedTrace.pair (Budgets.W e) b (EnergyFrame.corrector P x) =
      b (z P 0) (z P 0) * Budgets.h x e := by
  have hd (i : Fin 3) : Budgets.U e i i = 0 := by
    fin_cases i <;> simp [Budgets.U, Budgets.O, Matrix.smul_apply]
  have hquad : (∑ i, ∑ j, x i * Budgets.U e i j * x j) = Budgets.quad (Budgets.U e) x := by
    unfold Budgets.quad
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hh : TripleGram.height (Budgets.U e) x = Budgets.h x e :=
    congrArg (fun q : ℝ => TraceQuadSlot.sq x - q / 2) hquad
  have h := TripleGram.weighted_quadratic b (z P) (z_sum P)
    (full_permutation (fun i j => b (z P i) (z P j)) hc hs) (Budgets.U e) hd x
  rw [hh] at h
  simpa only [WeightedTrace.pair, TripleGram.weightedPairing, EnergyFrame.corrector, z,
    neg_smul, Budgets.W] using h

theorem mass_pair (P : Inputs.Frame G A) (i j : Fin 3) :
    Reference.mass G A (z P i) (z P j) = ∫ p, Inputs.Z P i p * Inputs.Z P j p ∂μ := by
  change inner ℝ (val (z P i)) (val (z P j)) = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [T3AxialBaseline.liftSmooth_ae G A (Inputs.Z P i) (Inputs.smooth_Z P i),
    T3AxialBaseline.liftSmooth_ae G A (Inputs.Z P j) (Inputs.smooth_Z P j)] with p hi hj
  change val (z P i) p = Inputs.Z P i p at hi
  change val (z P j) p = Inputs.Z P j p at hj
  rw [hi, hj]
  exact Real.inner_apply _ _

private theorem diagonal_mass (P : Inputs.Frame G A) :
    Reference.mass G A (z P 0) (z P 0) = Inputs.NZ P 0 := by
  rw [mass_pair, Inputs.NZ]
  simp only [pow_two]

/-- The zero sum and cyclic symmetry give the mass contraction. -/
theorem mass (P : Inputs.Frame G A) (x e : Budgets.Triple) :
    WeightedTrace.pair (Budgets.W e) (Reference.mass G A) (EnergyFrame.corrector P x) =
      Inputs.NZ P 0 * Budgets.h x e := by
  have hs : Reference.mass G A (z P 1) (z P 0) = Reference.mass G A (z P 0) (z P 1) := by
    change inner ℝ (val (z P 1)) (val (z P 0)) = inner ℝ (val (z P 0)) (val (z P 1))
    exact real_inner_comm _ _
  rw [contraction P _ (cyclic P).1 hs x e, diagonal_mass P]

/-- The same cyclic transport works for the reference energy. -/
theorem energy (P : Inputs.Frame G A) (x e : Budgets.Triple) :
    WeightedTrace.pair (Budgets.W e) (Reference.energy G A) (EnergyFrame.corrector P x) =
      Inputs.HZ P 0 * Budgets.h x e := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  let hi := LocalMaximalityCurveDensityRegularity.cover_isometry
    G.metric G.projection G.localDiffeo G.pullback
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo hi
    (T3NativeWPCover.surjective G)
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, ThinPartFermi.Plane) 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace 𝓘(ℝ, ThinPartFermi.Plane) p) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  have hs : Reference.energy G A (z P 1) (z P 0) = Reference.energy G A (z P 0) (z P 1) :=
    LocalMaximalitySourceRayleigh.energy_symmetric G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo hi A _ _
  exact contraction P _ (cyclic P).2 hs x e

end Bolza.KYBall.JoinEnergyGram
