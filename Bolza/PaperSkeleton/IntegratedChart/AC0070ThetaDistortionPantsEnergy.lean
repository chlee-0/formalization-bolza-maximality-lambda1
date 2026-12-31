/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionNativePants
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionNativeEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Lift the positive-radius pants reflection pairing to the native
energy criterion. Collars are unions of open halves after sewing. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPantsEnergy

open MeasureTheory Set
open PaperSkeleton.Theta (Point Triple)
open PaperSkeleton.KYGlobal.ShortestMatching (distortionTest)
open KYFiniteReplay.Order22PhysicalComparison (tests)
open HyperbolicPants.Gluing (Pants)
open HyperbolicPants.Area (pantsArea)
open ThetaFamily.Double (incl)
open ThetaFamily.DoubleDecomposition.PantsInterior (pantsCuffs)
open ThetaFamily.DoubleDecomposition.SewnSides (sewnSide incl_mem_sewnSide)
open ThetaFamily.Symmetry.PantsCongruence (seamReflection)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open ThetaFamily.OrbitSurface.ClosedDouble (closedDoubleSurface closedDoubleHomeomorph)
open AC0070ThetaDistortionSewnReflection (sewnCollar)
open AC0070ThetaDistortionNativePants (native_reflection_of_halfBand)
open AC0070ThetaDistortionShear (shearCoefficient)
open LengthMap (EnergyOn)
open ThetaChart.ProjectiveDeckCovariance (coeff)
open scoped UpperHalfPlane ENNReal

local notation "K" => thetaHexagon BolzaFN.lengths

/-- If the three half-bands in the reference pant are disjoint and
miss the cuffs, their open unions remain disjoint at any twist. -/
theorem sewnCollars_disjoint (u : Triple) {B : Fin 3 → Set (Pants K)}
    (hDisj : Pairwise fun i j => Disjoint (B i) (B j))
    (hInside : ∀ i, B i ⊆ (pantsCuffs K)ᶜ) :
    Pairwise fun i j => Disjoint (sewnCollar K u (B i)) (sewnCollar K u (B j)) := by
  have cross (i j : Fin 3) (hij : i ≠ j) (a b : Bool) :
      Disjoint (incl K u a '' B i) (incl K u b '' B j) := by
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    have hm : incl K u a x ∈ sewnSide K u b := ⟨y, hInside j hy, he⟩
    have hab := ((incl_mem_sewnSide K u a b x).mp hm).1
    subst b
    have hEq := (ThetaFamily.DoubleTopology.incl_closedEmbedding K u a).injective he
    exact disjoint_left.mp (hDisj hij) hx (hEq ▸ hy)
  intro i j hij
  unfold sewnCollar
  exact disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨cross i j hij false false, cross i j hij false true⟩,
      disjoint_union_right.mpr ⟨cross i j hij true false, cross i j hij true true⟩⟩

/-- Strict energy estimate from the two positive-radius halves in
each collar. The input lift and its literal length energy are shared
by the pants-paired density and the integral bound. -/
theorem composition_energy_lt_of_pants_pair (p : Point) (htest : distortionTest tests p < 0)
    (t u : Triple) {A F : Set ℍ}
    (hA : let Y := closedDoubleSurface BolzaFN.lengths u
      letI := ThinPartAmbientCharts.action Y.group
      IsFundamentalDomain Y.group A (volume : Measure ℍ))
    (hF : let X := closedDoubleSurface BolzaFN.lengths t
      letI := ThinPartAmbientCharts.action X.group
      IsFundamentalDomain X.group F (volume : Measure ℍ))
    {S : (closedDoubleSurface BolzaFN.lengths t).carrier →
      (closedDoubleSurface BolzaFN.lengths u).carrier} {L T : ℍ ≃ₜ ℍ}
    (hS : MeasurePreserving S (PaperSkeleton.Model.volume (closedDoubleSurface BolzaFN.lengths t))
      (PaperSkeleton.Model.volume (closedDoubleSurface BolzaFN.lengths u)))
    (hT : ∀ z, (closedDoubleSurface BolzaFN.lengths u).projection (T z) =
      S ((closedDoubleSurface BolzaFN.lengths t).projection z))
    {k : ℝ} (hk : k < 1) (hLength : EnergyOn k (tests.lengthEnergy p) L A)
    {B : Fin 3 → Set (Pants K)} (hB : ∀ i, MeasurableSet (B i))
    (hDisj : Pairwise fun i j => Disjoint (B i) (B j))
    (hInside : ∀ i, B i ⊆ (pantsCuffs K)ᶜ)
    (hR : ∀ i, seamReflection K ⁻¹' B i = B i)
    (hHalfArea : ∀ i, pantsArea K (B i) =
      ENNReal.ofReal (PaperSkeleton.WPLeaf.bolzaLength * Real.sinh (9 / 16))) :
    let Y := closedDoubleSurface BolzaFN.lengths u
    let e := closedDoubleHomeomorph BolzaFN.lengths u
    let ν := PaperSkeleton.Model.volume Y
    let C (i : Fin 3) := e ⁻¹' sewnCollar K u (B i)
    ∀ {δ ε : Y.carrier → ℝ}, Measurable δ → Measurable ε →
    (∀ᵐ x ∂ν, 0 ≤ ε x) →
    (∀ᵐ z ∂(volume : Measure ℍ).restrict A,
      CalibrationSum.distortion (coeff L) z = δ (Y.projection z)) →
    (∀ᵐ z ∂(volume : Measure ℍ).restrict F,
      CalibrationSum.distortion (coeff (T.trans L)) z = ε (Y.projection (T z))) →
    (∀ᵐ x ∂ν, x ∉ ⋃ i, C i → ε x = δ x) →
    (∀ i, ∀ᵐ x ∂ν.restrict (C i), ∀ j y, y ∈ B i → e x = incl K u j y →
      ε x + ε (e.symm (incl K u j (seamReflection K y))) ≤
        2 * (δ x + shearCoefficient p i ^ 2 / 4 * (11 / 10 * (1 + δ x) + 11 * δ x))) →
    (∫ z in F, CalibrationSum.distortion (coeff (T.trans L)) z) < 0.09 := by
  classical
  dsimp only
  intro δ ε hδ hε hε₀ hδL hεTL hOff hPair
  let Y := closedDoubleSurface BolzaFN.lengths u
  let e := closedDoubleHomeomorph BolzaFN.lengths u
  let ν := PaperSkeleton.Model.volume Y
  let C (i : Fin 3) := e ⁻¹' sewnCollar K u (B i)
  choose σ hC hMass hσ hRead using fun i =>
    native_reflection_of_halfBand BolzaFN.lengths u (hB i) (hInside i) (hR i)
  have hSep : Pairwise fun i j => Disjoint (C i) (C j) :=
    fun i j hij => (sewnCollars_disjoint u hDisj hInside hij).preimage e
  have hArea (i : Fin 3) : ν.real (C i) ≤ 3.64 := by
    have h := PaperSkeleton.MetricPants.BolzaCollarArea.reference_area_lt
      BolzaFN.length_pos.le le_rfl
    have hp : 0 ≤ PaperSkeleton.WPLeaf.bolzaLength * Real.sinh (9 / 16) :=
      mul_nonneg BolzaFN.length_pos.le (Real.sinh_nonneg_iff.mpr (by norm_num))
    rw [Measure.real_def, hMass i, hHalfArea i,
      ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp]
    linarith
  apply AC0070ThetaDistortionNativeEnergy.composition_energy_lt_of_native_pair p htest
    (closedDoubleSurface BolzaFN.lengths t) Y hA hF hS hT hk hLength
    hδ hε hε₀ hδL hεTL hC hSep hArea hσ hOff
  intro i
  filter_upwards [hPair i, ae_restrict_mem (hC i)] with x hx hxC
  have hRep : ∃ j y, y ∈ B i ∧ incl K u j y = e x := by
    change e x ∈ sewnCollar K u (B i) at hxC
    rcases hxC with ⟨y, hy, he⟩ | ⟨y, hy, he⟩
    · exact ⟨false, y, hy, he⟩
    · exact ⟨true, y, hy, he⟩
  obtain ⟨j, y, hy, he⟩ := hRep
  have hPoint : e.symm (incl K u j y) = x := by rw [he, e.symm_apply_apply]
  have hReflection := hRead i j y hy
  rw [hPoint] at hReflection
  rw [hReflection]
  exact hx j y hy he.symm

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPantsEnergy
