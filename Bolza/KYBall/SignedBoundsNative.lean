/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.BoundCertificate.Splitting
import Bolza.KYBall.BoundCertificate.SignedAssembly

/-! The raw-to-native normalization of the signed α row in the KY inputs.

The signed row uses the same frame sign and normalization throughout.
The numerical trial has `certified=false`.
Its arithmetic was checked. The reported interval for the cyclic raw α integral
divided by `m² n` is trial data. Its attachment
to the ordered native entry is the separate `hreadout` premise below. The
enclosure `htrial` uses the source center and tolerance. The positive scale
`n` reconstructs `iη₂` in zero-based indexing from `iμ₂` in the selected
frame. The positive scale `m` is common to the two weak H1 trial columns.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.SignedBoundsNative

open MeasureTheory WPNativeBolzaEvaluation
open BoundCertificate.NativeVariation BoundCertificate.Beltrami

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

/-- Dividing the two trial columns by `m` and the imaginary field by `n`
gives the `m² n` denominator of the signed α row. -/
theorem trialAlpha_eq_raw_div (f : Fin 3 → Reference.H1 G A) (m n : ℝ)
    (hm : 0 < m) (hn : 0 < n)
    (hS : ∀ᵐ p ∂BolzaSpectralInput.nativeVolume G, Inputs.S G p ≤ 2 * (0.378 : ℝ) ^ 2) :
    BoundCertificate.Splitting.trialAlpha (G := G) (A := A) (fun i => m⁻¹ • f i) =
      q1 (G := G) (A := A) (n • splittingDirection G) (f 0) (f 1) / (m ^ 2 * n) := by
  obtain ⟨B, hB, _⟩ := q1_bilinear (G := G) (A := A) (splittingDirection G) 0.378 (by norm_num)
    (splitting_measurable G).aestronglyMeasurable (splitting_cap G hS)
  have hcols : q1 (G := G) (A := A) (splittingDirection G) (m⁻¹ • f 0) (m⁻¹ • f 1) =
      (m⁻¹) ^ 2 * q1 (G := G) (A := A) (splittingDirection G) (f 0) (f 1) := by
    rw [← hB (m⁻¹ • f 0) (m⁻¹ • f 1), ← hB (f 0) (f 1)]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] <;> ring
  have hdir : q1 (G := G) (A := A) (n • splittingDirection G) (f 0) (f 1) =
      n * q1 (G := G) (A := A) (splittingDirection G) (f 0) (f 1) := by
    simpa only [q1, one_smul, mul_one] using
      (FormPullback.variation_smul (BolzaSpectralInput.nativeVolume G) n 1 1
        (splittingDirection G) (coefficient (G := G) (A := A) (f 0))
        (coefficient (G := G) (A := A) (f 1)))
  change q1 (G := G) (A := A) (splittingDirection G) (m⁻¹ • f 0) (m⁻¹ • f 1) = _
  rw [hcols, hdir]
  field_simp [hm.ne', hn.ne'] <;> ring

private theorem normalized_energy_le (u : Reference.H1 G A) (m : ℝ) (hm : 0 < m)
    (hu : Reference.energy G A u u ≤ 4 * m ^ 2) :
    Reference.energy G A (m⁻¹ • u) (m⁻¹ • u) ≤ 4 := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  calc
    _ = (m⁻¹) ^ 2 * Reference.energy G A u u := by ring
    _ ≤ (m⁻¹) ^ 2 * (4 * m ^ 2) := mul_le_mul_of_nonneg_left hu (sq_nonneg _)
    _ = 4 := by field_simp [hm.ne'] <;> ring

/-- Transfer the octagon enclosure to the exact signed splitting field.
`rawAlpha` is the raw integral of the cyclic average with its triangle
multiplicity. `hreadout` identifies it with the ordered native entry. -/
theorem splitting_of_octagon_interval (P : Inputs.Frame G A) (f : Fin 3 → Reference.H1 G A)
    (m n rawAlpha : ℝ) (hm : 0 < m) (hn : 0 < n)
    (hS : ∀ᵐ p ∂BolzaSpectralInput.nativeVolume G, Inputs.S G p ≤ 2 * (0.378 : ℝ) ^ 2)
    (henergy : ∀ i : Fin 3, Reference.energy G A (f i) (f i) ≤ 4 * m ^ 2)
    (herror : ∀ i : Fin 3,
      Reference.energy G A (column P i - m⁻¹ • f i) (column P i - m⁻¹ • f i) ≤
        (7 / 100000000 : ℝ) ^ 2)
    (hreadout : rawAlpha = q1 (G := G) (A := A) (n • splittingDirection G) (f 0) (f 1))
    (htrial : -2.0009 < rawAlpha / (m ^ 2 * n) ∧ rawAlpha / (m ^ 2 * n) < -2.0001) :
    -2.001 < Inputs.alpha P ∧ Inputs.alpha P < -2 := by
  apply BoundCertificate.Splitting.splitting_of_trial_interval P (fun i => m⁻¹ • f i) hS
    (normalized_energy_le (G := G) (A := A) (f 0) m hm (henergy 0))
    (normalized_energy_le (G := G) (A := A) (f 1) m hm (henergy 1)) (herror 0) (herror 1)
  rw [trialAlpha_eq_raw_div f m n hm hn hS, ← hreadout]
  exact htrial

/-- Transfer the original narrow enclosure through the same normalized row. -/
theorem splitting_of_octagon_enclosure (P : Inputs.Frame G A) (f : Fin 3 → Reference.H1 G A)
    (m n rawAlpha : ℝ) (hm : 0 < m) (hn : 0 < n)
    (hS : ∀ᵐ p ∂BolzaSpectralInput.nativeVolume G, Inputs.S G p ≤ 2 * (0.378 : ℝ) ^ 2)
    (henergy : ∀ i : Fin 3, Reference.energy G A (f i) (f i) ≤ 4 * m ^ 2)
    (herror : ∀ i : Fin 3,
      Reference.energy G A (column P i - m⁻¹ • f i) (column P i - m⁻¹ • f i) ≤
        (7 / 100000000 : ℝ) ^ 2)
    (hreadout : rawAlpha = q1 (G := G) (A := A) (n • splittingDirection G) (f 0) (f 1))
    (htrial : |rawAlpha / (m ^ 2 * n) - (-2.000803 : ℝ)| ≤ 1 / 1000000) :
    -2.001 < Inputs.alpha P ∧ Inputs.alpha P < -2 := by
  apply splitting_of_octagon_interval P f m n rawAlpha hm hn hS henergy herror hreadout
  have ht := abs_le.mp htrial
  constructor <;> linarith only [ht.1, ht.2]

/-- Supply the disjunction used by `CoordinateTop.lqual_of_marked_coordinates`
for one frame. The six remaining rows select one common frame sign. -/
theorem signed_of_octagon_interval (P : Inputs.Frame G A) (f : Fin 3 → Reference.H1 G A)
    (m n rawAlpha : ℝ) (hm : 0 < m) (hn : 0 < n)
    (hS : ∀ᵐ p ∂BolzaSpectralInput.nativeVolume G, Inputs.S G p ≤ 2 * (0.378 : ℝ) ^ 2)
    (henergy : ∀ i : Fin 3, Reference.energy G A (f i) (f i) ≤ 4 * m ^ 2)
    (herror : ∀ i : Fin 3,
      Reference.energy G A (column P i - m⁻¹ • f i) (column P i - m⁻¹ • f i) ≤
        (7 / 100000000 : ℝ) ^ 2)
    (hreadout : rawAlpha = q1 (G := G) (A := A) (n • splittingDirection G) (f 0) (f 1))
    (htrial : -2.0009 < rawAlpha / (m ^ 2 * n) ∧ rawAlpha / (m ^ 2 * n) < -2.0001)
    (hRows : BoundCertificate.SignedAssembly.RemainingBounds P ∨
      BoundCertificate.SignedAssembly.RemainingBounds (FrameNeg.neg P)) :
    Inputs.Bounds P ∨ Inputs.Bounds (FrameNeg.neg P) :=
  BoundCertificate.SignedAssembly.signed_of_rows P hS
    (splitting_of_octagon_interval P f m n rawAlpha hm hn hS henergy herror hreadout htrial) hRows

/-- Supply the disjunction used by `CoordinateTop.lqual_of_marked_coordinates`
for one frame. The six remaining rows select one common frame sign. -/
theorem signed_of_octagon_enclosure (P : Inputs.Frame G A) (f : Fin 3 → Reference.H1 G A)
    (m n rawAlpha : ℝ) (hm : 0 < m) (hn : 0 < n)
    (hS : ∀ᵐ p ∂BolzaSpectralInput.nativeVolume G, Inputs.S G p ≤ 2 * (0.378 : ℝ) ^ 2)
    (henergy : ∀ i : Fin 3, Reference.energy G A (f i) (f i) ≤ 4 * m ^ 2)
    (herror : ∀ i : Fin 3,
      Reference.energy G A (column P i - m⁻¹ • f i) (column P i - m⁻¹ • f i) ≤
        (7 / 100000000 : ℝ) ^ 2)
    (hreadout : rawAlpha = q1 (G := G) (A := A) (n • splittingDirection G) (f 0) (f 1))
    (htrial : |rawAlpha / (m ^ 2 * n) - (-2.000803 : ℝ)| ≤ 1 / 1000000)
    (hRows : BoundCertificate.SignedAssembly.RemainingBounds P ∨
      BoundCertificate.SignedAssembly.RemainingBounds (FrameNeg.neg P)) :
    Inputs.Bounds P ∨ Inputs.Bounds (FrameNeg.neg P) :=
  BoundCertificate.SignedAssembly.signed_of_rows P hS
    (splitting_of_octagon_enclosure P f m n rawAlpha hm hn hS henergy herror hreadout htrial) hRows

end Bolza.KYBall.SignedBoundsNative

#print axioms Bolza.KYBall.SignedBoundsNative.splitting_of_octagon_interval
#print axioms Bolza.KYBall.SignedBoundsNative.splitting_of_octagon_enclosure
#print axioms Bolza.KYBall.SignedBoundsNative.signed_of_octagon_interval
#print axioms Bolza.KYBall.SignedBoundsNative.signed_of_octagon_enclosure
