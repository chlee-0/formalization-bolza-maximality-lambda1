/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.SignedAlphaCyclic
import Bolza.NativeMemberRowsH1DensityTransport

/-! Transport the signed cyclic density in KY.
The field slot specifies the two complementary trial slots as an unordered
pair. Only the three scalar products of transport signs enter the proof. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.SignedAlphaDensityTransport

open GluedCurve MeasureTheory WPNativeBolzaEvaluation
open scoped BigOperators

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "V" => Reference.H1 G A
local notation "val" => Reference.value G A
local notation "d" => BoundCertificate.NativeVariation.coefficient (G := G) (A := A)
local notation "field" => SignedAlphaCyclic.rawDirection G

/-- Read the weak covector law from the signed permutation of the H1 values
under the same change of frame. -/
theorem covectors (ch : FormPullback.Change μ) (φ : Space → Space) (R : V →ₗ[ℝ] V)
    (hVal : ∀ u, (val (R u) : Space → ℝ) =ᵐ[μ] fun p => val u (φ p))
    (hGrad : ∀ D : V →ₗ[ℝ] (Space → ℂ), (∀ u, D u =ᵐ[μ] d u) →
      ∀ u, D (R u) =ᵐ[μ] ch.covector (D u))
    (f : Fin 3 → V) (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ)
    (hTrial : ∀ i, (fun p => val (f i) (φ p)) =ᵐ[μ] fun p => s i * val (f (σ i)) p) :
    ∀ i, ch.covector (d (f i)) =ᵐ[μ] s i • d (f (σ i)) := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  obtain ⟨D, _, hD, _⟩ := T3NativeFullEnergy.admission G A
  have hR (i : Fin 3) : R (f i) = s i • f (σ i) := by
    apply Subtype.ext
    change val (R (f i)) = s i • val (f (σ i))
    apply Lp.ext
    filter_upwards [(hVal (f i)).trans (hTrial i), Lp.coeFn_smul (s i) (val (f (σ i)))]
      with p hp hsmul
    rw [hp, hsmul] <;> rfl
  intro i
  have hWeak := hGrad D hD (f i)
  rw [hR i, map_smul] at hWeak
  refine (ChangeComp.covector_congr_ae ch _ _ (hD (f i)).symm).trans (hWeak.symm.trans ?_)
  filter_upwards [hD (f (σ i))] with p hp
  exact congrArg (fun z : ℂ => s i • z) hp

private theorem complementary_pair : ∀ (σ : Equiv.Perm (Fin 3)) (k : Fin 3),
    (σ (k + 1) = σ k + 1 ∧ σ (k + 2) = σ k + 2) ∨
    (σ (k + 1) = σ k + 2 ∧ σ (k + 2) = σ k + 1) := by
  decide +kernel

private def term (n : ℝ) (f : Fin 3 → V) (k : Fin 3) (p : Space) : ℝ :=
  -8 * (field n k p * d (f (k + 1)) p * d (f (k + 2)) p).re

private theorem density_by_field (n : ℝ) (f : Fin 3 → V) (p : Space) :
    SignedAlphaCyclic.density n f p = (1 / 3) * ∑ k : Fin 3, term n f k p := by
  unfold SignedAlphaCyclic.density
  simp only [Fin.sum_univ_three]
  change (1 / 3 : ℝ) * (term n f 2 p + term n f 0 p + term n f 1 p) =
    (1 / 3 : ℝ) * (term n f 0 p + term n f 1 p + term n f 2 p)
  ring

private theorem term_transport (ch : FormPullback.Change μ) (n : ℝ) (f : Fin 3 → V)
    (σ : Equiv.Perm (Fin 3)) (s t : Fin 3 → ℝ) (k : Fin 3)
    (hSign : t k * s (k + 1) * s (k + 2) = 1)
    (hField : ch.beltrami (field n k) =ᵐ[μ] t k • field n (σ k))
    (hGrad : ∀ i, ch.covector (d (f i)) =ᵐ[μ] s i • d (f (σ i))) :
    (fun p => term n f k (ch.map p)) =ᵐ[μ] term n f (σ k) := by
  have h := (NativeMemberRowsH1DensityTransport.variation_density ch hField.symm
    (hGrad (k + 1)).symm (hGrad (k + 2)).symm).symm
  have hSignC : (t k : ℂ) * (s (k + 1) : ℂ) * (s (k + 2) : ℂ) = 1 := by exact_mod_cast hSign
  filter_upwards [h] with p hp
  change term n f k (ch.map p) = _ at hp
  rw [hp]
  simp only [Pi.smul_apply, Complex.real_smul, term]
  have hProd (x y z : ℂ) :
      ((t k : ℂ) * x) * ((s (k + 1) : ℂ) * y) * ((s (k + 2) : ℂ) * z) = x * y * z := by
    calc
      _ = ((t k : ℂ) * (s (k + 1) : ℂ) * (s (k + 2) : ℂ)) * (x * y * z) := by ring
      _ = _ := by rw [hSignC, one_mul]
  rw [hProd]
  rcases complementary_pair σ k with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]
    exact congrArg (fun z : ℂ => -8 * z.re) (mul_right_comm _ _ _)

/-- All signs cancel in the cyclic sum, including a conjugation sign if
the frame change is antiholomorphic. -/
theorem density_invariant (ch : FormPullback.Change μ) (n : ℝ) (f : Fin 3 → V)
    (σ : Equiv.Perm (Fin 3)) (s t : Fin 3 → ℝ)
    (hSign : ∀ k, t k * s (k + 1) * s (k + 2) = 1)
    (hField : ∀ k, ch.beltrami (field n k) =ᵐ[μ] t k • field n (σ k))
    (hGrad : ∀ i, ch.covector (d (f i)) =ᵐ[μ] s i • d (f (σ i))) :
    (fun p => SignedAlphaCyclic.density n f (ch.map p)) =ᵐ[μ] SignedAlphaCyclic.density n f := by
  have hAll : ∀ᵐ p ∂μ, ∀ k, term n f k (ch.map p) = term n f (σ k) p :=
    ae_all_iff.mpr (fun k => term_transport ch n f σ s t k (hSign k) (hField k) hGrad)
  filter_upwards [hAll] with p hp
  rw [density_by_field, density_by_field]
  refine congrArg (fun z : ℝ => (1 / 3) * z) ?_
  exact (Finset.sum_congr rfl (fun k _ => hp k)).trans (Equiv.sum_comp σ (fun k => term n f k p))

end Bolza.KYBall.SignedAlphaDensityTransport
