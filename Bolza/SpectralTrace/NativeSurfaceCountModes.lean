/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.Ac0060SpectralMultiplicityProof.Native
import Bolza.SpectralTrace.EigenGradient
import Bolza.SpectralTrace.LineExclusionModes
import Bolza.SpectralTrace.NativeSectorEquivarianceL2
import Bolza.SpectralTrace.RhoLiftPairingDensity
import Bolza.SpectralTrace.NativeSurfaceCellArea
import Bolza.SpectralTrace.SigmaModeDomainBase
import Bolza.SpectralTrace.SigmaModeRowsSpectral

/-! Transfer the first seven counted native slots to the scalar modes of the
degree-one surface test. Slot zero is the constant mode. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.SpectralTrace.NativeSurfaceCountModes

open MeasureTheory GluedCurve
open scoped UpperHalfPlane InnerProductSpace
open EigenRegularityNative (eigenspaceAt)
open EigenfunctionMultiplierDisk (upperCoordinates)
open NativeSectorEquivarianceL2 (realToComplex realToComplex_ae)
open SectorCountingBase (spectralParameter)
open SigmaModeDomainBase (DomainL2)
open ThinPartNativeDirichlet (cell)
open WPNativeBolzaEvaluation (Geometry)

private theorem inner_realToComplex {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X)
    (a b : Lp ℝ 2 μ) :
    inner ℂ (realToComplex μ a) (realToComplex μ b) = (inner ℝ a b : ℂ) := by
  calc
    _ = ∫ x, (↑(a x * b x) : ℂ) ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [realToComplex_ae μ a, realToComplex_ae μ b] with x ha hb
      rw [ha, hb, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, mul_comm]
    _ = _ := by rw [integral_complex_ofReal, RhoLiftPairingDensity.integral_mul_eq_inner]

variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "μ" => EigenRegularityNative.nativeVolume G

/-- A measure-preserving restriction of the native projection transports
orthonormal real eigenvectors to smooth complex degree-one deck modes. -/
theorem on_fundamental_domain {J : Type*} (F : Set ℍ)
    (hmp : MeasurePreserving G.projection (volume.restrict F) μ)
    (e : J → ℝ) (a : J → Lp ℝ 2 μ) (ha : Orthonormal ℝ a)
    (hae : ∀ j, a j ∈ eigenspaceAt G A (e j)) :
    letI := ThinPartAmbientCharts.action G.group
    ∃ (v : J → DomainL2 F (Fin 1)) (u : J → ℍ → Fin 1 → ℂ),
      Orthonormal ℂ v ∧
      (∀ j (γ : G.group) z, u j (γ • z) = u j z) ∧
      (∀ j i, ContDiffOn ℝ 2 (upperCoordinates (fun z => u j z i))
        UpperHalfPlane.upperHalfPlaneSet) ∧
      (∀ j i z, TauCeti.UpperHalfPlane.hyperbolicLaplacian (fun w => u j w i) z =
        (e j : ℂ) * u j z i) ∧
      ∀ j, (v j : ℍ → EuclideanSpace ℂ (Fin 1)) =ᵐ[volume.restrict F]
        fun z => WithLp.toLp 2 (u j z) := by
  letI := ThinPartAmbientCharts.action G.group
  classical
  let P : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 (volume.restrict F) :=
    Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ G.projection hmp
  let w (j : J) : Lp ℂ 2 (volume.restrict F) := realToComplex _ (P (a j))
  have hw : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]
    intro j k
    change inner ℂ (realToComplex _ (P (a j))) (realToComplex _ (P (a k))) = _
    rw [inner_realToComplex, P.inner_map_map, (orthonormal_iff_ite.mp ha) j k]
    split_ifs <;> simp
  have hLift (j : J) := EigenGradient.exists_dl3_lift G A (spectralParameter (e j)) (e j)
    (SigmaModeRowsSpectral.spectral_eq (e j)).symm (hae j)
  choose f hf hDeck hSmooth hEigen using hLift
  have hRepr (j : J) : (w j : ℍ → ℂ) =ᵐ[volume.restrict F] f j := by
    refine (realToComplex_ae _ (P (a j))).trans ?_
    have hp := Lp.coeFn_compMeasurePreserving (a j) hmp
    have hfr := (hf j).filter_mono
      (Measure.restrict_le_self.absolutelyContinuous.ae_le : ae (volume.restrict F) ≤ ae volume)
    filter_upwards [hp, hfr] with z hz h
    change ((P (a j) z : ℝ) : ℂ) = f j z
    rw [h]
    exact congrArg (fun t : ℝ => (t : ℂ)) hz
  obtain ⟨V, hV, hVrepr⟩ :=
    LineExclusionModes.exists_orthonormal_coordinates (ι := Fin 1) (volume.restrict F) w hw
  let u : J → ℍ → Fin 1 → ℂ := fun j z _ => f j z
  have hinj : Function.Injective (fun j : J => (j, (0 : Fin 1))) := fun _ _ h => congrArg Prod.fst h
  refine ⟨fun j => V (j, 0), u, hV.comp _ hinj, fun j γ z => funext fun _ => hDeck j γ z,
    fun j _ => hSmooth j, ?_, ?_⟩
  · intro j i z
    simpa only [u, SigmaModeRowsSpectral.spectral_eq] using
      hEigen j z 1 z (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1))
  · intro j
    filter_upwards [hVrepr (j, (0 : Fin 1)), hRepr j] with z hV' hw'
    rw [hV', hw']
    apply congrArg (WithLp.toLp 2)
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi, Pi.single_eq_same]

private def slot : Option (Fin 6) → ℕ
  | none => 0
  | some i => i.val + 1

private theorem slot_injective : Function.Injective slot := by
  intro i j h
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j => simp [slot] at h
  | some i =>
    cases j with
    | none => simp [slot] at h
    | some j => exact congrArg some (Fin.ext (Nat.add_right_cancel h))

open Ac0060SpectralMultiplicityProof.Native (resolvent eigenspace_eq_shift)

/-- The native counted basis gives the constant and slots one through six
on the Dirichlet cell of the same geometry. -/
theorem counted_seven_on_cell (o : ℍ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (e : ℕ → ℝ)
    (hm : Monotone e) (hzero : e 0 = 0)
    (hb : ∀ n, resolvent G A (b n) = (e n + 1)⁻¹ • b n) :
    letI := ThinPartAmbientCharts.action G.group
    ∃ (v : Option (Fin 6) → DomainL2 (cell G.group o) (Fin 1))
      (u : Option (Fin 6) → ℍ → Fin 1 → ℂ),
      Orthonormal ℂ v ∧
      (∀ j (γ : G.group) z, u j (γ • z) = u j z) ∧
      (∀ j i, ContDiffOn ℝ 2 (upperCoordinates (fun z => u j z i))
        UpperHalfPlane.upperHalfPlaneSet) ∧
      (∀ j i z, TauCeti.UpperHalfPlane.hyperbolicLaplacian (fun w => u j w i) z =
        (e (j.elim 0 fun k => k.val + 1) : ℂ) * u j z i) ∧
      ∀ j, (v j : ℍ → EuclideanSpace ℂ (Fin 1)) =ᵐ[volume.restrict (cell G.group o)]
        fun z => WithLp.toLp 2 (u j z) := by
  letI := ThinPartAmbientCharts.action G.group
  have hbEig (n : ℕ) : b n ∈ eigenspaceAt G A (e n) := by
    change b n ∈ Ac0060SpectralMultiplicityProof.Native.eigenspace G A (e n)
    have hpos : 0 ≤ e n := by
      rw [← hzero]
      exact hm (Nat.zero_le n)
    rw [eigenspace_eq_shift G A (e n) hpos, Module.End.mem_eigenspace_iff]
    exact hb n
  have h := on_fundamental_domain G A (cell G.group o) (NativeSurfaceCellArea.cell_measurePreserving G o)
    (e ∘ slot) (b ∘ slot) (b.orthonormal.comp slot slot_injective) (fun j => hbEig (slot j))
  have hslot (j : Option (Fin 6)) : slot j = j.elim 0 fun k => k.val + 1 := by
    cases j <;> rfl
  simpa only [Function.comp_apply, hslot] using h

#print axioms on_fundamental_domain
#print axioms counted_seven_on_cell

end Bolza.SpectralTrace.NativeSurfaceCountModes
