/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.RhoLiftMode
import Bolza.SpectralTrace.RhoModeDomain
import Bolza.SpectralTrace.EigenGradient

/-! Two mutually orthogonal copies in the weak eigenspaces of the native Bolza metric.

This is the two-copy exclusion used for the rotation-sector gap. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.RhoEigenExclusion

open MeasureTheory
open R2FMetricTransport (geometry)
open SigmaLiftBase (markedComparison)
open RhoLiftBase (Intertwiner)
open RhoLiftMode (normalized norm_normalized inner_normalized_eq_zero exists_smooth_mode)
open scoped UpperHalfPlane InnerProductSpace

local notation "b" => Pi.basisFun ℝ (Fin 3)

/-- A second orthogonal copy of rho must have eigenvalue strictly above ten. -/
theorem ten_lt_of_two_rho_eigen
    (A : ThinPartAmbientL2.Cover (geometry markedComparison).group
      (geometry markedComparison).disjoint)
    (T₁ T₂ : Intertwiner markedComparison) (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0)
    (e₁ e₂ : ℝ)
    (heig₁ : ∀ i, (T₁ (b i) : Lp ℝ 2 (EigenRegularityNative.nativeVolume (geometry markedComparison))) ∈
      EigenRegularityNative.eigenspaceAt (geometry markedComparison) A e₁)
    (heig₂ : ∀ i, (T₂ (b i) : Lp ℝ 2 (EigenRegularityNative.nativeVolume (geometry markedComparison))) ∈
      EigenRegularityNative.eigenspaceAt (geometry markedComparison) A e₂)
    (horth : ∀ x y : Fin 3 → ℝ, inner ℝ (T₁ x) (T₂ y) = 0)
    (he₁ : e₁ ≤ 4) : 10 < e₂ := by
  letI := ThinPartAmbientCharts.action BolzaTriangleGeometryNormalizer.orientedGroup
  let G := geometry markedComparison
  let T : Fin 2 → Intertwiner markedComparison := ![T₁, T₂]
  let e : Fin 2 → ℝ := ![e₁, e₂]
  have hreg (j : Fin 2) (i : Fin 3) :
      EigenRegularityInterior.LocalWeakData (e j)
        (EigenRegularityCoordinates.coordinateLift
          (fun z => (T j (b i)) (G.projection z))) := by
    fin_cases j
    · exact EigenGradient.native_localWeakData G A (heig₁ i)
    · exact EigenGradient.native_localWeakData G A (heig₂ i)
  choose u hχ hs he hvu using fun j => exists_smooth_mode (T j) (e j) (hreg j)
  have hn : Orthonormal ℂ (fun j => normalized (T j)) := by
    constructor
    · intro j
      fin_cases j
      · exact norm_normalized T₁ hT₁
      · exact norm_normalized T₂ hT₂
    · intro j k hjk
      have hz := inner_normalized_eq_zero T₁ T₂ (fun i => horth (b i) (b i))
      fin_cases j <;> fin_cases k
      · exact (hjk rfl).elim
      · exact hz
      · exact (inner_eq_zero_symm.mp hz)
      · exact (hjk rfl).elim
  apply lt_of_not_ge
  intro he₂
  exact RhoModeDomain.not_two_low_modes e (fun j => normalized (T j)) u hn he₁ he₂ hχ hs he hvu

end Bolza.SpectralTrace.RhoEigenExclusion
