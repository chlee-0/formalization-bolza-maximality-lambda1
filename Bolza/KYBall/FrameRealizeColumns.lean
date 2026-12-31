/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.MarkedFrameTypes
import Bolza.SpectralTrace.FirstEigenspace.SectorRows

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.FrameRealizeColumns

open GluedCurve MeasureTheory SpectralTrace MarkedFrameTypes
open BolzaTriangleGeometryDeckAction (curveDeckAction centralTurn_acts_as_hyperelliptic)
open BolzaTriangleGeometryQuotient (centralTurn)
open BolzaTriangleGeometryIndex (reduceDeck reduceDeck_centralTurn)
open NativeOctahedralRowsRepresentation (rho)
open NativeSectorEquivarianceL2 (inversePullback_inv_ae)
open scoped ENNReal

abbrev Cover := ThinPartAmbientL2.Cover markedGeometry.group markedGeometry.disjoint
abbrev Volume := BolzaSpectralInput.nativeVolume markedGeometry
abbrev ColumnSpace := Lp ℝ 2 Volume
abbrev column (T : Intertwiner) (i : Fin 3) : ColumnSpace :=
  T (Pi.basisFun ℝ (Fin 3) i)

/-- The scalar readout of the cited coordinate-type assertion for the actual first eigenspace. -/
def AntipodalOddOnFirst (A : Cover) : Prop :=
  ∀ v : ColumnSpace, v ∈ BolzaSpectralInput.eigenspace markedGeometry A →
    (fun p : Space => v (Antipodal.antipodal p)) =ᵐ[Volume] fun p => -v p

theorem column_mem (A : Cover) (T : Intertwiner) (h : SpansFirst A T) (i : Fin 3) :
    column T i ∈ BolzaSpectralInput.eigenspace markedGeometry A := by
  rw [← h]
  exact Submodule.subset_span ⟨i, rfl⟩

/-- The orientation-preserving intertwiner fixes the hyperelliptic deck map. -/
theorem hyperelliptic_even_ae (T : Intertwiner) (i : Fin 3) :
    (fun p : Space => column T i (GlobalReciprocal.hyperelliptic p)) =ᵐ[Volume] column T i := by
  let B := SigmaLiftBase.markedComparison
  have ht := DFunLike.congr_fun (T.isIntertwining' centralTurn⁻¹) (Pi.basisFun ℝ (Fin 3) i)
  change T (rho B (reduceDeck centralTurn⁻¹) (Pi.basisFun ℝ (Fin 3) i)) =
    FirstEigenspace.Deck.pullback B centralTurn⁻¹ (column T i) at ht
  rw [map_inv, reduceDeck_centralTurn, inv_one, map_one, Module.End.one_apply] at ht
  have he := inversePullback_inv_ae Volume (curveDeckAction B)
    (NativeDeckLiftVolume.deck_measurePreserving B) centralTurn (column T i)
  change (FirstEigenspace.Deck.pullback B centralTurn⁻¹ (column T i) : Space → ℝ) =ᵐ[Volume]
    fun p => column T i (curveDeckAction B centralTurn p) at he
  rw [← ht] at he
  exact he.symm.mono fun p hp => by
    simpa only [centralTurn_acts_as_hyperelliptic] using hp

end Bolza.KYBall.FrameRealizeColumns
