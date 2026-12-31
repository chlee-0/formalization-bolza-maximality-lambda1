/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.NativeDeckLiftOrdinary
public import Bolza.SpectralTrace.NativeDeckLiftRegularLocus
import Mathlib.Topology.SeparatedMap

/-! Uniqueness of continuous lifts that agree at an ordinary point. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.NativeDeckLiftUniqueness

open Set Topology GluedCurve
open BolzaTriangleGeometryInvariant (curveInvariant)
open NativeDeckLiftOrdinary (curveInvariant_locally_injective)
open NativeDeckLiftRegularLocus (ordinaryLocus ordinaryLocus_preconnected_dense)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)

theorem invariant_restrict_locally_injective :
    IsLocallyInjective (fun p : ordinaryLocus => curveInvariant p.val) := by
  intro p
  obtain ⟨U, hU, hp, hi⟩ := curveInvariant_locally_injective p.val p.property
  refine ⟨Subtype.val ⁻¹' U, hU.preimage continuous_subtype_val, hp, ?_⟩
  intro x hx y hy he
  exact Subtype.ext (hi hx hy he)

theorem eq_of_preserving_curveInvariant {N : Normalization}
    (B : BiholomorphicComparison (octagonQuotient N))
    {F H : Space → Space} (hF : Continuous F) (hH : Continuous H)
    (hfp : curveInvariant ∘ F = curveInvariant) (hhp : curveInvariant ∘ H = curveInvariant)
    {p : Space} (hp : p ∈ ordinaryLocus) (he : F p = H p) : F = H := by
  letI : T2Space Space := CurveTopology.hausdorff_space
  obtain ⟨hc, hd⟩ := ordinaryLocus_preconnected_dense B
  letI : PreconnectedSpace ordinaryLocus := isPreconnected_iff_preconnectedSpace.mp hc
  let f : ordinaryLocus → ordinaryLocus := fun x =>
    ⟨F x.val, by
      have hx : (curveInvariant ∘ F) x.val ∈ R2EOctagonBelyiSide.NormalizedMap.branchValuesᶜ := by
        rw [hfp]
        exact x.property
      exact hx⟩
  let h : ordinaryLocus → ordinaryLocus := fun x =>
    ⟨H x.val, by
      have hx : (curveInvariant ∘ H) x.val ∈ R2EOctagonBelyiSide.NormalizedMap.branchValuesᶜ := by
        rw [hhp]
        exact x.property
      exact hx⟩
  let I : ordinaryLocus → OnePoint ℂ := fun x => curveInvariant x.val
  have hcomp : I ∘ f = I ∘ h := by
    funext x
    exact (congrFun hfp x.val).trans (congrFun hhp x.val).symm
  have hf : Continuous f := (hF.comp continuous_subtype_val).subtype_mk _
  have hh : Continuous h := (hH.comp continuous_subtype_val).subtype_mk _
  have hEq : f = h := (T2Space.isSeparatedMap I).eq_of_comp_eq invariant_restrict_locally_injective
    hf hh hcomp ⟨p, hp⟩ (Subtype.ext he)
  funext x
  have hclosed : IsClosed {q : Space | F q = H q} := isClosed_eq hF hH
  apply hclosed.closure_subset_iff.mpr (fun q hq => ?_) (hd x)
  exact congrArg Subtype.val (congrFun hEq (⟨q, hq⟩ : ordinaryLocus))

end Bolza.SpectralTrace.NativeDeckLiftUniqueness
