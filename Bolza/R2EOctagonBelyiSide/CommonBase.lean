/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.NormalizedMap
public import Bolza.R2DCurvePeripheralMonodromy.Loops
public import Mathlib.Topology.Homotopy.Lifting

/-! The normalized ordinary covering over the exact punctured plane and base point of R2d. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.CommonBase

open Set Topology
open Bolza.R2CCyclicCoverIdentification.Base (U puncturedPlane)
open Bolza.R2DCurvePeripheralMonodromy.Loops (basePt)
open Bolza.R2EOctagonBelyiSide.Action (XOct)
open Bolza.R2EOctagonBelyiSide.NormalizedMap

theorem coe_mem_regular_iff (z : ℂ) :
    (z : OnePoint ℂ) ∈ branchValuesᶜ ↔ z ∈ puncturedPlane := by
  simp [branchValues, puncturedPlane, OnePoint.coe_eq_coe]

theorem puncturedPlane_open : IsOpen puncturedPlane :=
  (isClosed_singleton (x := (0 : ℂ))).isOpen_compl.inter
    (isClosed_singleton (x := (1 : ℂ))).isOpen_compl

def regularInclusion (z : U) : ↥(branchValuesᶜ) :=
  ⟨((z : ℂ) : OnePoint ℂ), (coe_mem_regular_iff (z : ℂ)).mpr z.property⟩

theorem regularInclusion_bijective : Function.Bijective regularInclusion := by
  constructor
  · intro x y he
    exact Subtype.ext (OnePoint.coe_injective (congrArg Subtype.val he))
  · rintro ⟨t, ht⟩
    have ht' : t ≠ OnePoint.infty := by
      rintro rfl
      exact ht (by simp [branchValues])
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp ht'
    exact ⟨⟨z, (coe_mem_regular_iff z).mp ht⟩, rfl⟩

/-- The common punctured plane in the finite chart of the one-point sphere. -/
def regularBaseHomeomorph : U ≃ₜ ↥(branchValuesᶜ) :=
  (Equiv.ofBijective regularInclusion regularInclusion_bijective).toHomeomorphOfContinuousOpen
    ((OnePoint.continuous_coe.comp IsEmbedding.subtypeVal.continuous).subtype_mk _)
    (OnePoint.isOpenMap_coe.mapsToRestrict puncturedPlane_open
      (fun z hz => (coe_mem_regular_iff z).mpr hz))

abbrev RegularOctagon (N : Normalization) := ↥(betaOct N ⁻¹' branchValuesᶜ)

def regularProjection (N : Normalization) : RegularOctagon N → U :=
  regularBaseHomeomorph.symm ∘ (branchValuesᶜ).restrictPreimage (betaOct N)

theorem regularProjection_covering (N : Normalization) : IsCoveringMap (regularProjection N) :=
  (betaOct_covering N).isCoveringMap_restrictPreimage.homeomorph_comp regularBaseHomeomorph.symm

abbrev Fiber (N : Normalization) := (regularProjection N) ⁻¹' {basePt}

/-- Octagon-side monodromy at the same base point used for the curve-side peripheral loops. -/
def monodromy (N : Normalization) : FundamentalGroup U basePt →* Equiv.Perm (Fiber N) :=
  (regularProjection_covering N).monodromyPerm basePt

end Bolza.R2EOctagonBelyiSide.CommonBase
