/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import TauCeti.Analysis.Complex.Conformal.PrimeEnd.Crosscut.Decomposition
public import TauCeti.Analysis.Normed.Module.FilledHull
public import TauCeti.Topology.Path.Basic
import Mathlib.Topology.Connected.Clopen

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain

open Set TauCeti Bornology

/-- The open bounded domain enclosed by a Jordan curve. -/
def inside (J : Set ℂ) : Set ℂ := filledHull J \ J

theorem inside_open {J : Set ℂ} (hJ : IsJordanCurve J) : IsOpen (inside J) :=
  hJ.isClosed.isOpen_filledHull_sdiff

theorem inside_bounded {J : Set ℂ} (hJ : IsJordanCurve J) : IsBounded (inside J) :=
  (isBounded_filledHull.mpr hJ.isCompact.isBounded).subset sdiff_subset

/-- A connected subset of the union of disjoint open sets stays on one side. -/
theorem subset_one_side {H U V : Set ℂ} (hH : IsConnected H)
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V) (hsub : H ⊆ U ∪ V) :
    H ⊆ U ∨ H ⊆ V := by
  exact isPreconnected_iff_subset_of_disjoint.mp hH.isPreconnected U V hU hV hsub (by
    rw [hdisj.inter_eq, inter_empty])

/-- The two sides of a split are the components at their respective points. -/
theorem component_of_split {U V W : Set ℂ} {z : ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hc : IsConnected U)
    (hd : Disjoint U V) (hu : U ∪ V = W) (hz : z ∈ U) :
    connectedComponentIn W z = U := by
  have hzW : z ∈ W := hu ▸ Or.inl hz
  refine Subset.antisymm ?_ (hc.isPreconnected.subset_connectedComponentIn hz
    (hu ▸ subset_union_left))
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hU hV hd
    ((connectedComponentIn_subset W z).trans hu.symm.subset)
    ⟨z, mem_connectedComponentIn hzW, hz⟩

end Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain
