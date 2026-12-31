/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesBridgeFrontier
public import Bolza.G4TorusSidesCollarSide
public import Bolza.HyperellipticQuotientG9SeparatorSingleCylinder
import Mathlib.Topology.Separation.Regular

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesBridgeCollars

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder (Radial)
open G4TorusSidesAnnulusBank G4TorusSidesCollarSide G4TorusSidesBridgeFrontier

private def flipInterval : unitInterval ≃ₜ unitInterval where
  toFun := unitInterval.symm
  invFun := unitInterval.symm
  left_inv := unitInterval.symm_symm
  right_inv := unitInterval.symm_symm
  continuous_toFun := unitInterval.continuous_symm
  continuous_invFun := unitInterval.continuous_symm

private theorem restrict_frontier {Y : Type*} [TopologicalSpace Y]
    {A S T U V : Set Y} (hA : frontier A = S ∪ T)
    (hT : T ⊆ V) (hd : Disjoint U V) : frontier A ∩ U ⊆ S := by
  rintro _ ⟨hf, hu⟩
  rw [hA] at hf
  exact hf.resolve_right (fun ht => disjoint_left.mp hd hu (hT ht))

/-- A bridge from an embedded trace with an open bicollar to a geodesic
has disjoint exterior half collars on the actual surface. The geodesic
bicollar comes from the checked Fermi cylinder. -/
theorem exists_bridge_half_collars {X : Surface} {A : Set X.carrier}
    (E : unitInterval × UnitAddCircle ≃ₜ A) (ξ : SimpleGeodesic X)
    {F : Radial × UnitAddCircle → X.carrier} (hF : IsOpenEmbedding F)
    (hF₀ : collarCore F = level E 0) (hE₁ : level E 1 = range ξ.path) :
    ∃ (L R : Set X.carrier) (C : unitInterval × UnitAddCircle ≃ₜ L)
      (D : unitInterval × UnitAddCircle ≃ₜ R),
      L ∩ A = level E 0 ∧ A ∩ R = level E 1 ∧
      level C 1 = level E 0 ∧ level D 0 = level E 1 ∧ Disjoint L R := by
  obtain ⟨G, hG, hGξ⟩ :=
    HyperellipticQuotientG9SeparatorSingleCylinder.exists_single_cuff_cylinder ξ
  have hG₁ : collarCore G = level E 1 := hGξ.trans hE₁.symm
  obtain ⟨U, V, hU, hV, h₀U, h₁V, hUV⟩ :=
    normal_separation (bridge_level_compact E 0).isClosed (bridge_level_compact E 1).isClosed
      (disjoint_bridge_ends E)
  have hfront := bridge_frontier E
  have hA := bridge_closed E
  have hfrontU : frontier A ∩ U ⊆ collarCore F := by
    rw [hF₀]
    exact restrict_frontier hfront h₁V hUV
  have hfrontV : frontier A ∩ V ⊆ collarCore G := by
    rw [hG₁]
    exact restrict_frontier (hfront.trans (union_comm _ _)) h₀U hUV.symm
  have hFf : collarCore F ⊆ frontier A := by rw [hF₀, hfront]; exact subset_union_left
  have hGf : collarCore G ⊆ frontier A := by rw [hG₁, hfront]; exact subset_union_right
  obtain ⟨L, C, hLU, hLA, hC⟩ :=
    exists_exterior_half hF hA hU (hF₀.subset.trans h₀U) hFf hfrontU
  obtain ⟨R, D, hRV, hRA, hD⟩ :=
    exists_exterior_half hG hA hV (hG₁.subset.trans h₁V) hGf hfrontV
  let C' := (flipInterval.prodCongr (Homeomorph.refl UnitAddCircle)).trans C
  refine ⟨L, R, C', D, hLA.trans hF₀, (inter_comm A R).trans (hRA.trans hG₁),
    ?_, hD.trans hG₁, hUV.mono hLU hRV⟩
  have hflip : level C' 1 = level C 0 := by
    change range (fun θ : UnitAddCircle => (C (unitInterval.symm 1, θ)).val) = level C 0
    simp only [unitInterval.symm_one, level]
  exact hflip.trans (hC.trans hF₀)

end Bolza.G4TorusSidesBridgeCollars
