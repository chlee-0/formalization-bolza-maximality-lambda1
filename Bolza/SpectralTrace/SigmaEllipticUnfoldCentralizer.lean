/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.SigmaCapClassesElliptic
public import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.FinCases

/-! The centralizer order on the actual isometry group. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaEllipticUnfoldCentralizer

open scoped UpperHalfPlane
open BolzaTriangleGeometry (vertex_stabilizer_orders)
open BolzaTriangleGeometryMirrors (polygon)
open BolzaTriangleGeometryNormalizer (orientedGroup)
open BolzaTriangleGeometryStabilizers (native native_move)
open SigmaCapClassesElliptic
open ThinPartAmbientCharts (action)

theorem projective_stabilizer_card (i : Fin 3) :
    Nat.card (MulAction.stabilizer polygon.triangleGroup (conePoint i)) = coneOrder i := by
  fin_cases i
  · exact vertex_stabilizer_orders.1
  · exact vertex_stabilizer_orders.2.1
  · exact vertex_stabilizer_orders.2.2

/-- Transfer the full vertex stabilizer to the centralizer of the native rotation power. -/
theorem centralizer_card (i : Fin 3) (n : ℕ) (hn : 1 ≤ n) (hn' : n < coneOrder i) :
    Nat.card (Subgroup.centralizer ({coneRotation i ^ n} : Set orientedGroup)) = coneOrder i := by
  letI := action orientedGroup
  have hm (a : polygon.triangleGroup) :
      native a ∈ Subgroup.centralizer ({coneRotation i ^ n} : Set orientedGroup) ↔
        a ∈ MulAction.stabilizer polygon.triangleGroup (conePoint i) := by
    rw [Subgroup.mem_centralizer_singleton_iff, MulAction.mem_stabilizer_iff]
    change Commute (native a) (coneRotation i ^ n) ↔ _
    rw [elliptic_centralizer i n hn hn' (native a)]
    change ((native a : ℍ ≃ᵢ ℍ) (conePoint i) = conePoint i) ↔ _
    rw [native_move]
  let e : MulAction.stabilizer polygon.triangleGroup (conePoint i) ≃
      Subgroup.centralizer ({coneRotation i ^ n} : Set orientedGroup) :=
    { toFun := fun a => ⟨native a, (hm a).mpr a.property⟩
      invFun := fun b => ⟨native.symm b, (hm _).mp (by simpa only [native.apply_symm_apply] using b.property)⟩
      left_inv := fun a => Subtype.ext (native.symm_apply_apply a)
      right_inv := fun b => Subtype.ext (native.apply_symm_apply b) }
  exact (Nat.card_congr e).symm.trans (projective_stabilizer_card i)

end Bolza.SpectralTrace.SigmaEllipticUnfoldCentralizer
