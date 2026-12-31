/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleCirclePasting
public import Bolza.TorusSideHandleSignedSlots
import Bolza.TorusSideHandleFaceValues
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleFaceRamps

open Set Topology Convexity
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
open TorusSideHandleCirclePasting TorusSideHandleFaceValues TorusSideHandleSignedSlots
open scoped BigOperators

/-- The integer coordinate of the image of an endpoint of the edge. -/
def endpointNumber (E : EdgeDomain ≃ₜ EdgeDomain) (i : Fin 2) : ℤ := by
  classical
  exact if E (StdSimplex.single i) = StdSimplex.single 0 then 0 else 1

private theorem endpoint_coordinate (E : EdgeDomain ≃ₜ EdgeDomain) (i : Fin 2) :
    (edgeInterval (E (StdSimplex.single i)) : ℝ) = (endpointNumber E i : ℝ) := by
  classical
  obtain ⟨j, hj⟩ := edge_homeomorph_vertex E i
  have h01 : (StdSimplex.single 1 : EdgeDomain) ≠ StdSimplex.single 0 := by
    intro h
    have he := congrArg edgeInterval h
    rw [edgeInterval_single_one, edgeInterval_single_zero] at he
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (congrArg Subtype.val he)
  have h : j = 0 ∨ j = 1 := by
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases h with rfl | rfl
  · simp [endpointNumber, hj, edgeInterval_single_zero]
  · simp [endpointNumber, hj, edgeInterval_single_one, h01]

/-- Signed displacement along an attaching edge in the reference face order. -/
def attachingDirection (E : EdgeDomain ≃ₜ EdgeDomain) : ℤ :=
  endpointNumber E 1 - endpointNumber E 0

/-- An edge homeomorphism either preserves or reverses the endpoint order. -/
theorem attachingDirection_sq (E : EdgeDomain ≃ₜ EdgeDomain) : attachingDirection E ^ 2 = 1 := by
  classical
  have hcase (i : Fin 2) : endpointNumber E i = 0 ∨ endpointNumber E i = 1 := by
    unfold endpointNumber
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hne : endpointNumber E 0 ≠ endpointNumber E 1 := by
    intro h
    have hcoord := congrArg (fun k : ℤ => (k : ℝ)) h
    change (endpointNumber E 0 : ℝ) = (endpointNumber E 1 : ℝ) at hcoord
    rw [← endpoint_coordinate E 0, ← endpoint_coordinate E 1] at hcoord
    have he : (StdSimplex.single 0 : EdgeDomain) = StdSimplex.single 1 :=
      E.injective (edgeInterval.injective (Subtype.ext hcoord))
    have h01 := congrArg edgeInterval he
    rw [edgeInterval_single_zero, edgeInterval_single_one] at h01
    exact (zero_ne_one : (0 : ℝ) ≠ 1) (congrArg Subtype.val h01)
  rcases hcase 0 with h0 | h0 <;> rcases hcase 1 with h1 | h1
  · exact (hne (h0.trans h1.symm)).elim
  · norm_num [attachingDirection, h0, h1]
  · norm_num [attachingDirection, h0, h1]
  · exact (hne (h0.trans h1.symm)).elim

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b}

/-- Zero signed displacement around each reference triangle gives continuous
face maps that follow the given edge reparameterizations. -/
theorem exists_face_ramps_of_zero_sums (R : CellRealization K M) (w : Fin e → ℤ)
    (hzero : ∀ q, (∑ i : Fin 3, attachingDirection (R.edgeParameter q i) * w (M.faceEdge q i)) = 0) :
    ∃ G : Fin f → C(FaceDomain, UnitAddCircle), FaceRamps R w G := by
  have hface (q : Fin f) : ∃ G : C(FaceDomain, UnitAddCircle),
      ∀ i s, G (StdSimplex.map (sideCorner i) s) =
        edgeRamp (w (M.faceEdge q i)) (R.edgeParameter q i s) := by
    let edgeLift (i : Fin 3) : C(EdgeDomain, ℝ) :=
      ⟨fun s => (w (M.faceEdge q i) : ℝ) *
        ((edgeInterval (R.edgeParameter q i s) : ℝ) - (endpointNumber (R.edgeParameter q i) 0 : ℝ)),
        continuous_const.mul ((continuous_subtypeVal.comp
          (edgeInterval.continuous.comp (R.edgeParameter q i).continuous)).sub continuous_const)⟩
    let k (i : Fin 3) : ℤ := attachingDirection (R.edgeParameter q i) * w (M.faceEdge q i)
    have hstart (i : Fin 3) : edgeLift i (StdSimplex.single 0) = 0 := by
      dsimp only [edgeLift, ContinuousMap.coe_mk]
      rw [endpoint_coordinate, sub_self, mul_zero]
    have hend (i : Fin 3) : edgeLift i (StdSimplex.single 1) = (k i : ℝ) := by
      dsimp only [edgeLift, ContinuousMap.coe_mk, k, attachingDirection]
      rw [endpoint_coordinate, Int.cast_mul, Int.cast_sub, mul_comm]
    obtain ⟨H, hH⟩ := exists_face_lift_of_zero_sum edgeLift k hstart hend (hzero q)
    let G : C(FaceDomain, UnitAddCircle) :=
      ⟨fun x => (H x : UnitAddCircle), (AddCircle.continuous_mk' (1 : ℝ)).comp H.continuous⟩
    refine ⟨G, fun i s => ?_⟩
    let a : ℝ := (w (M.faceEdge q i) : ℝ) * (edgeInterval (R.edgeParameter q i s) : ℝ)
    let n : ℤ := cornerHeight k i - w (M.faceEdge q i) * endpointNumber (R.edgeParameter q i) 0
    change (H (StdSimplex.map (sideCorner i) s) : UnitAddCircle) = (a : UnitAddCircle)
    symm
    apply (ThinPartFermiQuotient.circle_eq_iff _ _).mpr
    refine ⟨n, ?_⟩
    rw [hH]
    dsimp only [edgeLift, ContinuousMap.coe_mk, a, n]
    simp only [Int.cast_sub, Int.cast_mul]
    ring
  classical
  choose G hG using hface
  exact ⟨G, hG⟩

/-- A face orientation can reverse the reference triangle order. Its
nonzero sign cancels from the zero-sum equation on that triangle. -/
theorem reference_face_sum_zero (R : CellRealization K M) (O : SlotOrientation M)
    (direction : Fin f → ℤ) (hnz : ∀ q, direction q ≠ 0)
    (hdir : ∀ q i, O.sign (q, i) = direction q * attachingDirection (R.edgeParameter q i))
    (w : Fin e → ℤ) (hclosed : ∀ q, faceSum O w q = 0) (q : Fin f) :
    (∑ i : Fin 3, attachingDirection (R.edgeParameter q i) * w (M.faceEdge q i)) = 0 := by
  have he : direction q * (∑ i : Fin 3, attachingDirection (R.edgeParameter q i) * w (M.faceEdge q i)) =
      faceSum O w q := by
    rw [Finset.mul_sum, faceSum]
    exact Finset.sum_congr rfl (fun i _ => by rw [hdir, mul_assoc])
  rw [hclosed] at he
  exact (mul_eq_zero.mp he).resolve_left (hnz q)

/-- A signed face cocycle realizes the circle map on the covered mesh. -/
theorem exists_circle_map_of_closed_weights [T2Space Y] (R : CellRealization K M)
    (O : SlotOrientation M) (direction : Fin f → ℤ) (hnz : ∀ q, direction q ≠ 0)
    (hdir : ∀ q i, O.sign (q, i) = direction q * attachingDirection (R.edgeParameter q i))
    (w : Fin e → ℤ) (hclosed : ∀ q, faceSum O w q = 0)
    (hcover : ∀ y : Y, ∃ q t, R.faceMap q t = y) :
    ∃ F : C(Y, UnitAddCircle), (∀ i, F (R.vertexPoint i) = 0) ∧
      ∀ a s, F (R.edgeMap a s) = edgeRamp (w a) s := by
  obtain ⟨G, hG⟩ := exists_face_ramps_of_zero_sums R w (reference_face_sum_zero R O direction hnz hdir w hclosed)
  exact exists_circle_map_of_face_values R w G hG hcover

end Bolza.TorusSideHandleFaceRamps
