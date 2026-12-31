/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleSlotOrientation
public import Bolza.CutMeshPlanarNormalEndpoint
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutDirectedEndpoints

open Set Topology Convexity
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval (edge_homeomorph_vertex)
open CutMeshPlanarNormalEndpoint (realized_vertex_injective)
open TorusSideHandleFaceRamps TorusSideHandleSlotOrientation

/-- The endpoint label actually reached by an attaching homeomorphism. -/
def endpointIndex (E : EdgeDomain ≃ₜ EdgeDomain) (i : Fin 2) : Fin 2 :=
  (edge_homeomorph_vertex E i).choose

theorem endpointIndex_image (E : EdgeDomain ≃ₜ EdgeDomain) (i : Fin 2) :
    E (StdSimplex.single i) = StdSimplex.single (endpointIndex E i) :=
  (edge_homeomorph_vertex E i).choose_spec

private theorem endpointIndex_ne (E : EdgeDomain ≃ₜ EdgeDomain) :
    endpointIndex E 0 ≠ endpointIndex E 1 := by
  intro h
  have hh : E (StdSimplex.single (0 : Fin 2)) = E (StdSimplex.single (1 : Fin 2)) := by
    rw [endpointIndex_image, endpointIndex_image, h]
  exact zero_ne_one (StdSimplex.single_injective (E.injective hh))

private theorem endpointNumber_eq (E : EdgeDomain ≃ₜ EdgeDomain) (i : Fin 2) :
    endpointNumber E i = ((endpointIndex E i).val : ℤ) := by
  classical
  have h := endpointIndex_image E i
  unfold endpointNumber
  rw [h]
  have hcase (a : Fin 2) :
      (if (StdSimplex.single a : EdgeDomain) = StdSimplex.single 0 then (0 : ℤ) else 1) =
        (a.val : ℤ) := by
    fin_cases a
    · simp
    · have hne : (StdSimplex.single (1 : Fin 2) : EdgeDomain) ≠ StdSimplex.single 0 :=
        fun he => one_ne_zero (StdSimplex.single_injective he)
      simp [hne]
  exact hcase _

def startEndpoint (sense : ℤ) (E : EdgeDomain ≃ₜ EdgeDomain) : Fin 2 :=
  endpointIndex E (if sense = 1 then 0 else 1)

def endEndpoint (sense : ℤ) (E : EdgeDomain ≃ₜ EdgeDomain) : Fin 2 :=
  endpointIndex E (if sense = 1 then 1 else 0)

private theorem endpoints_ne (sense : ℤ) (E : EdgeDomain ≃ₜ EdgeDomain) :
    startEndpoint sense E ≠ endEndpoint sense E := by
  by_cases h : sense = 1
  · simpa only [startEndpoint, endEndpoint, if_pos h] using endpointIndex_ne E
  · simpa only [startEndpoint, endEndpoint, if_neg h] using (endpointIndex_ne E).symm

private theorem endpoint_difference (sense : ℤ) (hs : sense ^ 2 = 1) (E : EdgeDomain ≃ₜ EdgeDomain) :
    ((endEndpoint sense E).val : ℤ) - ((startEndpoint sense E).val : ℤ) =
      sense * attachingDirection E := by
  rcases sq_eq_one_iff.mp hs with rfl | rfl
  · simp [startEndpoint, endEndpoint, attachingDirection, endpointNumber_eq]
  · have hn : (-1 : ℤ) ≠ 1 := by omega
    simp only [startEndpoint, endEndpoint, if_neg hn, attachingDirection, endpointNumber_eq,
      neg_mul, one_mul]
    omega

/-- Opposite attaching signs interchange the endpoint labels even for an
edge whose two vertices have the same mesh label. -/
theorem endpoints_of_opposite (s t : ℤ) (hs : s ^ 2 = 1) (ht : t ^ 2 = 1)
    (E G : EdgeDomain ≃ₜ EdgeDomain) (h : s * attachingDirection E + t * attachingDirection G = 0) :
    startEndpoint t G = endEndpoint s E := by
  have hE := endpoint_difference s hs E
  have hG := endpoint_difference t ht G
  have hn := endpoints_ne s E
  have hne : (startEndpoint s E).val ≠ (endEndpoint s E).val :=
    fun he => hn (Fin.ext he)
  have h₁ := (startEndpoint s E).isLt
  have h₂ := (endEndpoint s E).isLt
  have h₃ := (startEndpoint t G).isLt
  have h₄ := (endEndpoint t G).isLt
  exact Fin.ext (by omega)

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b}

/-- On each triangle side the recorded endpoint parameter gives the
corresponding corner of the actual edge. -/
theorem corner_eq_edgeCorner (R : CellRealization K M) (q : Fin f) (i : Fin 3) (j : Fin 2) :
    M.corner q (sideCorner i j) =
      R.edgeCorner (M.faceEdge q i) (endpointIndex (R.edgeParameter q i) j) := by
  apply realized_vertex_injective R
  have h := R.faceSide q i (StdSimplex.single j)
  rw [StdSimplex.map_single, R.faceVertex, endpointIndex_image, R.edgeVertex] at h
  exact h

end Bolza.TorusTwoHoledCutDirectedEndpoints
