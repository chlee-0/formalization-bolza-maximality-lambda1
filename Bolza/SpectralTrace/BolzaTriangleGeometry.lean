/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.BolzaTriangleGeometryMirrors
public import Bolza.SpectralTrace.BolzaTriangleGeometryNormalizer
public import TauCeti.Analysis.Complex.Fuchsian.TriangleOrder.Group
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.UpperHalfPlane.Isometry

/-!
The oriented reflection group of the compact (2,3,8) chamber, acting on the
same upper half-plane as the arithmetic octagon group. The oriented
fundamental domain is the double of the reflection chamber.

Sources:
* The triangle geometry and its application to the trace bound are described below.
* Fortier Bourque, Gruda-Mediavilla, Petri and Pineault, arXiv:2312.03504v2,
  §§2.3, 3 and 4.3. The geometric side uses the orientation-preserving
  group. Its fundamental domain is the chamber together with its reflection.
* Fortier Bourque and Petri, arXiv:2111.14699v4, §7.1. The relevant equilateral
  triangle joins the octagon centre to two consecutive octagon side midpoints.
  Its barycentric chamber has orders 8, 3 and 2. The barycentric triangle of
  the octagon itself has orders 8, 8 and 2.
* TauCeti f98bd9c3c208db35fc8f57a4d28b8c152fb83008.
  TriangleOrder.Group supplies the oriented fundamental double, covolume,
  and vertex stabilizer sizes after the concrete angle and action matches.

BolzaTriangleGeometryIndex computes the index from the arithmetic side
words and the octahedral quotient.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.BolzaTriangleGeometry

open scoped UpperHalfPlane MatrixGroups
open MeasureTheory
open Bolza.R2AOctagonGenerators.MatrixBase (R)
open Bolza.R2AOctagonGenerators.MatrixRelations (project)
open Bolza.R2EOctagonBelyiSide.Action (rotation octagonGroup)
open Bolza.R2EOctagonBelyiSide.Points (center)
open Bolza.SpectralTrace.BolzaTriangleGeometryBase
open Bolza.SpectralTrace.BolzaTriangleGeometryChamber
open Bolza.SpectralTrace.BolzaTriangleGeometryMirrors
open Bolza.SpectralTrace.BolzaTriangleGeometryNormalizer
open TauCeti TauCeti.UpperHalfPlane
open ThinPartUniformizingAction (nativeSL2 nativeSL2_apply)

def nativeProjective : PSL(2, ℝ) →* (ℍ ≃ᵢ ℍ) :=
  pglEquivIsometryEquiv.toMonoidHom.comp Matrix.ProjectiveSpecialLinearGroup.toPGL

theorem nativeProjective_apply (g : PSL(2, ℝ)) (z : ℍ) :
    nativeProjective g z = g • z := by
  change pglEquivIsometryEquiv (Matrix.ProjectiveSpecialLinearGroup.toPGL g) z = _
  rw [pglEquivIsometryEquiv_apply, UpperHalfPlane.toPGL_smul]

theorem nativeProjective_injective : Function.Injective nativeProjective :=
  pglEquivIsometryEquiv.injective.comp Matrix.ProjectiveSpecialLinearGroup.toPGL_injective

theorem nativeProjective_project (A : SL(2, ℝ)) : nativeProjective (project A) = nativeSL2 A := by
  apply IsometryEquiv.ext
  intro z
  rw [nativeProjective_apply, nativeSL2_apply]
  exact UpperHalfPlane.pslMk_smul A z

theorem native_vertex_rotation :
    nativeProjective (polygon.vertexReflectionComp 0) = R2EOctagonBelyiSide.Action.rotation⁻¹ := by
  rw [vertex_rotation, map_inv, nativeProjective_project] <;> rfl

theorem native_face_rotation :
    nativeProjective (polygon.vertexReflectionComp 1) = faceMotion := by
  rw [face_rotation, nativeProjective_project] <;> rfl

theorem native_edge_rotation :
    nativeProjective (polygon.vertexReflectionComp 2) = edgeMotion := by
  rw [edge_rotation, nativeProjective_project] <;> rfl

/-- Identify TauCeti's oriented triangle group with the concrete overgroup of the octagon group. -/
theorem triangleGroup_map_eq :
    polygon.triangleGroup.map nativeProjective = orientedGroup := by
  refine le_antisymm ?_ ?_
  · rw [ConvexPolygon.triangleGroup_eq_closure_range_vertexReflectionComp, MonoidHom.map_closure,
      Subgroup.closure_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    have hA : edgeMotion ∈ orientedGroup := Subgroup.subset_closure (by simp)
    have hR : R2EOctagonBelyiSide.Action.rotation ∈ orientedGroup := Subgroup.subset_closure (by simp)
    fin_cases i
    · change nativeProjective (polygon.vertexReflectionComp 0) ∈ (orientedGroup : Set (ℍ ≃ᵢ ℍ))
      rw [native_vertex_rotation]
      exact orientedGroup.inv_mem hR
    · change nativeProjective (polygon.vertexReflectionComp 1) ∈ (orientedGroup : Set (ℍ ≃ᵢ ℍ))
      rw [native_face_rotation, faceMotion_eq]
      exact orientedGroup.mul_mem hA hR
    · change nativeProjective (polygon.vertexReflectionComp 2) ∈ (orientedGroup : Set (ℍ ≃ᵢ ℍ))
      rw [native_edge_rotation]
      exact hA
  · unfold orientedGroup
    rw [Subgroup.closure_le]
    have hm (i : Fin 3) :
        nativeProjective (polygon.vertexReflectionComp i) ∈
          polygon.triangleGroup.map nativeProjective :=
      ⟨polygon.vertexReflectionComp i, polygon.vertexReflectionComp_mem_triangleGroup i, rfl⟩
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact native_edge_rotation ▸ hm 2
    · have h := (polygon.triangleGroup.map nativeProjective).inv_mem (hm 0)
      rwa [native_vertex_rotation, inv_inv] at h

theorem octagon_le_triangleGroup_map : octagonGroup ≤ polygon.triangleGroup.map nativeProjective :=
  triangleGroup_map_eq.symm ▸ octagon_le_orientedGroup

theorem octagon_normal_in_triangleGroup_map :
    (octagonGroup.subgroupOf (polygon.triangleGroup.map nativeProjective)).Normal :=
  triangleGroup_map_eq.symm ▸ octagon_normal_in_orientedGroup

abbrev orderEight : TriangleOrder := .elliptic 8 (by norm_num)
abbrev orderThree : TriangleOrder := .elliptic 3 (by norm_num)
abbrev orderTwo : TriangleOrder := .elliptic 2 (by norm_num)

theorem angle_eight : polygon.interiorAngle 0 = orderEight.angle := by
  simpa only [CompactConvexPolygon.interiorAngle_toConvexPolygon, TriangleOrder.angle_elliptic,
    Nat.cast_ofNat] using chamber_angles.1

theorem angle_three : polygon.interiorAngle 1 = orderThree.angle := by
  simpa only [CompactConvexPolygon.interiorAngle_toConvexPolygon, TriangleOrder.angle_elliptic,
    Nat.cast_ofNat] using chamber_angles.2.1

theorem angle_two : polygon.interiorAngle 2 = orderTwo.angle := by
  simpa only [CompactConvexPolygon.interiorAngle_toConvexPolygon, TriangleOrder.angle_elliptic,
    Nat.cast_ofNat] using chamber_angles.2.2

theorem acute_eight : polygon.interiorAngle 0 < Real.pi / 2 := by
  rw [angle_eight, TriangleOrder.angle_elliptic]
  norm_num <;> linarith [Real.pi_pos]

theorem acute_three : polygon.interiorAngle 1 < Real.pi / 2 := by
  rw [angle_three, TriangleOrder.angle_elliptic]
  norm_num <;> linarith [Real.pi_pos]

def orientedFundamentalPolygon : Set ℍ := (polygon.doubleTriangle acute_eight acute_three).carrier

/-- The double across the side between the vertices of orders 8 and 3 is fundamental. -/
theorem oriented_fundamental_domain :
    IsFundamentalDomain polygon.triangleGroup orientedFundamentalPolygon :=
  ConvexPolygon.isFundamentalDomain_triangleGroup_doubleTriangle (P := polygon)
    acute_eight acute_three
    angle_eight angle_three angle_two

theorem oriented_covolume : covolume polygon.triangleGroup ℍ = ENNReal.ofReal (Real.pi / 12) := by
  rw [ConvexPolygon.covolume_triangleGroup (P := polygon) angle_eight angle_three angle_two]
  congr 1
  norm_num [TriangleOrder.reciprocal_elliptic] <;> ring

/-- The full vertex stabilizers have the orders used in the elliptic orbital integral. -/
theorem vertex_stabilizer_orders :
    Nat.card (MulAction.stabilizer polygon.triangleGroup center) = 8 ∧
      Nat.card (MulAction.stabilizer polygon.triangleGroup faceCenter) = 3 ∧
      Nat.card (MulAction.stabilizer polygon.triangleGroup edgeMidpoint) = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have hv : polygon.vertex 0 = .inl center := by
      rw [CompactConvexPolygon.vertex_toConvexPolygon] <;> rfl
    simpa only [Matrix.cons_val_zero, TriangleOrder.order_elliptic] using
      ConvexPolygon.natCard_stabilizer_triangleGroup angle_eight angle_three angle_two hv
  · have hv : polygon.vertex 1 = .inl faceCenter := by
      rw [CompactConvexPolygon.vertex_toConvexPolygon] <;> rfl
    simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.tail_cons, Matrix.head_cons,
      TriangleOrder.order_elliptic] using
      ConvexPolygon.natCard_stabilizer_triangleGroup angle_eight angle_three angle_two hv
  · have hv : polygon.vertex 2 = .inl edgeMidpoint := by
      rw [CompactConvexPolygon.vertex_toConvexPolygon] <;> rfl
    simpa only [Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.tail_cons,
      Matrix.head_cons, TriangleOrder.order_elliptic] using
      ConvexPolygon.natCard_stabilizer_triangleGroup angle_eight angle_three angle_two hv

theorem faceMotion_order : orderOf faceMotion = 3 := by
  rw [← native_face_rotation, orderOf_injective nativeProjective nativeProjective_injective]
  exact ConvexPolygon.orderOf_vertexReflectionComp_of_interiorAngle_eq (P := polygon)
    (i := 1) (m := 3) (by simpa only [TriangleOrder.angle_elliptic] using angle_three)

theorem faceMotion_fixes_faceCenter : faceMotion faceCenter = faceCenter := by
  rw [← native_face_rotation, nativeProjective_apply]
  exact face_rotation_fixes_faceCenter

/-- The order-three motion is nontrivial modulo the arithmetic deck group. -/
theorem faceMotion_notMem_octagonGroup : faceMotion ∉ octagonGroup := by
  intro hg
  have he := Bolza.R2EOctagonBelyiSide.OctagonTopology.octagon_free
    (⟨faceMotion, hg⟩ : octagonGroup) faceCenter faceMotion_fixes_faceCenter
  have hval : faceMotion = 1 := congrArg (fun g : octagonGroup => (g : ℍ ≃ᵢ ℍ)) he
  have horder := faceMotion_order
  rw [hval, orderOf_one] at horder
  norm_num at horder

end Bolza.SpectralTrace.BolzaTriangleGeometry
