/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.BolzaTriangleGeometry
import Mathlib.Tactic.NormNum

/-!
The pinned triangle presentation, with the two acute angles first. This order
also allows the doubled triangle with side 0 as the common side.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.BolzaTriangleGeometryPresentation

open scoped UpperHalfPlane MatrixGroups
open Bolza.R2EOctagonBelyiSide.Action (rotation)
open Bolza.SpectralTrace.BolzaTriangleGeometry
open Bolza.SpectralTrace.BolzaTriangleGeometryBase (edgeMotion faceMotion)
open Bolza.SpectralTrace.BolzaTriangleGeometryMirrors (polygon)
open Bolza.SpectralTrace.BolzaTriangleGeometryNormalizer (orientedGroup)
open TauCeti TauCeti.UpperHalfPlane

def presentationOfOrders {p q r : TriangleOrder} {a b c : ℕ}
    (hp : polygon.interiorAngle 0 = p.angle) (hq : polygon.interiorAngle 1 = q.angle)
    (hr : polygon.interiorAngle 2 = r.angle)
    (ha : p.order = a) (hb : q.order = b) (hc : r.order = c) :
    TriangleGroup a b c ≃* polygon.triangleGroup := by
  subst a
  subst b
  subst c
  exact ConvexPolygon.triangleGroupEquiv (P := polygon) hp hq hr

theorem presentationOfOrders_generators {p q r : TriangleOrder} {a b c : ℕ}
    (hp : polygon.interiorAngle 0 = p.angle) (hq : polygon.interiorAngle 1 = q.angle)
    (hr : polygon.interiorAngle 2 = r.angle)
    (ha : p.order = a) (hb : q.order = b) (hc : r.order = c) :
    let e := presentationOfOrders hp hq hr ha hb hc
    (e (TriangleGroup.x a b c) : PSL(2, ℝ)) = polygon.vertexReflectionComp 0 ∧
      (e (TriangleGroup.y a b c) : PSL(2, ℝ)) = polygon.vertexReflectionComp 1 ∧
      (e (TriangleGroup.z a b c) : PSL(2, ℝ)) = polygon.vertexReflectionComp 2 := by
  subst a
  subst b
  subst c
  exact ⟨ConvexPolygon.coe_triangleGroupEquiv_x hp hq hr,
    ConvexPolygon.coe_triangleGroupEquiv_y hp hq hr,
    ConvexPolygon.coe_triangleGroupEquiv_z hp hq hr⟩

theorem order_eight : orderEight.order = 8 := TriangleOrder.order_elliptic _ _
theorem order_three : orderThree.order = 3 := TriangleOrder.order_elliptic _ _
theorem order_two : orderTwo.order = 2 := TriangleOrder.order_elliptic _ _

def projectivePresentation : TriangleGroup 8 3 2 ≃* polygon.triangleGroup :=
  presentationOfOrders angle_eight angle_three angle_two order_eight order_three order_two

theorem projectivePresentation_x :
    (projectivePresentation (TriangleGroup.x 8 3 2) : PSL(2, ℝ)) =
      polygon.vertexReflectionComp 0 :=
  (presentationOfOrders_generators angle_eight angle_three angle_two order_eight order_three
    order_two).1

theorem projectivePresentation_y :
    (projectivePresentation (TriangleGroup.y 8 3 2) : PSL(2, ℝ)) =
      polygon.vertexReflectionComp 1 :=
  (presentationOfOrders_generators angle_eight angle_three angle_two order_eight order_three
    order_two).2.1

theorem projectivePresentation_z :
    (projectivePresentation (TriangleGroup.z 8 3 2) : PSL(2, ℝ)) =
      polygon.vertexReflectionComp 2 :=
  (presentationOfOrders_generators angle_eight angle_three angle_two order_eight order_three
    order_two).2.2

/-- The presentation preserves the three specified geometric generators. -/
def nativePresentation : TriangleGroup 8 3 2 ≃* orientedGroup :=
  projectivePresentation.trans
    ((polygon.triangleGroup.equivMapOfInjective nativeProjective nativeProjective_injective).trans
      (MulEquiv.subgroupCongr triangleGroup_map_eq))

theorem nativePresentation_apply (g : TriangleGroup 8 3 2) :
    (nativePresentation g : ℍ ≃ᵢ ℍ) = nativeProjective (projectivePresentation g) := by
  simp only [nativePresentation, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    Subgroup.coe_equivMapOfInjective_apply]

theorem nativePresentation_x :
    (nativePresentation (TriangleGroup.x 8 3 2) : ℍ ≃ᵢ ℍ) = R2EOctagonBelyiSide.Action.rotation⁻¹ := by
  rw [nativePresentation_apply, projectivePresentation_x, native_vertex_rotation]

theorem nativePresentation_y :
    (nativePresentation (TriangleGroup.y 8 3 2) : ℍ ≃ᵢ ℍ) = faceMotion := by
  rw [nativePresentation_apply, projectivePresentation_y, native_face_rotation]

theorem nativePresentation_z :
    (nativePresentation (TriangleGroup.z 8 3 2) : ℍ ≃ᵢ ℍ) = edgeMotion := by
  rw [nativePresentation_apply, projectivePresentation_z, native_edge_rotation]

end Bolza.SpectralTrace.BolzaTriangleGeometryPresentation
