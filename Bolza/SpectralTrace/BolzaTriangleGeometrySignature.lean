/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.BolzaTriangleGeometry
import Mathlib.Tactic.FinCases

/-!
The ordered vertices represent the three elliptic orbits. The right angle
is at vertex 2, so TauCeti doubles the chamber across the acute side 0.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.BolzaTriangleGeometrySignature

open scoped UpperHalfPlane MatrixGroups Pointwise
open Bolza.SpectralTrace.BolzaTriangleGeometry
open Bolza.SpectralTrace.BolzaTriangleGeometryChamber (chamber)
open Bolza.SpectralTrace.BolzaTriangleGeometryMirrors (polygon)
open TauCeti.UpperHalfPlane

private theorem rotate_eq_zero_of_acute (k : Fin 3)
    (h₀ : (polygon.rotate k).interiorAngle 0 < Real.pi / 2)
    (h₁ : (polygon.rotate k).interiorAngle 1 < Real.pi / 2) : k = 0 := by
  have h₂ : polygon.interiorAngle 2 = Real.pi / 2 := by
    simpa only [CompactConvexPolygon.interiorAngle_toConvexPolygon] using BolzaTriangleGeometryChamber.chamber_angles.2.2
  fin_cases k
  · rfl
  · have h : (1 : Fin 3) + 1 = 2 := rfl
    change (polygon.rotate 1).interiorAngle 1 < Real.pi / 2 at h₁
    rw [ConvexPolygon.interiorAngle_rotate, h, h₂] at h₁
    exact (lt_irrefl _ h₁).elim
  · change (polygon.rotate 2).interiorAngle 0 < Real.pi / 2 at h₀
    rw [ConvexPolygon.interiorAngle_rotate, zero_add, h₂] at h₀
    exact (lt_irrefl _ h₀).elim

theorem double_tessellation :
    (LocallyFinite fun g : polygon.triangleGroup =>
      (g : PSL(2, ℝ)) • (polygon.doubleTriangle acute_eight acute_three).carrier) ∧
    ∀ g : polygon.triangleGroup, g ≠ 1 →
      Disjoint ((g : PSL(2, ℝ)) • interior (polygon.doubleTriangle acute_eight acute_three).carrier)
        (interior (polygon.doubleTriangle acute_eight acute_three).carrier) := by
  obtain ⟨k, h₀, h₁, hlf, hdisj⟩ :=
    ConvexPolygon.exists_rotate_locallyFinite_and_disjoint_doubleTriangle (P := polygon)
      angle_eight angle_three angle_two
  have hk := rotate_eq_zero_of_acute k h₀ h₁
  subst k
  revert h₀ h₁ hlf hdisj
  rw [ConvexPolygon.rotate_zero]
  exact fun _ _ hlf hdisj => ⟨hlf, hdisj⟩

theorem orientedFundamentalPolygon_eq_union :
    orientedFundamentalPolygon =
      polygon.carrier ∪ geodesicReflection (polygon.sideGeodesic 0) '' polygon.carrier :=
  ConvexPolygon.carrier_doubleTriangle (P := polygon) (h₀ := acute_eight) (h₁ := acute_three)

theorem double_covers :
    ⋃ g : polygon.triangleGroup,
      (g : PSL(2, ℝ)) • (polygon.doubleTriangle acute_eight acute_three).carrier = Set.univ :=
  (polygon.doubleTriangleSidePairing acute_eight acute_three).iUnion_smul_carrier_eq_univ
    (ConvexPolygon.doubleTriangleSidePairing_map_mem_triangleGroup (P := polygon))
    double_tessellation.1

theorem vertex_finite (i : Fin 3) : (polygon.vertex i).isLeft := by
  rw [CompactConvexPolygon.vertex_toConvexPolygon] <;> rfl

def finiteVertexIndex : Fin 3 ≃ {i : Fin 3 // (polygon.vertex i).isLeft} where
  toFun i := ⟨i, vertex_finite i⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

/-- The geometric vertices exhaust the elliptic orbits and are distinct in the quotient. -/
def ellipticOrbits : Fin 3 ≃ polygon.triangleGroup.ellipticOrbits :=
  finiteVertexIndex.trans
    (ConvexPolygon.doubleTriangleEllipticOrbitEquiv
      (ConvexPolygon.doubleTriangleSidePairing_map_mem_triangleGroup (P := polygon))
      double_covers double_tessellation.2)

theorem ellipticOrbits_apply (i : Fin 3) :
    (ellipticOrbits i : MulAction.orbitRel.Quotient polygon.triangleGroup ℍ) =
      Quotient.mk'' (chamber.vertex i) := by
  change (ConvexPolygon.doubleTriangleEllipticOrbitEquiv
    (ConvexPolygon.doubleTriangleSidePairing_map_mem_triangleGroup (P := polygon))
    double_covers double_tessellation.2 ⟨i, vertex_finite i⟩ :
      MulAction.orbitRel.Quotient polygon.triangleGroup ℍ) = _
  rw [ConvexPolygon.coe_doubleTriangleEllipticOrbitEquiv_apply] <;>
    first
    | rfl
    | exact congrArg Quotient.mk''
        ((Sum.getLeft_eq_iff _).2 (CompactConvexPolygon.vertex_toConvexPolygon (P := chamber) i))
    | (congr 1; simp only [CompactConvexPolygon.vertex_toConvexPolygon, Sum.getLeft_inl])

end Bolza.SpectralTrace.BolzaTriangleGeometrySignature
