/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.MidpointGeometry
public import Bolza.R2EOctagonBelyiSide.RotationDistance
public import Bolza.R2EOctagonBelyiSide.Vertex
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The vertex rotation displaces each point inside the center–vertex radius
by strictly less than the systole. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.VertexDisplacement

open scoped UpperHalfPlane MatrixGroups
open Bolza.R2AOctagonGenerators.MatrixBase (R H theta u)
open Bolza.R2EOctagonBelyiSide.Action (r h triangleGroup halfTurn)
open Bolza.R2EOctagonBelyiSide.Points (center rotation_center vertical one_lt_u)
open Bolza.R2EOctagonBelyiSide.CompactBisectors (vertical_im vertical_re u_pos)
open Bolza.R2EOctagonBelyiSide.MidpointGeometry (halfTurn_center systole_eq_twice_midpoint)
open Bolza.R2EOctagonBelyiSide.RotationDistance (rotation_displacement_lt)
open Bolza.R2EOctagonBelyiSide.Vertex (vertex vertex_conjugacy)
open ThinPartUniformizingAction (nativeSL2 nativeSL2_apply)
open WPNativeBolzaEvaluation (systole)

local notation "matrixRotation" => Bolza.R2AOctagonGenerators.MatrixBase.rotation

private theorem center_dist_vertical {t : ℝ} (ht : 0 < t) (h1 : 1 ≤ t) :
    dist center (vertical t ht) = Real.log t := by
  have hre : center.re = (vertical t ht).re := UpperHalfPlane.I_re.trans (vertical_re t ht).symm
  rw [UpperHalfPlane.dist_of_re_eq hre, UpperHalfPlane.I_im, vertical_im, Real.log_one,
    Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (Real.log_nonneg h1)]

theorem center_product_displacement : dist center ((↑(r * h) : ℍ ≃ᵢ ℍ) center) = systole := by
  have hR (z : ℍ) : dist center ((r : ℍ ≃ᵢ ℍ) z) = dist center z := by
    have hh := (r : ℍ ≃ᵢ ℍ).dist_eq center z
    have hr : (r : ℍ ≃ᵢ ℍ) center = center := rotation_center
    rwa [hr] at hh
  change dist center ((r : ℍ ≃ᵢ ℍ) (halfTurn center)) = systole
  have hu2 : 1 ≤ u ^ 2 := by
    simpa only [one_pow] using (sq_le_sq₀ zero_le_one u_pos.le).mpr one_lt_u.le
  have huM : dist center Points.midpoint = Real.log u := center_dist_vertical _ one_lt_u.le
  rw [hR, halfTurn_center, center_dist_vertical _ hu2, Real.log_pow,
    systole_eq_twice_midpoint, huM] <;> norm_num

private theorem vertex_chart_commutes (z : ℍ) :
    nativeSL2 (matrixRotation (-theta)) ((nativeSL2 vertex.toSL2R)⁻¹ z) =
      (nativeSL2 vertex.toSL2R)⁻¹ ((↑(r * h) : ℍ ≃ᵢ ℍ) z) := by
  let F := nativeSL2 vertex.toSL2R
  let T := nativeSL2 (matrixRotation (-theta))
  let K : ℍ ≃ᵢ ℍ := (↑(r * h) : ℍ ≃ᵢ ℍ)
  have hmul : K * F = F * T := by
    change (nativeSL2 R * nativeSL2 H) * nativeSL2 vertex.toSL2R =
      nativeSL2 vertex.toSL2R * nativeSL2 (matrixRotation (-theta))
    simpa only [map_mul] using congrArg nativeSL2 vertex_conjugacy
  have he := congrArg (fun f : ℍ ≃ᵢ ℍ => f (F⁻¹ z)) hmul
  change (K * F) (F⁻¹ z) = (F * T) (F⁻¹ z) at he
  rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, IsometryEquiv.apply_inv_self] at he
  change T (F⁻¹ z) = F⁻¹ (K z)
  rw [he, IsometryEquiv.inv_apply_self]

theorem vertex_displacement_lt {z w : ℍ} (hd : dist z vertex < dist w vertex) :
    dist z ((↑(r * h) : ℍ ≃ᵢ ℍ) z) < dist w ((↑(r * h) : ℍ ≃ᵢ ℍ) w) := by
  let F := nativeSL2 vertex.toSL2R
  have hV : F center = vertex := by
    change nativeSL2 vertex.toSL2R center = vertex
    rw [nativeSL2_apply, UpperHalfPlane.toSL2R_smul_I]
  have hrad (v : ℍ) : dist (F⁻¹ v) center = dist v vertex := by
    simpa only [hV, IsometryEquiv.apply_inv_self] using (F.dist_eq (F⁻¹ v) center).symm
  have hsin : Real.sin (-theta) ≠ 0 := by
    rw [Real.sin_neg, neg_ne_zero]
    exact (Real.sin_pos_of_pos_of_lt_pi (by unfold theta; linarith [Real.pi_pos])
      (by unfold theta; linarith [Real.pi_pos])).ne'
  have hlt := rotation_displacement_lt (-theta) hsin
    (show dist (F⁻¹ z) center < dist (F⁻¹ w) center by rwa [hrad, hrad])
  have hd' (v : ℍ) : dist (F⁻¹ v) (nativeSL2 (matrixRotation (-theta)) (F⁻¹ v)) =
      dist v ((↑(r * h) : ℍ ≃ᵢ ℍ) v) := by
    change dist ((nativeSL2 vertex.toSL2R)⁻¹ v)
      (nativeSL2 (matrixRotation (-theta)) ((nativeSL2 vertex.toSL2R)⁻¹ v)) = _
    rw [vertex_chart_commutes, ((nativeSL2 vertex.toSL2R)⁻¹).dist_eq]
  rwa [hd', hd'] at hlt

end Bolza.R2EOctagonBelyiSide.VertexDisplacement
