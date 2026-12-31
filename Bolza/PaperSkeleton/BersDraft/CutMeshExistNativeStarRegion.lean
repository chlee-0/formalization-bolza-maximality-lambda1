/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistStrictTriangleRays
import Bolza.ThinPartAngularMeasure
import Bolza.ThinPartStarTangents
import Bolza.ThinPartJunctionCorners
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistNativeStarRegion

open Set Metric Topology MeasureTheory
open ThinPartFermi (Plane)
open ThinPartNativeHalfspaces ThinPartFanTriangles ThinPartTangentFan
open ThinPartAngularFan ThinPartAngularMeasure
open CutMeshExistStrictTriangleRays ThinPartStarTangents ThinPartJunctionCorners
open scoped UpperHalfPlane

/-- The affine coordinate displacement expressed in the original tangent
coordinates at the vertex. Its differential is the inverse coordinate tangent map. -/
def tangentOffset (x u : ℍ) : Plane :=
  let a := (coordinates u).1 - (coordinates x).1
  (a, ((coordinates u).2 - (coordinates x).2 - 2 * x.re * a) / (2 * x.im))

theorem tangentOffset_ray {x u : ℍ} {t : ℝ} {v : Plane}
    (hu : coordinates u = coordinates x + t • coordinateTangent x v) :
    tangentOffset x u = t • v := by
  have h₁ := congrArg Prod.fst hu
  have h₂ := congrArg Prod.snd hu
  change (coordinates u).1 = (coordinates x).1 + t * v.1 at h₁
  change (coordinates u).2 = (coordinates x).2 + t * (2 * x.re * v.1 + 2 * x.im * v.2) at h₂
  have ha : (coordinates u).1 - (coordinates x).1 = t * v.1 := by rw [h₁]; ring
  apply Prod.ext ha
  change ((coordinates u).2 - (coordinates x).2 -
    2 * x.re * ((coordinates u).1 - (coordinates x).1)) / (2 * x.im) = t * v.2
  rw [ha, h₂]
  apply (div_eq_iff (by positivity : 2 * x.im ≠ 0)).mpr
  ring

/-- The local region is the full native chart at an interior vertex,
or the affine half-plane with the given inward normal at a cuff vertex. -/
def starRegion (x : ℍ) : Option Real.Angle → Set ℍ
  | none => univ
  | some ν => {u | 0 ≤ ν.cos * (tangentOffset x u).1 + ν.sin * (tangentOffset x u).2}

def starDirections : Option Real.Angle → Set Real.Angle
  | none => univ
  | some ν => closedBall ν (Real.pi / 2)

theorem starRegion_ray_iff (normal : Option Real.Angle) {x u : ℍ} {t : ℝ} (ht : 0 < t)
    (θ : Real.Angle) (hu : coordinates u = coordinates x + t • coordinateTangent x (circleDirection θ)) :
    u ∈ starRegion x normal ↔ θ ∈ starDirections normal := by
  cases normal with
  | none => simp [starRegion, starDirections]
  | some ν =>
    change (0 ≤ ν.cos * (tangentOffset x u).1 + ν.sin * (tangentOffset x u).2) ↔
      θ ∈ closedBall ν (Real.pi / 2)
    rw [tangentOffset_ray hu, closedBall_cos θ ν _ (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]), Real.cos_pi_div_two]
    change 0 ≤ ν.cos * (t * θ.cos) + ν.sin * (t * θ.sin) ↔ 0 ≤ (θ - ν).cos
    have he : (θ - ν).cos = θ.cos * ν.cos + θ.sin * ν.sin := by
      rw [sub_eq_add_neg, Real.Angle.cos_add, Real.Angle.cos_neg, Real.Angle.sin_neg]
      ring
    rw [he, show ν.cos * (t * θ.cos) + ν.sin * (t * θ.sin) =
      t * (θ.cos * ν.cos + θ.sin * ν.sin) by ring]
    exact mul_nonneg_iff_of_pos_left ht

/-- A geometric local cover by native triangles gives the corresponding
directional cover. The statement is independent of the number of cuffs. -/
theorem angularCones_eq_starDirections {ι : Type*} (x : ℍ) (p q : ι → ℍ)
    (normal : Option Real.Angle) {r : ℝ} (hr : 0 < r)
    (hcover : ∀ u ∈ ball x r, (∃ i, u ∈ triangle x (p i) (q i)) ↔ u ∈ starRegion x normal) :
    (⋃ i, angularCone x (p i) (q i)) = starDirections normal := by
  ext θ
  let v := circleDirection θ
  obtain ⟨δ, hδ, hnear⟩ := coordinate_ray_near x v r hr
  constructor
  · intro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    obtain ⟨ε, hε, hinside⟩ := cone_small_ray x (p i) (q i) v hi (circleDirection_ne_zero θ)
    let t := min δ ε
    have ht : 0 < t := lt_min hδ hε
    obtain ⟨u, hu, hru⟩ := hnear t ht.le (min_le_left _ _)
    obtain ⟨w, hw, hrw⟩ := hinside t ht (min_le_right _ _)
    have huw : w = u := coordinates_injective (hrw.trans hru.symm)
    have hl := (hcover u hu).mp ⟨i, huw ▸ hw⟩
    exact (starRegion_ray_iff normal ht θ hru).mp hl
  · intro h
    obtain ⟨u, hu, hru⟩ := hnear δ hδ.le le_rfl
    obtain ⟨i, hi⟩ := (hcover u hu).mpr ((starRegion_ray_iff normal hδ θ hru).mpr h)
    exact mem_iUnion.mpr ⟨i, ray_in_triangle_cone x (p i) (q i) u v δ hδ hi hru⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshExistNativeStarRegion
