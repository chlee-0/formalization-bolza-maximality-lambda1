/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPolygons.Coordinates

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPolygons.Frames
open scoped UpperHalfPlane
open Coordinates Real

/-- The Lorentz frame of an actual corner, with both choices of orientation allowed. -/
structure Frame where
  origin : ℍ
  first : Vec
  second : Vec
  first_unit : form first first = 1
  second_unit : form second second = 1
  origin_first : form (coord origin) first = 0
  origin_second : form (coord origin) second = 0
  first_second : form first second = 0

def Frame.combine (F : Frame) (a b c : ℝ) : Vec :=
  a • coord F.origin + b • F.first + c • F.second

theorem Frame.expand (F : Frame) (v : Vec) :
    v = F.combine (-form (coord F.origin) v) (form F.first v) (form F.second v) :=
  frame_expansion _ _ _ _ (form_coord_self _) F.first_unit F.second_unit
    F.origin_first F.origin_second F.first_second

theorem Frame.combinations_form (F : Frame) (a b c d e f : ℝ) :
    form (F.combine a b c) (F.combine d e f) = -a*d+b*e+c*f := by
  have h₁ := (form_comm F.first (coord F.origin)).trans F.origin_first
  have h₂ := (form_comm F.second (coord F.origin)).trans F.origin_second
  have h₃ := (form_comm F.second F.first).trans F.first_second
  simp only [Frame.combine, form_add_left, form_add_right, form_smul_left, form_smul_right,
    F.first_unit, F.second_unit, F.origin_first, F.origin_second, F.first_second,
    h₁, h₂, h₃, form_coord_self, mul_zero, mul_one, zero_add, add_zero]
  ring

def Frame.transport (F G : Frame) (v : Vec) : Vec :=
  G.combine (-form (coord F.origin) v) (form F.first v) (form F.second v)

theorem Frame.transport_form (F G : Frame) (v w : Vec) :
    form (F.transport G v) (F.transport G w) = form v w := by
  unfold Frame.transport
  conv_rhs => rw [F.expand v, F.expand w]
  rw [G.combinations_form, F.combinations_form]

theorem Frame.transport_origin (F G : Frame) :
    F.transport G (coord F.origin) = coord G.origin := by
  have h₁ := (form_comm F.first (coord F.origin)).trans F.origin_first
  have h₂ := (form_comm F.second (coord F.origin)).trans F.origin_second
  simp [Frame.transport, Frame.combine, h₁, h₂]

theorem Frame.transport_first (F G : Frame) : F.transport G F.first = G.first := by
  have h := (form_comm F.second F.first).trans F.first_second
  simp [Frame.transport, Frame.combine, F.origin_first, F.first_unit, h]

theorem Frame.transport_second (F G : Frame) : F.transport G F.second = G.second := by
  simp [Frame.transport, Frame.combine, F.origin_second, F.first_second, F.second_unit]

theorem Frame.transport_inverse (F G : Frame) (v : Vec) :
    G.transport F (F.transport G v) = v := by
  have h₀ := F.transport_form G (coord F.origin) v
  have h₁ := F.transport_form G F.first v
  have h₂ := F.transport_form G F.second v
  rw [F.transport_origin] at h₀
  rw [F.transport_first] at h₁
  rw [F.transport_second] at h₂
  change F.combine (-form (coord G.origin) (F.transport G v))
    (form G.first (F.transport G v)) (form G.second (F.transport G v)) = v
  rw [h₀, h₁, h₂]
  exact (F.expand v).symm

theorem Frame.transport_sub_smul (F G : Frame) (a b : ℝ) (u v : Vec) :
    F.transport G (a • u - b • v) = a • F.transport G u - b • F.transport G v := by
  simp only [Frame.transport, Frame.combine, form_sub_right, form_smul_right]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

theorem Frame.transport_future (F G : Frame) (z : ℍ) :
    0 < (F.transport G (coord z)).2.2 := by
  let v := F.transport G (coord z)
  have hv : form v v = -1 := (F.transport_form G _ _).trans (form_coord_self z)
  have ht : v.2.2 ≠ 0 := by
    intro he
    simp [form, he] at hv
    nlinarith only [hv, sq_nonneg v.1, sq_nonneg v.2.1]
  change 0 < v.2.2
  by_contra! h
  have hneg : 0 < (-v).2.2 := by
    change 0 < -v.2.2
    exact neg_pos.mpr (lt_of_le_of_ne h ht)
  have hu : form (-v) (-v) = -1 := by simpa using hv
  let w := point (-v) hu hneg
  have hc := form_coord G.origin w
  change form (coord G.origin) (coord (point (-v) hu hneg)) = _ at hc
  rw [coord_point, form_neg_right] at hc
  have he := F.transport_form G (coord F.origin) (coord z)
  rw [F.transport_origin, form_coord] at he
  change form (coord G.origin) v = _ at he
  linarith only [hc, he, cosh_pos (dist F.origin z), cosh_pos (dist G.origin w)]

def Frame.move (F G : Frame) (z : ℍ) : ℍ :=
  point (F.transport G (coord z)) ((F.transport_form G _ _).trans (form_coord_self z))
    (F.transport_future G z)

theorem Frame.coord_move (F G : Frame) (z : ℍ) :
    coord (F.move G z) = F.transport G (coord z) :=
  coord_point _ _ _

def Frame.isometry (F G : Frame) : ℍ ≃ᵢ ℍ where
  toEquiv := {
    toFun := F.move G
    invFun := G.move F
    left_inv := fun z => coord_injective (by
      rw [G.coord_move, F.coord_move, F.transport_inverse])
    right_inv := fun z => coord_injective (by
      rw [F.coord_move, G.coord_move, G.transport_inverse]) }
  isometry_toFun := Isometry.of_dist_eq (fun z w => by
    apply cosh_strictMonoOn.injOn dist_nonneg dist_nonneg
    have he := form_coord (F.move G z) (F.move G w)
    rw [F.coord_move, F.coord_move, F.transport_form, form_coord] at he
    linarith)

theorem Frame.coord_isometry (F G : Frame) (z : ℍ) :
    coord (F.isometry G z) = F.transport G (coord z) := F.coord_move G z

end Bolza.HyperbolicPolygons.Frames
