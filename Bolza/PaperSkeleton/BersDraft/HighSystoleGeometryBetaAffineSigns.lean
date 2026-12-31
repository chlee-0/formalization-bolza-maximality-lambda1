/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaWallReadout
public import Bolza.PeakTraceLemmasCuffHalfPlanes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaAffineSigns

open Set Model ClosedGeodesics
open Straightening.Carriers ThinPartUniformizingAction
open HyperbolicPolygons.Lines HyperbolicPolygons.Hexagon ThinPartNativeHalfspaces
open MetricPants.LorentzLineMotion PeakTraceLemmasCuffHalfPlanes PeakTraceLemmasWallContact
open HighSystoleGeometryBetaWallReadout
open scoped UpperHalfPlane

private theorem vertical_affine_score (M : GeodesicLine) (hM : M.carrier = {z | z.re = 0}) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ z, score M z = c * z.re := by
  let u : ℍ := ⟨⟨0, 1⟩, one_pos⟩
  let v : ℍ := ⟨⟨0, 2⟩, by norm_num⟩
  have ha : score M u = 0 := (score_zero_iff M u).mpr (by rw [hM] <;> rfl)
  have hb : score M v = 0 := (score_zero_iff M v).mpr (by rw [hM] <;> rfl)
  let n := M.outward
  change 2 * n.1 * 0 + (n.2.1 - n.2.2) * (0^2 + 1^2) - (n.2.1 + n.2.2) = 0 at ha
  change 2 * n.1 * 0 + (n.2.1 - n.2.2) * (0^2 + 2^2) - (n.2.1 + n.2.2) = 0 at hb
  have h₁ : n.2.1 - n.2.2 = 0 := by linarith only [ha, hb]
  have h₂ : n.2.1 + n.2.2 = 0 := by linarith only [ha, hb]
  have hn : ∀ z, score M z = (2 * n.1) * z.re := by
    intro z
    change 2 * n.1 * z.re + (n.2.1 - n.2.2) * (z.re^2 + z.im^2) - (n.2.1 + n.2.2) = _
    rw [h₁, h₂, zero_mul, add_zero, sub_zero]
  refine ⟨2 * n.1, ?_, hn⟩
  intro he
  let w : ℍ := ⟨⟨1, 1⟩, one_pos⟩
  have hz : score M w = 0 := by rw [hn, he, zero_mul]
  have hw := (score_zero_iff M w).mp hz
  rw [hM] at hw
  exact (one_ne_zero : (1 : ℝ) ≠ 0) hw

/-- The affine score of any line carrying a given translated axis
agrees on pairs of points with its normalized strict-side test. -/
theorem affine_score_product_pos_iff {X : Surface} {g : X.group} (A : AxisData X g)
    (k : X.group) (L : GeodesicLine) (hL : L.carrier = (k : ℍ ≃ᵢ ℍ) '' carrier g)
    {u v : ℍ} (hu : u ∉ L.carrier) :
    0 < score L u * score L v ↔ 0 < wallRe A k u * wallRe A k v := by
  let e : ℍ ≃ᵢ ℍ := (nativeSL2 A.matrix).symm * (k : ℍ ≃ᵢ ℍ).symm
  let M := transportLine e L
  have hM : M.carrier = {z | z.re = 0} := by
    change (transportLine e L).carrier = _
    rw [transportLine_carrier]
    ext w
    have hw : e.symm w ∈ L.carrier ↔ w.re = 0 := by
      rw [hL, ← wallRe_zero_iff A k]
      change (e (e.symm w)).re = 0 ↔ w.re = 0
      rw [e.apply_symm_apply]
    exact ⟨fun ⟨y, hy, h⟩ => hw.mp (by rwa [← h, e.symm_apply_apply]),
      fun h => ⟨e.symm w, hw.mpr h, e.apply_symm_apply w⟩⟩
  obtain ⟨r, hr, hs⟩ := vertical_affine_score M hM
  have he : e v ∈ halfPlane M (e u) ↔ v ∈ halfPlane L u := by
    rw [← image_halfPlane e L hu, e.injective.mem_set_image]
  change 0 < score M (e u) * score M (e v) ↔ 0 < score L u * score L v at he
  rw [hs, hs] at he
  have eqn : (r * (e u).re) * (r * (e v).re) = (r * r) * ((e u).re * (e v).re) := by ring
  rw [eqn, mul_pos_iff_of_pos_left (mul_self_pos.mpr hr)] at he
  exact he.symm

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaAffineSigns
