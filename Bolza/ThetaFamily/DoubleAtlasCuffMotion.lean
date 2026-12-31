/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.ReflectionProducts

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleAtlasCuffMotion

open scoped UpperHalfPlane MatrixGroups
open Set
open HyperbolicPolygons.Coordinates HyperbolicPolygons.Lines
open ThetaFamily.Reflection ThetaFamily.ReflectionNormal ThetaFamily.ReflectionProducts
open ThinPartUniformizingAction (nativeSL2)

private def transverse (L : GeodesicLine) (p : ℍ) (hp : p ∈ L.carrier) : GeodesicLine where
  outward := normal (coord p) L.outward
  unit := by
    change form (normal (coord p) L.outward) (normal (coord p) L.outward) = 1
    change form (coord p) L.outward = 0 at hp
    rw [form_normal_normal, form_comm L.outward (coord p), hp,
      form_coord_self, L.unit]
    norm_num

private theorem transverse_mem (L : GeodesicLine) (p : ℍ) (hp : p ∈ L.carrier) :
    p ∈ (transverse L p hp).carrier :=
  (form_comm _ _).trans (form_normal_left _ _)

private theorem transverse_perpendicular (L : GeodesicLine) (p : ℍ) (hp : p ∈ L.carrier) :
    L.Perpendicular (transverse L p hp) :=
  (form_comm _ _).trans (form_normal_right _ _)

private theorem preserve_score (L M : GeodesicLine) (h : L.Perpendicular M) (z : ℍ) :
    form (coord (reflect M z)) L.outward = form (coord z) L.outward := by
  have he : form M.outward L.outward = 0 := (form_comm _ _).trans h
  rw [coord_reflect, form_sub_left, form_smul_left, he, mul_zero, sub_zero]

private theorem carrier_inter_eq (L M : GeodesicLine) (h : L.Perpendicular M) {p q : ℍ}
    (hpL : p ∈ L.carrier) (hpM : p ∈ M.carrier) (hqL : q ∈ L.carrier) (hqM : q ∈ M.carrier) :
    p = q := by
  have he := perpendicular_cosh L M hpL hpM hqL hqM h
  rw [dist_self, Real.cosh_zero] at he
  have hc : Real.cosh (dist p q) = Real.cosh 0 := by
    rw [Real.cosh_zero]
    exact (sq_eq_sq₀ (Real.cosh_pos _).le zero_le_one).mp (by nlinarith only [he])
  exact dist_eq_zero.mp (Real.cosh_strictMonoOn.injOn dist_nonneg le_rfl hc)

theorem reflect_on_line (L M : GeodesicLine) (h : L.Perpendicular M)
    (G : ℝ → ℍ) (hG : Isometry G) (hL : range G = L.carrier) (a s : ℝ)
    (ha : G a ∈ M.carrier) : reflect M (G s) = G (2*a-s) := by
  have hp (u : ℝ) : G u ∈ L.carrier := hL ▸ mem_range_self u
  have hx : reflect M (G s) ∈ range G := by
    rw [hL]
    change form (coord (reflect M (G s))) L.outward = 0
    rw [preserve_score L M h]
    exact hp s
  obtain ⟨u, hu⟩ := hx
  have hd : dist (G u) (G a) = dist (G s) (G a) := by
    have he := (reflect M).dist_eq (G s) (G a)
    rw [reflect_fixed M ha] at he
    exact (congrArg (fun z : ℍ => dist z (G a)) hu).trans he
  rw [hG.dist_eq, hG.dist_eq, Real.dist_eq, Real.dist_eq] at hd
  rcases abs_eq_abs.mp hd with he | he
  · have he' : u = s := by linarith
    have hfix : reflect M (G s) = G s := by simpa only [he'] using hu.symm
    have hzero : G s ∈ M.carrier := by
      change form (coord (G s)) M.outward = 0
      have hh := reflect_form M (G s)
      rw [hfix] at hh
      linarith
    have has : a = s := hG.injective (carrier_inter_eq L M h (hp a) ha (hp s) hzero)
    rw [hfix, has, show 2*s-s = s by ring]
  · have he' : u = 2*a-s := by linarith
    exact hu.symm.trans (congrArg G he')

/-- An arbitrary oriented arclength shift along a complete cuff axis
is a product of two perpendicular reflections, hence a positive motion. -/
theorem line_shift (L : GeodesicLine) (G : ℝ → ℍ) (hG : Isometry G)
    (hL : range G = L.carrier) (d : ℝ) :
    ∃ a : SL(2, ℝ), (∀ s, nativeSL2 a (G s) = G (s+d)) ∧
      ∀ z, form (coord (nativeSL2 a z)) L.outward = form (coord z) L.outward := by
  have hp (u : ℝ) : G u ∈ L.carrier := hL ▸ mem_range_self u
  let M := transverse L (G (d/2)) (hp (d/2))
  let N := transverse L (G 0) (hp 0)
  have hm := transverse_perpendicular L (G (d/2)) (hp (d/2))
  have hn := transverse_perpendicular L (G 0) (hp 0)
  have hm' : G (d/2) ∈ M.carrier := transverse_mem L (G (d/2)) (hp (d/2))
  have hn' : G 0 ∈ N.carrier := transverse_mem L (G 0) (hp 0)
  refine ⟨reflectionMatrix M * (reflectionMatrix N)⁻¹, ?_, ?_⟩
  · intro s
    rw [← reflect_mul_reflect, IsometryEquiv.mul_apply,
      reflect_on_line L N hn G hG hL 0 s hn',
      reflect_on_line L M hm G hG hL (d/2) _ hm']
    congr 1
    ring
  · intro z
    rw [← reflect_mul_reflect, IsometryEquiv.mul_apply, preserve_score L M hm, preserve_score L N hn]

/-- The fold `s ↦ t - s` on an unwrapped cuff is the restriction of a
positive plane motion that exchanges its two half-planes. -/
theorem line_fold (L : GeodesicLine) (G : ℝ → ℍ) (hG : Isometry G)
    (hL : range G = L.carrier) (t : ℝ) :
    ∃ a : SL(2, ℝ), (∀ s, nativeSL2 a (G s) = G (t-s)) ∧
      ∀ z, form (coord (nativeSL2 a z)) L.outward = -form (coord z) L.outward := by
  have hp (u : ℝ) : G u ∈ L.carrier := hL ▸ mem_range_self u
  let M := transverse L (G (t/2)) (hp (t/2))
  have hm := transverse_perpendicular L (G (t/2)) (hp (t/2))
  have hm' : G (t/2) ∈ M.carrier := transverse_mem L (G (t/2)) (hp (t/2))
  refine ⟨reflectionMatrix M * (reflectionMatrix L)⁻¹, ?_, ?_⟩
  · intro s
    rw [← reflect_mul_reflect, IsometryEquiv.mul_apply, reflect_fixed L (hp s),
      reflect_on_line L M hm G hG hL (t/2) s hm']
    congr 1
    ring
  · intro z
    rw [← reflect_mul_reflect, IsometryEquiv.mul_apply, preserve_score L M hm, reflect_form]

end Bolza.ThetaFamily.DoubleAtlasCuffMotion
