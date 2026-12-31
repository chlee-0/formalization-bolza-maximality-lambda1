/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPolygons.Coordinates
public import Bolza.ThinPartBisectorGeodesics

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPolygons.Lines
open scoped UpperHalfPlane ContDiff Manifold
open Coordinates Real
open ThinPartBisectorGeodesics

/-- A cooriented geodesic in the actual upper half-plane. Its closed half-plane
is the one on which the pairing with the outward unit normal is nonpositive. -/
structure GeodesicLine where
  outward : Vec
  unit : form outward outward = 1

def GeodesicLine.carrier (L : GeodesicLine) : Set ℍ :=
  {z | form (coord z) L.outward = 0}

def GeodesicLine.halfPlane (L : GeodesicLine) : Set ℍ :=
  {z | form (coord z) L.outward ≤ 0}

def GeodesicLine.Perpendicular (L M : GeodesicLine) : Prop :=
  form L.outward M.outward = 0

/-- The scaled pairing is affine in the project's coordinates `(x,x²+y²)`. -/
theorem form_coord_affine (n : Vec) (z : ℍ) :
    form (coord z) n * (2 * z.im) =
      2 * n.1 * z.re + (n.2.1 - n.2.2) * (z.re ^ 2 + z.im ^ 2) -
        (n.2.1 + n.2.2) := by
  dsimp [coord, form]
  field_simp [z.im_ne_zero]
  <;> ring

theorem carrier_iff_equation (L : GeodesicLine) (z : ℍ) :
    z ∈ L.carrier ↔
      2 * L.outward.1 * z.re +
        (L.outward.2.1 - L.outward.2.2) * (z.re ^ 2 + z.im ^ 2) -
        (L.outward.2.1 + L.outward.2.2) = 0 := by
  change form (coord z) L.outward = 0 ↔ _
  rw [← form_coord_affine, mul_eq_zero]
  simp [z.im_ne_zero]

theorem carrier_vertical_or_circle (L : GeodesicLine) :
    (∃ a : ℝ, L.carrier = {z | z.re = a}) ∨
      ∃ a R : ℝ, 0 < R ∧ L.carrier = {z | (z.re - a)^2 + z.im^2 = R^2} := by
  let n := L.outward
  have hn : n.1 * n.1 + n.2.1 * n.2.1 - n.2.2 * n.2.2 = 1 := L.unit
  by_cases h : n.2.1 = n.2.2
  · have hx : n.1 ≠ 0 := by
      intro hz
      rw [h, hz] at hn
      linarith
    refine Or.inl ⟨n.2.1 / n.1, ?_⟩
    ext z
    rw [carrier_iff_equation]
    change 2 * n.1 * z.re + (n.2.1 - n.2.2) * (z.re ^ 2 + z.im ^ 2) -
      (n.2.1 + n.2.2) = 0 ↔ z.re = n.2.1 / n.1
    rw [eq_div_iff hx, h]
    simp only [sub_self, zero_mul, add_zero]
    constructor <;> intro hz <;> linarith
  · let d := n.2.1 - n.2.2
    have hd : d ≠ 0 := sub_ne_zero.mpr h
    refine Or.inr ⟨-n.1 / d, 1 / |d|, one_div_pos.mpr (abs_pos.mpr hd), ?_⟩
    ext z
    rw [carrier_iff_equation]
    change 2 * n.1 * z.re + d * (z.re ^ 2 + z.im ^ 2) - (n.2.1 + n.2.2) = 0 ↔
      (z.re - -n.1 / d)^2 + z.im^2 = (1 / |d|)^2
    rw [div_pow, sq_abs, one_pow]
    have he : ((z.re - -n.1 / d)^2 + z.im^2 - 1 / d^2) * d^2 =
        d * (2 * n.1 * z.re + d * (z.re ^ 2 + z.im ^ 2) - (n.2.1 + n.2.2)) := by
      have hx : z.re - -n.1 / d = (z.re * d + n.1) / d := by
        field_simp [hd]
        <;> ring
      rw [hx, div_pow, sub_mul, add_mul, div_mul_cancel₀ _ (pow_ne_zero _ hd),
        div_mul_cancel₀ _ (pow_ne_zero _ hd)]
      dsimp [d]
      linear_combination hn
    constructor
    · intro hz
      rw [hz, mul_zero] at he
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (pow_ne_zero _ hd))
    · intro hz
      rw [hz, sub_self, zero_mul, eq_comm] at he
      exact (mul_eq_zero.mp he).resolve_left hd

/-- Every such line is a full, analytic, unit-speed geodesic with minimizing
subsegments for the same conformal length as in the existing thin-part proofs. -/
theorem geodesicLine_parametrization (L : GeodesicLine) :
    ∃ G : ℝ → ℍ, Isometry G ∧ ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ω G ∧
      Set.range G = L.carrier ∧
      ∀ s t : ℝ, ThinPartFermiPaths.conformalPathLength (fun u => G ((1-u)*s+u*t)) =
        edist (G s) (G t) := by
  rcases carrier_vertical_or_circle L with ⟨a, ha⟩ | ⟨a, R, hR, ha⟩
  · exact ⟨verticalLine a, (verticalLine_laws a).1, (verticalLine_laws a).2.1,
      (verticalLine_range a).trans ha.symm, (verticalLine_laws a).2.2⟩
  · refine ⟨radialLine a (log R), (radialLine_laws a _).1, (radialLine_laws a _).2.1, ?_,
      (radialLine_laws a _).2.2⟩
    rw [radialLine_range, exp_log hR, ha]

/-- Expansion along a perpendicular arc, in Buser's boost coordinates. -/
theorem endpoint_expansion (L M : GeodesicLine) {p q : ℍ}
    (hp : p ∈ L.carrier) (hp' : p ∈ M.carrier) (hq : q ∈ L.carrier)
    (horth : L.Perpendicular M) :
    coord q = cosh (dist p q) • coord p + form M.outward (coord q) • M.outward := by
  have h := frame_expansion (coord p) M.outward L.outward (coord q)
    (form_coord_self p) M.unit L.unit hp' hp ((form_comm _ _).trans horth)
  have hz : form L.outward (coord q) = 0 := (form_comm _ _).trans hq
  rw [form_coord, neg_neg, hz, zero_smul, add_zero] at h
  exact h

theorem transverse_sinh (L M : GeodesicLine) {p q : ℍ}
    (hp : p ∈ L.carrier) (hp' : p ∈ M.carrier) (hq : q ∈ L.carrier)
    (horth : L.Perpendicular M) (hside : form (coord q) M.outward < 0) :
    form (coord q) M.outward = -sinh (dist p q) := by
  have he := endpoint_expansion L M hp hp' hq horth
  have ha : form (coord p) M.outward = 0 := hp'
  have hb : form M.outward (coord p) = 0 := (form_comm _ _).trans ha
  have hq' : form (coord q) M.outward = form M.outward (coord q) := form_comm _ _
  have hs := congrArg (fun v => form v v) he
  simp only [form_add_left, form_add_right, form_smul_left, form_smul_right,
    form_coord_self, M.unit, ha, hb, mul_zero, zero_add, add_zero, mul_one] at hs
  have hsq : (-form (coord q) M.outward)^2 = (sinh (dist p q))^2 := by
    rw [hq']
    nlinarith only [hs, cosh_sq_sub_sinh_sq (dist p q)]
  have he' := (sq_eq_sq₀ (neg_nonneg.mpr hside.le) (sinh_nonneg_iff.mpr dist_nonneg)).mp hsq
  linarith

/-- Two intersecting lines with perpendicular normals satisfy the native
right-triangle identity for all points on their two branches. -/
theorem perpendicular_cosh (L M : GeodesicLine) {p q r : ℍ}
    (hp : p ∈ L.carrier) (hp' : p ∈ M.carrier) (hq : q ∈ L.carrier) (hr : r ∈ M.carrier)
    (horth : L.Perpendicular M) :
    cosh (dist q r) = cosh (dist p q) * cosh (dist p r) := by
  have hq' := endpoint_expansion L M hp hp' hq horth
  have hr' := endpoint_expansion M L hp' hp hr ((form_comm _ _).trans horth)
  have h := form_coord q r
  rw [hq', hr'] at h
  have ha : form (coord p) L.outward = 0 := hp
  have hb : form M.outward (coord p) = 0 := (form_comm _ _).trans hp'
  have ho : form M.outward L.outward = 0 := (form_comm _ _).trans horth
  simp only [form_add_left, form_add_right, form_smul_left, form_smul_right,
    form_coord_self, ha, hb, ho, mul_zero, zero_add, add_zero, mul_neg, mul_one] at h
  nlinarith only [h]

/-- The two outward normals on the ends of an oriented side are related by
Buser's boost along that side. The two strict half-plane tests fix the signs. -/
theorem outward_boost (L M N : GeodesicLine) {p q : ℍ}
    (hp : p ∈ L.carrier) (hp' : p ∈ M.carrier)
    (hq : q ∈ L.carrier) (hq' : q ∈ N.carrier)
    (hLM : L.Perpendicular M) (hLN : L.Perpendicular N)
    (hMp : form (coord q) M.outward < 0) (hNq : form (coord p) N.outward < 0) :
    form M.outward N.outward = -cosh (dist p q) ∧
      M.outward = sinh (dist p q) • coord q - cosh (dist p q) • N.outward ∧
      N.outward = sinh (dist p q) • coord p - cosh (dist p q) • M.outward := by
  have hsM := transverse_sinh L M hp hp' hq hLM hMp
  have hsN := transverse_sinh L N hq hq' hp hLN hNq
  rw [dist_comm q p] at hsN
  have hs : 0 < sinh (dist p q) := by linarith
  have he := endpoint_expansion L M hp hp' hq hLM
  change form (coord q) N.outward = 0 at hq'
  have h := congrArg (fun v => form v N.outward) he
  rw [form_add_left, form_smul_left, form_smul_left, hq', hsN,
    ← form_comm (coord q) M.outward, hsM] at h
  have hMN : form M.outward N.outward = -cosh (dist p q) := by
    apply mul_left_cancel₀ (ne_of_gt hs)
    nlinarith only [h]
  have hNM := (form_comm _ _).trans hMN
  change form L.outward M.outward = 0 at hLM
  change form L.outward N.outward = 0 at hLN
  have hLM' : form M.outward L.outward = 0 := (form_comm _ _).trans hLM
  have hLN' : form N.outward L.outward = 0 := (form_comm _ _).trans hLN
  refine ⟨hMN, ?_, ?_⟩
  · have heM := frame_expansion (coord q) N.outward L.outward M.outward
      (form_coord_self q) N.unit L.unit hq' hq hLN'
    simpa only [hsM, neg_neg, hNM, hLM, zero_smul, add_zero, neg_smul, sub_eq_add_neg]
      using heM
  · have heN := frame_expansion (coord p) M.outward L.outward N.outward
      (form_coord_self p) M.unit L.unit hp' hp hLM'
    simpa only [hsN, neg_neg, hMN, hLN, zero_smul, add_zero, neg_smul, sub_eq_add_neg]
      using heN

end Bolza.HyperbolicPolygons.Lines
