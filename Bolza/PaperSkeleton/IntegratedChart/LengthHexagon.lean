/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthMap
import Bolza.HyperbolicPants.HexagonTransport
import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity

/-! The length map of the four-piece map between the right-angled hexagons of `HyperbolicPolygons`.
`native H` is the hexagon with the seam normals of `LengthMap`. `exists_length_map` holds for each two hexagons with half-cuffs at most `1.755`. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.LengthMap
open Real unitInterval HyperbolicPolygons.Coordinates HyperbolicPolygons.Lines HyperbolicPolygons.Hexagon HyperbolicPolygons.Area
open HyperbolicPants.Gluing SurfaceTheta.DoubleTrial.KleinDensity
open scoped UpperHalfPlane

/-! ## The edges in the parameter squares -/

namespace Frame
variable (A : Frame)

theorem code_cases (x : Squares) : (∃ c, Simplex c ∧ code x = .inl c ∧ A.map x = A.bary c) ∨
    ∃ i r v, v ≠ (1 : I) ∧ code x = .inr (i, r, v) ∧ A.map x = A.trap i r v := by
  classical
  rcases x with ⟨i, r, v⟩ | ⟨r, v⟩
  · by_cases hv : v = 1
    · subst hv; exact Or.inl ⟨side i r, side_simplex i r, by simp [code], A.trap_one i r⟩
    · exact Or.inr ⟨i, r, v, hv, by simp [code, hv], rfl⟩
  · exact Or.inl ⟨_, tri_simplex r v, rfl, rfl⟩

theorem α_strict (i : Fin 3) {v : I} (hv : v ≠ 1) : StrictAnti fun r : ℝ => A.α i r v := by
  have h1 : (v : ℝ) < 1 := lt_of_le_of_ne v.2.2 fun e => hv (Subtype.ext e)
  intro s t st
  have a := mul_lt_mul_of_pos_left (A.p_anti i st) (mul_pos (sub_pos.mpr h1) (A.k_pos.trans A.k_lt))
  have b := mul_le_mul_of_nonneg_left (show 1 - t ≤ 1 - s by linarith) (mul_nonneg v.2.1 A.k_pos.le)
  simp only [α]; linarith

end Frame

/-- The codes on seam `j` and on cuff `j`. They do not depend on the lengths. -/
def seamCode (j : Fin 3) : (Fin 3 → ℝ) ⊕ (Fin 3 × I × I) → Prop
  | .inl c => c j = 1
  | .inr (i, r, _) => (j = i ∧ r = 0) ∨ (j = i + 1 ∧ r = 1)

def cuffCode (j : Fin 3) : (Fin 3 → ℝ) ⊕ (Fin 3 × I × I) → Prop
  | .inl _ => False
  | .inr (i, _, v) => j = i ∧ v = 0

theorem ne_add (i : Fin 3) : i ≠ i + 1 ∧ i + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 2 ≠ i + 1 := by fin_cases i <;> decide

namespace HalfLengths
variable (H : HalfLengths)

theorem seam_iff (j : Fin 3) (x : Frame.Squares) : dot (H.n j) (H.frame.map x) = H.τ ↔ seamCode j (Frame.code x) := by
  have k := H.frame.k_pos
  rcases H.frame.code_cases x with ⟨c, hc, e, m⟩ | ⟨i, r, v, hv, e, m⟩ <;> rw [e, m]
  · have y0 := mul_pos k (by linarith [H.x_gt j] : 0 < H.x j / 2)
    have y1 := mul_pos k (by linarith [H.x_gt (j + 2)] : 0 < H.x (j + 2) / 2)
    have s := (Frame.rot c j).trans hc.2
    have c1 := hc.1 (j + 1); have c2 := hc.1 (j + 2)
    have q : dot (H.n j) (H.frame.bary c) = H.τ - c (j + 1) * (H.frame.k * (H.x j / 2)) - c (j + 2) * (H.frame.k * (H.x (j + 2) / 2)) := by
      rw [H.frame.bary_rot c j]
      refine (H.dot_comb j _ _ _).trans ?_
      rw [← H.kT]; linear_combination H.frame.k * H.T * s
    rw [q]; change _ ↔ c j = 1
    have z1 := mul_nonneg c1 y0.le; have z2 := mul_nonneg c2 y1.le
    constructor
    · intro h
      have a1 : c (j + 1) = 0 := (mul_eq_zero.mp (by linarith : c (j + 1) * (H.frame.k * (H.x j / 2)) = 0)).resolve_right y0.ne'
      have a2 : c (j + 2) = 0 := (mul_eq_zero.mp (by linarith : c (j + 2) * (H.frame.k * (H.x (j + 2) / 2)) = 0)).resolve_right y1.ne'
      linarith
    · intro h
      have a1 : c (j + 1) = 0 := by linarith
      have a2 : c (j + 2) = 0 := by linarith
      rw [a1, a2]; ring
  · have x0 : 0 < H.x i / 2 := by linarith [H.x_gt i]
    have s := H.frame.ab_sum i r v; have s0 := H.frame.ab_sum i 0 v; have s1 := H.frame.ab_sum i 1 v
    have S := H.seam i v
    change dot _ (H.frame.α i 0 v • H.n i + H.frame.β i 0 v • H.n (i + 1)) = _ ∧ dot _ (H.frame.α i 1 v • H.n i + H.frame.β i 1 v • H.n (i + 1)) = _ at S
    rw [(H.dot_cone i _ _).1, (H.dot_cone i _ _).2, s0, s1] at S
    change dot (H.n j) (H.frame.α i r v • H.n i + H.frame.β i r v • H.n (i + 1)) = _ ↔ (j = i ∧ r = 0) ∨ (j = i + 1 ∧ r = 1)
    have inj := (H.frame.α_strict i hv).injective
    rcases three i j with rfl | rfl | rfl
    · rw [(H.dot_cone _ _ _).1, s]
      constructor
      · intro h
        have : H.frame.α j r v = H.frame.α j 0 v := mul_right_cancel₀ x0.ne' (by linarith [S.1])
        exact Or.inl ⟨rfl, Subtype.ext (inj this)⟩
      · rintro (⟨-, h⟩ | ⟨h, -⟩)
        · rw [h]; exact S.1
        · exact absurd h (ne_add j).1
    · rw [(H.dot_cone _ _ _).2, s]
      constructor
      · intro h
        have : H.frame.β i r v = H.frame.β i 1 v := mul_right_cancel₀ x0.ne' (by linarith [S.2])
        exact Or.inr ⟨rfl, Subtype.ext (inj (by linarith : H.frame.α i r v = H.frame.α i 1 v))⟩
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact absurd h (ne_add i).2.1
        · rw [h]; exact S.2
    · have a := H.frame.α_pos i r v hv; have b := H.frame.β_pos i r v hv
      have q := H.dot_comb (i + 2) 0 (H.frame.α i r v) (H.frame.β i r v)
      rw [(add_three i).2.1, show i + 2 + 2 = i + 1 by fin_cases i <;> rfl, zero_smul, zero_add, zero_add] at q
      have hs : H.frame.α i r v + H.frame.β i r v ≤ 1 / H.τ := by
        change _ ≤ H.frame.h; rw [s]; nlinarith [v.2.1, H.frame.k_lt]
      have t := H.τ_pos; have t2 := H.τ_sq
      have u : (H.frame.α i r v + H.frame.β i r v) * H.τ ^ 2 ≤ H.τ := by
        calc _ ≤ 1 / H.τ * H.τ ^ 2 := mul_le_mul_of_nonneg_right hs (sq_nonneg _)
          _ = H.τ := by field_simp
      have w1 := mul_pos a (by linarith [H.x_gt (i + 2)] : 0 < H.x (i + 2) / 2 - 1)
      have w2 := mul_pos b (by linarith [H.x_gt (i + 1)] : 0 < H.x (i + 1) / 2 - 1)
      have lt : dot (H.n (i + 2)) (H.frame.α i r v • H.n i + H.frame.β i r v • H.n (i + 1)) < H.τ := by
        rw [q, show H.T = H.τ ^ 2 + 1 by linarith]; nlinarith
      exact iff_of_false lt.ne (by rintro (⟨h, -⟩ | ⟨h, -⟩); exacts [(ne_add i).2.2.1 h, (ne_add i).2.2.2 h])

theorem cuff_iff (j : Fin 3) (x : Frame.Squares) :
    cross (H.n j) (H.frame.map x) + cross (H.frame.map x) (H.n (j + 1)) = 1 / H.τ * H.g j ↔ cuffCode j (Frame.code x) := by
  have k := H.frame.k_pos; have kh := H.frame.k_lt; have g := H.g_pos
  rcases H.frame.code_cases x with ⟨c, hc, e, m⟩ | ⟨i, r, v, hv, e, m⟩ <;> rw [e, m]
  · refine iff_of_false (ne_of_lt ?_) id
    rw [H.frame.bary_rot c j]
    refine (H.height_comb j _ _ _).trans_lt ?_
    have s := (Frame.rot c j).trans hc.2
    have p1 := mul_nonneg (mul_nonneg k.le (hc.1 (j + 2))) (add_pos (g (j + 1)) (g (j + 2))).le
    have p2 := mul_nonneg (mul_nonneg k.le (hc.1 (j + 2))) (g j).le
    have p3 : H.frame.k * H.g j < 1 / H.τ * H.g j := mul_lt_mul_of_pos_right kh (g j)
    have p4 : (H.frame.k * c j + H.frame.k * c (j + 1)) * H.g j = H.frame.k * H.g j - H.frame.k * c (j + 2) * H.g j := by
      linear_combination H.frame.k * H.g j * s
    linarith
  · have a := H.frame.α_pos i r v hv; have b := H.frame.β_pos i r v hv; have s := H.frame.ab_sum i r v
    have hs : H.frame.α i r v + H.frame.β i r v ≤ 1 / H.τ := by
      change _ ≤ H.frame.h; rw [s]; nlinarith [v.2.1]
    have key (i : Fin 3) (a b c : ℝ) := H.height_comb i a b c
    change cross (H.n j) (H.frame.α i r v • H.n i + H.frame.β i r v • H.n (i + 1)) + cross (H.frame.α i r v • H.n i + H.frame.β i r v • H.n (i + 1)) _ = _ ↔ j = i ∧ v = 0
    rcases three i j with rfl | rfl | rfl
    · have q := key j (H.frame.α j r v) (H.frame.β j r v) 0
      rw [zero_smul, add_zero, zero_mul, sub_zero, s] at q
      rw [q]
      constructor
      · intro h
        have h' : (1 - (v : ℝ)) * H.frame.h + v * H.frame.k = H.frame.h := mul_right_cancel₀ (g j).ne' h
        have : (v : ℝ) * (H.frame.h - H.frame.k) = 0 := by linarith
        exact ⟨rfl, Subtype.ext ((mul_eq_zero.mp this).resolve_right (sub_pos.mpr kh).ne')⟩
      · rintro ⟨-, h⟩
        rw [h]; change ((1 - (0 : ℝ)) * H.frame.h + 0 * H.frame.k) * _ = H.frame.h * _; ring
    · have q := key (i + 1) (H.frame.β i r v) 0 (H.frame.α i r v)
      rw [zero_smul, add_zero, (add_three i).2.2, add_comm (H.frame.β i r v • _)] at q
      refine iff_of_false (ne_of_lt ?_) fun h => (ne_add i).2.1 h.1
      rw [q]
      have := mul_pos a (add_pos (g (i + 1 + 1)) (g i))
      have := mul_lt_mul_of_pos_right (show H.frame.β i r v < 1 / H.τ by linarith) (g (i + 1))
      linarith
    · have q := key (i + 2) 0 (H.frame.α i r v) (H.frame.β i r v)
      rw [zero_smul, zero_add, (add_three i).2.1, show i + 2 + 2 = i + 1 by fin_cases i <;> rfl] at q
      refine iff_of_false (ne_of_lt ?_) fun h => (ne_add i).2.2.1 h.1
      rw [(add_three i).2.1, q]
      have := mul_pos b (add_pos (g i) (g (i + 1)))
      have := mul_lt_mul_of_pos_right (show H.frame.α i r v < 1 / H.τ by linarith) (g (i + 2))
      linarith

/-! ## The hexagon in the upper half-plane -/

/-- The time coordinate is the last one in `HyperbolicPolygons`. -/
def vec (X : ℝ × (ℝ × ℝ)) : Vec := (X.2.1, X.2.2, X.1)

theorem form_vec (X Y : ℝ × (ℝ × ℝ)) : form (vec X) (vec Y) = mink X Y := by simp only [form, vec, mink, dot]

/-- The outward unit normal of cuff `i`. -/
def C (i : Fin 3) : ℝ × (ℝ × ℝ) :=
  (H.g i / sinh (H.a i), (H.τ * ((H.n (i + 1)).2 - (H.n i).2) / sinh (H.a i), H.τ * ((H.n i).1 - (H.n (i + 1)).1) / sinh (H.a i)))

theorem mink_C (i : Fin 3) (X : ℝ × (ℝ × ℝ)) :
    mink X (H.C i) = (H.τ * (cross (H.n i) X.2 + cross X.2 (H.n (i + 1))) - X.1 * H.g i) / sinh (H.a i) := by
  simp only [mink, C, dot, cross]; ring

theorem mink_C_C (i : Fin 3) : mink (H.C i) (H.C i) = 1 := by
  have s := (sinh_pos_iff.mpr (H.pos i)).ne'
  have L : cross (H.n i) (H.n (i + 1)) ^ 2 = dot (H.n i) (H.n i) * dot (H.n (i + 1)) (H.n (i + 1)) - dot (H.n i) (H.n (i + 1)) ^ 2 := by
    simp only [dot, cross]; ring
  have m : mink (H.C i) (H.C i) = (H.τ ^ 2 * (dot (H.n (i + 1)) (H.n (i + 1)) + dot (H.n i) (H.n i) - 2 * dot (H.n i) (H.n (i + 1))) - H.g i ^ 2) / sinh (H.a i) ^ 2 := by
    simp only [mink, C, dot]; field_simp; ring
  rw [H.cross_next, H.dot_self, H.dot_self, H.dot_next] at L
  rw [m, H.dot_self, H.dot_self, H.dot_next, L, H.τ_sq, div_eq_one_iff_eq (pow_ne_zero 2 s), sinh_sq]
  simp only [x]; ring

theorem mink_comm (X Y : ℝ × (ℝ × ℝ)) : mink X Y = mink Y X := by simp only [mink, dot]; ring

theorem mink_left (q s t : ℝ) (X Y Z : ℝ × (ℝ × ℝ)) : mink (q • (s • X + t • Y)) Z = q * (s * mink X Z + t * mink Y Z) := by
  simp only [mink, dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem mink_N_C (i : Fin 3) : mink (H.N i) (H.C i) = 0 ∧ mink (H.N (i + 1)) (H.C i) = 0 ∧ mink (H.N (i + 2)) (H.C i) < 0 := by
  have h (a b c : ℝ) := H.height_comb i a b c
  have s := sinh_pos_iff.mpr (H.pos i)
  have z (v : ℝ × ℝ) : cross v v = 0 := by simp only [cross]; ring
  refine ⟨?_, ?_, ?_⟩ <;> rw [mink_C]
  · change (H.τ * (cross (H.n i) (H.n i) + cross (H.n i) (H.n (i + 1))) - H.τ * H.g i) / _ = 0
    rw [z, H.cross_next, zero_add, sub_self, zero_div]
  · change (H.τ * (cross (H.n i) (H.n (i + 1)) + cross (H.n (i + 1)) (H.n (i + 1))) - H.τ * H.g i) / _ = 0
    rw [z, H.cross_next, add_zero, sub_self, zero_div]
  · have q := h 0 0 1
    rw [zero_smul, zero_smul, one_smul, zero_add, zero_add] at q
    change (H.τ * (cross (H.n i) (H.n (i + 2)) + cross (H.n (i + 2)) (H.n (i + 1))) - H.τ * H.g i) / _ < 0
    rw [q]
    have := mul_pos H.τ_pos (add_pos (add_pos (H.g_pos (i + 1)) (H.g_pos (i + 2))) (H.g_pos i))
    exact div_neg_of_neg_of_pos (by linarith) s

/-- The products of the points of cuff `i` with the normals of the seams `i`, `i + 1`, `i + 2`. -/
theorem mink_cuff_N (i : Fin 3) : mink (H.cuff i 0) (H.N i) = 0 ∧ mink (H.cuff i 1) (H.N (i + 1)) = 0 ∧ mink (H.cuff i 1) (H.N i) < 0 ∧
    mink (H.cuff i 0) (H.N (i + 1)) < 0 ∧ ∀ r, mink (H.cuff i r) (H.N (i + 2)) < 0 := by
  have s := sinh_pos_iff.mpr (H.pos i); have c := one_lt_cosh.mpr (H.pos i).ne'
  have a := H.mink_N i; have b := (H.mink_N (i + 1)).1
  have a' : mink (H.N (i + 1)) (H.N i) = -cosh (H.a i) := (mink_comm _ _).trans a.2
  have e1 : mink (H.N i) (H.N (i + 2)) = -cosh (H.a (i + 2)) := by
    have := (H.mink_N (i + 2)).2; rw [(add_three i).2.1] at this; exact (mink_comm _ _).trans this
  have e2 : mink (H.N (i + 1)) (H.N (i + 2)) = -cosh (H.a (i + 1)) := by
    have := (H.mink_N (i + 1)).2; rwa [(add_three i).1] at this
  have p : 0 < 1 / sinh (H.a i) := one_div_pos.mpr s
  refine ⟨?_, ?_, ?_, ?_, fun r => ?_⟩ <;> rw [cuff, mink_left]
  · rw [a.1, a']; simp
  · rw [b, a.2]; simp
  · rw [a.1, a']; refine mul_neg_of_pos_of_neg p ?_
    simp only [sub_self, mul_zero, cosh_zero, mul_one]; nlinarith
  · rw [b, a.2]; refine mul_neg_of_pos_of_neg p ?_
    simp only [sub_zero, mul_zero, cosh_zero, mul_one]; nlinarith
  · rw [e1, e2]; refine mul_neg_of_pos_of_neg p ?_
    have := mul_pos (cosh_pos (H.a i * (1 - r))) (cosh_pos (H.a (i + 2))); have := mul_pos (cosh_pos (H.a i * r)) (cosh_pos (H.a (i + 1)))
    linarith

theorem mink_cuff_C (i : Fin 3) (r : ℝ) : mink (H.cuff i r) (H.C i) = 0 ∧ mink (H.cuff (i + 1) r) (H.C i) < 0 ∧ mink (H.cuff (i + 2) r) (H.C i) < 0 := by
  obtain ⟨a, b, c⟩ := H.mink_N_C i
  have p (j) : 0 < 1 / sinh (H.a j) := one_div_pos.mpr (sinh_pos_iff.mpr (H.pos j))
  have q (j) (t : ℝ) := cosh_pos (H.a j * t)
  refine ⟨?_, ?_, ?_⟩ <;> rw [cuff, mink_left]
  · rw [a, b]; ring
  · rw [b, (add_three i).1, mul_zero, zero_add]; exact mul_neg_of_pos_of_neg (p _) (mul_neg_of_pos_of_neg (q _ _) c)
  · rw [(add_three i).2.1, a, mul_zero, add_zero]; exact mul_neg_of_pos_of_neg (p _) (mul_neg_of_pos_of_neg (q _ _) c)

theorem cuff_unit (i : Fin 3) (r : ℝ) : form (vec (H.cuff i r)) (vec (H.cuff i r)) = -1 := by rw [form_vec, H.mink_cuff, sub_self, mul_zero, cosh_zero]

/-- The point with arclength fraction `r` on cuff `i`. -/
def cuffPoint (i : Fin 3) (r : ℝ) : ℍ := point (vec (H.cuff i r)) (H.cuff_unit i r) (H.cuff_proj i r).1

theorem coord_cuffPoint (i : Fin 3) (r : ℝ) : coord (H.cuffPoint i r) = vec (H.cuff i r) := coord_point _ _ _

def seamLine (i : Fin 3) : GeodesicLine := ⟨vec (H.N i), (form_vec _ _).trans (H.mink_N i).1⟩
def cuffLine (i : Fin 3) : GeodesicLine := ⟨vec (H.C i), (form_vec _ _).trans (H.mink_C_C i)⟩

theorem form_seam (i j : Fin 3) (r : ℝ) : form (coord (H.cuffPoint i r)) (H.seamLine j).outward = mink (H.cuff i r) (H.N j) := by
  rw [coord_cuffPoint]; exact form_vec _ _
theorem form_cuff (i j : Fin 3) (r : ℝ) : form (coord (H.cuffPoint i r)) (H.cuffLine j).outward = mink (H.cuff i r) (H.C j) := by
  rw [coord_cuffPoint]; exact form_vec _ _

theorem perp (i : Fin 3) : (H.seamLine i).Perpendicular (H.cuffLine i) ∧ (H.cuffLine i).Perpendicular (H.seamLine (i + 1)) :=
  ⟨(form_vec _ _).trans (H.mink_N_C i).1, (form_comm _ _).trans ((form_vec _ _).trans (H.mink_N_C i).2.1)⟩

def vertices : Fin 6 → ℍ := ![H.cuffPoint 0 0, H.cuffPoint 0 1, H.cuffPoint 1 0, H.cuffPoint 1 1, H.cuffPoint 2 0, H.cuffPoint 2 1]
def lines : Fin 6 → GeodesicLine := ![H.cuffLine 0, H.seamLine 1, H.cuffLine 1, H.seamLine 2, H.cuffLine 2, H.seamLine 0]

theorem strict (i j : Fin 6) (hj : j ≠ i) (hj' : j ≠ i + 1) : form (coord (H.vertices j)) (H.lines i).outward < 0 := by
  have a (i r) := (H.form_cuff (i + 1) i r).trans_lt (H.mink_cuff_C i r).2.1
  have b (i r) := (H.form_cuff (i + 2) i r).trans_lt (H.mink_cuff_C i r).2.2
  have c (i) := (H.form_seam i i 1).trans_lt (H.mink_cuff_N i).2.2.1
  have d (i) := (H.form_seam i (i + 1) 0).trans_lt (H.mink_cuff_N i).2.2.2.1
  have e (i r) := (H.form_seam i (i + 2) r).trans_lt ((H.mink_cuff_N i).2.2.2.2 r)
  fin_cases i
  · fin_cases j
    exacts [(hj rfl).elim, (hj' rfl).elim, a 0 0, a 0 1, b 0 0, b 0 1]
  · fin_cases j
    exacts [d 0, (hj rfl).elim, (hj' rfl).elim, c 1, e 2 0, e 2 1]
  · fin_cases j
    exacts [b 1 0, b 1 1, (hj rfl).elim, (hj' rfl).elim, a 1 0, a 1 1]
  · fin_cases j
    exacts [e 0 0, e 0 1, d 1, (hj rfl).elim, (hj' rfl).elim, c 2]
  · fin_cases j
    exacts [a 2 0, a 2 1, b 2 0, b 2 1, (hj rfl).elim, (hj' rfl).elim]
  · fin_cases j
    exacts [(hj' rfl).elim, c 0, e 1 0, e 1 1, d 2, (hj rfl).elim]

/-- The hexagon with the seam normals `(n_i, τ)`. -/
def native : RightAngledHexagon where
  vertex := H.vertices
  line := H.lines
  start_mem i := by
    have a (i r) := (H.form_cuff i i r).trans (H.mink_cuff_C i r).1
    have b (i) := (H.form_seam i (i + 1) 1).trans (H.mink_cuff_N i).2.1
    fin_cases i
    exacts [a 0 0, b 0, a 1 0, b 1, a 2 0, b 2]
  end_mem i := by
    have a (i r) := (H.form_cuff i i r).trans (H.mink_cuff_C i r).1
    have b (i) := (H.form_seam i i 0).trans (H.mink_cuff_N i).1
    fin_cases i
    exacts [a 0 1, b 1, a 1 1, b 2, a 2 1, b 0]
  right_angle i := by
    fin_cases i
    exacts [(H.perp 0).2, (H.perp 1).1, (H.perp 1).2, (H.perp 2).1, (H.perp 2).2, (H.perp 0).1]
  strict_side := H.strict

theorem native_vertex (i : Fin 3) : H.native.vertex (cuffIndex i) = H.cuffPoint i 0 ∧ H.native.vertex (cuffIndex i + 1) = H.cuffPoint i 1 := by
  fin_cases i <;> exact ⟨rfl, rfl⟩
theorem native_line (i : Fin 3) : H.native.line (cuffIndex i) = H.cuffLine i ∧ H.native.line (seamIndex i) = H.seamLine (i + 1) := by
  fin_cases i <;> exact ⟨rfl, rfl⟩

theorem dist_cuffPoint (i : Fin 3) (r s : ℝ) : dist (H.cuffPoint i r) (H.cuffPoint i s) = H.a i * |r - s| := by
  have h := form_coord (H.cuffPoint i r) (H.cuffPoint i s)
  rw [coord_cuffPoint, coord_cuffPoint, form_vec, H.mink_cuff, neg_inj, ← cosh_abs, abs_mul, abs_of_pos (H.pos i)] at h
  exact (cosh_strictMonoOn.injOn (mul_nonneg (H.pos i).le (abs_nonneg _)) dist_nonneg h).symm

theorem native_length (i : Fin 3) : H.native.length (cuffIndex i) = H.a i := by
  rw [RightAngledHexagon.length, (H.native_vertex i).1, (H.native_vertex i).2, H.dist_cuffPoint]; norm_num

/-! ## The Klein image -/

theorem time_mul (z : ℍ) : coord z = vec ((coord z).2.2, (coord z).2.2 • project z) := by
  have t := (coord_time_pos z).ne'
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · change _ = (coord z).2.2 * ((coord z).1 / (coord z).2.2); field_simp
  · change _ = (coord z).2.2 * ((coord z).2.1 / (coord z).2.2); field_simp

theorem form_seamLine (i : Fin 3) (z : ℍ) : form (coord z) (H.seamLine i).outward = (coord z).2.2 * (dot (H.n i) (project z) - H.τ) := by
  rw [time_mul z]; refine (form_vec _ _).trans ?_
  simp only [mink, N, vec, dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem form_cuffLine (i : Fin 3) (z : ℍ) : form (coord z) (H.cuffLine i).outward =
    (coord z).2.2 * H.τ / sinh (H.a i) * (cross (H.n i) (project z) + cross (project z) (H.n (i + 1)) - 1 / H.τ * H.g i) := by
  rw [time_mul z]; refine (form_vec _ _).trans ((H.mink_C i _).trans ?_)
  have := H.τ_pos.ne'; have := (sinh_pos_iff.mpr (H.pos i)).ne'
  simp only [vec, cross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; field_simp

theorem six {P : Fin 6 → Prop} : (∀ m, P m) ↔ ∀ i : Fin 3, P (cuffIndex i) ∧ P (seamIndex i) := by
  constructor
  · exact fun h i => ⟨h _, h _⟩
  · intro h m
    fin_cases m
    exacts [(h 0).1, (h 0).2, (h 1).1, (h 1).2, (h 2).1, (h 2).2]

theorem all_next {P : Fin 3 → Prop} (h : ∀ i, P (i + 1)) (i : Fin 3) : P i := by have := h (i + 2); rwa [(add_three i).2.1] at this

/-- **The Klein image of the closed hexagon of main is the hexagon of the length map.** -/
theorem mem_region (z : ℍ) : z ∈ HyperbolicPolygons.Area.region H.native ↔ project z ∈ H.frame.hexagon := by
  have t := coord_time_pos z
  have s (i) : form (coord z) (H.seamLine i).outward ≤ 0 ↔ dot (H.n i) (project z) ≤ H.τ := by
    rw [form_seamLine, ← sub_nonpos (b := H.τ)]
    exact ⟨fun h => nonpos_of_mul_nonpos_right h t, fun h => mul_nonpos_of_nonneg_of_nonpos t.le h⟩
  have c (i) : form (coord z) (H.cuffLine i).outward ≤ 0 ↔ cross (H.n i) (project z) + cross (project z) (H.n (i + 1)) ≤ 1 / H.τ * H.g i := by
    have p : 0 < (coord z).2.2 * H.τ / sinh (H.a i) := div_pos (mul_pos t H.τ_pos) (sinh_pos_iff.mpr (H.pos i))
    rw [form_cuffLine, ← sub_nonpos (b := 1 / H.τ * H.g i)]
    exact ⟨fun h => nonpos_of_mul_nonpos_right h p, fun h => mul_nonpos_of_nonneg_of_nonpos p.le h⟩
  rw [H.hexagon_eq, HyperbolicPolygons.Area.region, Set.mem_iInter, six]
  change (∀ i, form (coord z) (H.native.line (cuffIndex i)).outward ≤ 0 ∧ form (coord z) (H.native.line (seamIndex i)).outward ≤ 0) ↔ _
  simp only [H.native_line, s, c]
  constructor
  · exact fun h i => ⟨all_next (P := fun i => dot (H.n i) (project z) ≤ H.τ) (fun i => (h i).2) i, (h i).1⟩
  · exact fun h i => ⟨(h i).2, (h (i + 1)).1⟩

theorem d_pos {p : ℝ × ℝ} (hp : p ∈ H.frame.hexagon) : 0 < d p := by
  have := H.hexagon_disk hp; simp only [dot] at this; unfold d; linarith

theorem project_continuous : Continuous project := by
  have h0 := UpperHalfPlane.continuous_re; have h1 := UpperHalfPlane.continuous_im
  have e : project = fun z : ℍ => (2 * z.re / (z.re ^ 2 + z.im ^ 2 + 1), (z.re ^ 2 + z.im ^ 2 - 1) / (z.re ^ 2 + z.im ^ 2 + 1)) := by
    funext z
    have := z.im_ne_zero
    have : z.re ^ 2 + z.im ^ 2 + 1 ≠ 0 := by positivity
    simp only [project, coord]; refine Prod.ext ?_ ?_ <;> dsimp only <;> field_simp
  have n (z : ℍ) : z.re ^ 2 + z.im ^ 2 + 1 ≠ 0 := by positivity
  rw [e]
  exact ((continuous_const.mul h0).div (((h0.pow 2).add (h1.pow 2)).add continuous_const) n).prodMk
    ((((h0.pow 2).add (h1.pow 2)).sub continuous_const).div (((h0.pow 2).add (h1.pow 2)).add continuous_const) n)

/-- The Klein chart from the closed hexagon of main to the hexagon of the length map. -/
def klein : Piece H.native ≃ₜ H.frame.hexagon where
  toFun z := ⟨project z.1, (H.mem_region z.1).mp z.2⟩
  invFun p := ⟨lift p.1 (H.d_pos p.2), (H.mem_region _).mpr (by rw [project_lift]; exact p.2)⟩
  left_inv z := Subtype.ext (lift_project z.1)
  right_inv p := Subtype.ext (project_lift p.1 (H.d_pos p.2))
  continuous_toFun := (project_continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk (f := fun p : H.frame.hexagon => lift p.1 (H.d_pos p.2)) ?_ _
    rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
    have n (p : H.frame.hexagon) : 1 - p.1.2 ≠ 0 := (denominator_pos p.1 (H.d_pos p.2)).ne'
    have a : Continuous fun p : H.frame.hexagon => p.1.1 / (1 - p.1.2) := by fun_prop (disch := exact n)
    have b : Continuous fun p : H.frame.hexagon => √(d p.1) / (1 - p.1.2) := by unfold d; fun_prop (disch := exact n)
    exact Complex.equivRealProdCLM.symm.continuous.comp (a.prodMk b)

/-- The point of the closed hexagon with the given parameters. -/
def pointOf (x : Frame.Squares) : Piece H.native := H.klein.symm (H.frame.toHexagon x)

theorem project_pointOf (x) : project (H.pointOf x).1 = H.frame.map x := project_lift (H.frame.map x) (H.d_pos (H.frame.toHexagon x).2)

theorem pointOf_surjective : Function.Surjective H.pointOf := H.klein.symm.surjective.comp Set.rangeFactorization_surjective

theorem pointOf_cuff (i : Fin 3) (r : I) : (H.pointOf (.inl (i, r, 0))).1 = H.cuffPoint i r := by
  have e : project (H.cuffPoint i r) = H.frame.trap i r 0 := by
    obtain ⟨p, q⟩ := H.cuff_proj i r
    have c := H.coord_cuffPoint i r
    have t := p.ne'
    have q1 := congrArg Prod.fst q; have q2 := congrArg Prod.snd q
    simp only [project, c, vec]
    refine Prod.ext ?_ ?_ <;> dsimp only
    · rw [q1]; exact mul_div_cancel_left₀ _ t
    · rw [q2]; exact mul_div_cancel_left₀ _ t
  have : project (H.pointOf (.inl (i, r, 0))).1 = project (H.cuffPoint i r) := (H.project_pointOf _).trans e.symm
  rw [← lift_project (H.pointOf (.inl (i, r, 0))).1, ← lift_project (H.cuffPoint i r)]; congr 1

/-- The labelled sides of the closed hexagon in the parameters. -/
theorem pointOf_side (i : Fin 3) (x : Frame.Squares) : ((H.pointOf x).1 ∈ H.native.side (cuffIndex i) ↔ cuffCode i (Frame.code x)) ∧
    ((H.pointOf x).1 ∈ H.native.side (seamIndex i) ↔ seamCode (i + 1) (Frame.code x)) := by
  have t := (coord_time_pos (H.pointOf x).1).ne'
  have m := (H.pointOf x).2
  constructor
  · rw [HyperbolicPants.HexagonFaces.mem_side_iff, and_iff_right m, (H.native_line i).1, ← H.cuff_iff, ← H.project_pointOf, GeodesicLine.carrier, Set.mem_ofPred_eq, H.form_cuffLine]
    have p : (coord (H.pointOf x).1).2.2 * H.τ / sinh (H.a i) ≠ 0 := div_ne_zero (mul_ne_zero t H.τ_pos.ne') (sinh_pos_iff.mpr (H.pos i)).ne'
    rw [mul_eq_zero, or_iff_right p, sub_eq_zero]
  · rw [HyperbolicPants.HexagonFaces.mem_side_iff, and_iff_right m, (H.native_line i).2, ← H.seam_iff, ← H.project_pointOf, GeodesicLine.carrier, Set.mem_ofPred_eq, H.form_seamLine,
      mul_eq_zero, or_iff_right t, sub_eq_zero]

/-! ## The length map -/

variable (H' : HalfLengths)

/-- The length map between the closed hexagons. -/
def nativeMap : Piece H.native ≃ₜ Piece H'.native := (H.klein.trans (H.frame.lengthMap H'.frame)).trans H'.klein.symm

theorem nativeMap_apply (x : Frame.Squares) : H.nativeMap H' (H.pointOf x) = H'.pointOf x := by
  change H'.klein.symm (H.frame.lengthMap H'.frame (H.klein (H.klein.symm _))) = _
  rw [Homeomorph.apply_symm_apply]; exact congrArg _ (H.frame.lengthFun_apply H'.frame x)

theorem nativeMap_side (m : Fin 6) (z : Piece H.native) : (H.nativeMap H' z).1 ∈ H'.native.side m ↔ z.1 ∈ H.native.side m := by
  obtain ⟨x, rfl⟩ := H.pointOf_surjective z
  rw [nativeMap_apply]
  revert m
  rw [six]
  exact fun i => ⟨(H'.pointOf_side i x).1.trans (H.pointOf_side i x).1.symm, (H'.pointOf_side i x).2.trans (H.pointOf_side i x).2.symm⟩

/-- A point of cuff `i` has one arclength fraction, and the length map keeps it. -/
theorem nativeMap_cuff (i : Fin 3) {z : Piece H.native} (hz : z.1 ∈ H.native.side (cuffIndex i)) :
    ∃ r : I, z.1 = H.cuffPoint i r ∧ (H.nativeMap H' z).1 = H'.cuffPoint i r := by
  obtain ⟨x, rfl⟩ := H.pointOf_surjective z
  have h := (H.pointOf_side i x).1.mp hz
  have key : ∃ r : I, Frame.code x = Frame.code (.inl (i, r, 0)) := by
    rcases e : Frame.code x with c | ⟨j, r, v⟩
    · rw [e] at h; exact h.elim
    · rw [e] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨r, by simp [Frame.code]⟩
  obtain ⟨r, hr⟩ := key
  have e (K : HalfLengths) : K.pointOf x = K.pointOf (.inl (i, r, 0)) := congrArg K.klein.symm (Subtype.ext ((K.frame.map_eq_iff _ _).mpr hr))
  exact ⟨r, by rw [e H]; exact H.pointOf_cuff i r, by rw [nativeMap_apply, e H']; exact H'.pointOf_cuff i r⟩

theorem nativeMap_dist (i : Fin 3) {z w : Piece H.native} (hz : z.1 ∈ H.native.side (cuffIndex i)) (hw : w.1 ∈ H.native.side (cuffIndex i)) :
    dist (H.nativeMap H' z) (H.nativeMap H' w) = H'.a i / H.a i * dist z w := by
  obtain ⟨r, h1, h2⟩ := H.nativeMap_cuff H' i hz
  obtain ⟨s, k1, k2⟩ := H.nativeMap_cuff H' i hw
  have p := (H.pos i).ne'
  rw [Subtype.dist_eq, Subtype.dist_eq, h1, h2, k1, k2, H.dist_cuffPoint, H'.dist_cuffPoint]; field_simp

end HalfLengths

/-- **The length map between two closed right-angled hexagons of main** whose half-cuffs are at most `1.755`: a homeomorphism that keeps each
labelled side and multiplies the arclength of each cuff by the quotient of the lengths. -/
theorem exists_length_map (K K' : RightAngledHexagon) (h : ∀ i, K.length (cuffIndex i) ≤ 1.755) (h' : ∀ i, K'.length (cuffIndex i) ≤ 1.755) :
    ∃ L : Piece K ≃ₜ Piece K', (∀ m z, (L z).1 ∈ K'.side m ↔ z.1 ∈ K.side m) ∧ (∀ z, L z ∈ seamSet K' ↔ z ∈ seamSet K) ∧
      ∀ i z w, z.1 ∈ K.side (cuffIndex i) → w.1 ∈ K.side (cuffIndex i) →
        dist (L z) (L w) = K'.length (cuffIndex i) / K.length (cuffIndex i) * dist z w := by
  let H : HalfLengths := ⟨fun i => K.length (cuffIndex i), fun i => K.length_pos _, h⟩
  let H' : HalfLengths := ⟨fun i => K'.length (cuffIndex i), fun i => K'.length_pos _, h'⟩
  obtain ⟨e, he⟩ := HyperbolicPants.HexagonTransport.exists_piece_isometry K H.native fun i => (H.native_length i).symm
  obtain ⟨e', he'⟩ := HyperbolicPants.HexagonTransport.exists_piece_isometry H'.native K' fun i => H'.native_length i
  have side (m) (z : Piece K) : (e' (H.nativeMap H' (e z))).1 ∈ K'.side m ↔ z.1 ∈ K.side m :=
    (he' m _).trans ((H.nativeMap_side H' m _).trans (he m z))
  refine ⟨(e.toHomeomorph.trans (H.nativeMap H')).trans e'.toHomeomorph, side, fun z => ?_, fun i z w hz hw => ?_⟩
  · simp only [seamSet, seams, Set.mem_preimage, Set.mem_iUnion]; exact exists_congr fun i => side _ z
  · change dist (e' (H.nativeMap H' (e z))) (e' (H.nativeMap H' (e w))) = _
    rw [e'.dist_eq, H.nativeMap_dist H' i ((he _ _).mpr hz) ((he _ _).mpr hw), e.dist_eq]

end Bolza.PaperSkeleton.IntegratedChart.LengthMap

#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.seam_iff
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.cuff_iff
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.native
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.native_length
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.mem_region
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.klein
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.pointOf_side
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.nativeMap_side
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.nativeMap_dist
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.exists_length_map
