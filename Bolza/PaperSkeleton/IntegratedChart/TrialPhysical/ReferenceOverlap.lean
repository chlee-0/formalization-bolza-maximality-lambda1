/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.SquareValue

/-! The trial values agree on coincident parameters of a single reference
hexagon. The inner edge correction vanishes and the triangle uses only
the reference Klein point, including at its collapsed parameter edge. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.ReferenceOverlap

open PaperSkeleton.Theta (Triple)
open KYFiniteReplay.Basic (Trial)
open KYFiniteReplay.Analytic (Basis)
open LengthMap (Frame HalfLengths bolza bolza_len)
open LengthMap.Program (ref Z)
open TrialRows (basisJet)
open SquareValue (atSquare value)
open scoped BigOperators

open private extension polynomialJet φ evenMode oddMode
  from Bolza.PaperSkeleton.IntegratedChart.TrialRows

private def coords : Frame.Squares → TrialRows.Piece × TrialRows.Plane
  | .inl (i, r, v) => (some i, (r, v))
  | .inr (r, v) => (none, (r, v))

private theorem map_coords (H : HalfLengths) (x : Frame.Squares) :
    H.Z (coords x).1 (coords x).2 = H.frame.map x := by
  rcases x with ⟨i, r, v⟩ | ⟨r, v⟩ <;> rfl

private theorem program_point_eq {x y : Frame.Squares}
    (h : Frame.code x = Frame.code y) :
    Z ref (coords x).1 (coords x).2 = Z ref (coords y).1 (coords y).2 := by
  obtain ⟨α, β, _, hZ⟩ := bolza.charts
  rw [← bolza_len, (hZ _ _).2.2, (hZ _ _).2.2, map_coords, map_coords,
    (bolza.frame.map_eq_iff x y).mpr h]

private theorem eq_trap_of_code {x : Frame.Squares} {p : Fin 3 × unitInterval × unitInterval}
    (h : Frame.code x = .inr p) : x = .inl p := by
  classical
  rcases x with ⟨i, r, v⟩ | ⟨r, v⟩
  · by_cases hv : v = 1
    · simp [Frame.code, hv] at h
    · simp only [Frame.code, hv, if_false, Sum.inr.injEq] at h
      exact congrArg Sum.inl h
  · simp [Frame.code] at h

private theorem core_of_code {x : Frame.Squares} {c : Fin 3 → ℝ}
    (h : Frame.code x = .inl c) (i : Fin 3) (hi : (coords x).1 = some i) :
    (coords x).2.2 = 1 := by
  classical
  rcases x with ⟨j, r, v⟩ | ⟨r, v⟩
  · by_cases hv : v = 1
    · change (v : ℝ) = 1
      exact congrArg Subtype.val hv
    · simp [Frame.code, hv] at h
  · simp [coords] at hi

private theorem extension_core
    (U : TrialRows.Plane → ℝ) (trace traceDeriv : Fin 3 → ℝ → ℝ)
    (s : TrialRows.Piece) (p : TrialRows.Plane) (hp : ∀ i, s = some i → p.2 = 1) :
    (extension U trace traceDeriv s p).1 = U (Z ref s p) := by
  cases s with
  | none => rfl
  | some i =>
    have h := hp i rfl
    simp only [extension, h, sub_self, zero_pow (by norm_num : (3 : ℕ) ≠ 0),
      zero_mul, add_zero, polynomialJet]

private theorem basis_core_eq (x y : Frame.Squares)
    (hx : ∀ i, (coords x).1 = some i → (coords x).2.2 = 1)
    (hy : ∀ i, (coords y).1 = some i → (coords y).2.2 = 1)
    (hZ : Z ref (coords x).1 (coords x).2 = Z ref (coords y).1 (coords y).2)
    (k : Basis) :
    (basisJet (coords x).1 (coords x).2 k).1 = (basisJet (coords y).1 (coords y).2 k).1 := by
  cases k with
  | inl i =>
    simp only [basisJet]
    split_ifs <;> simp only [Prod.smul_fst, Prod.fst_sub, φ, evenMode,
      extension_core _ _ _ _ _ hx, extension_core _ _ _ _ _ hy, hZ]
  | inr i =>
    simp only [basisJet, Prod.smul_fst, oddMode,
      extension_core _ _ _ _ _ hx, extension_core _ _ _ _ _ hy, hZ]

private theorem atSquare_coords (u : Triple) (z : Trial) (b : Bool) (x : Frame.Squares) :
    atSquare u z b x = value u z b (coords x).1 (coords x).2 := by
  rcases x with ⟨i, r, v⟩ | ⟨r, v⟩ <;> rfl

/-- The actual columns respect the identifications of the four squares
on each sheet of the reference hexagon. -/
theorem atSquare_eq_of_code (u : Triple) (z : Trial) (b : Bool) {x y : Frame.Squares}
    (h : Frame.code x = Frame.code y) : atSquare u z b x = atSquare u z b y := by
  classical
  cases hx : Frame.code x with
  | inl c =>
    have hy : Frame.code y = .inl c := h.symm.trans hx
    have hk := basis_core_eq x y (core_of_code hx) (core_of_code hy) (program_point_eq h)
    simp only [atSquare_coords, value, hk]
  | inr p =>
    exact congrArg (atSquare u z b)
      ((eq_trap_of_code hx).trans (eq_trap_of_code (h.symm.trans hx)).symm)

/-- Define the field on each actual reference hexagon. -/
def onHex (u : Triple) (z : Trial) (b : Bool) (p : HyperbolicPants.Gluing.Piece bolza.native) : ℝ :=
  atSquare u z b (bolza.pointOf_surjective p).choose

theorem onHex_square (u : Triple) (z : Trial) (b : Bool) (x : Frame.Squares) :
    onHex u z b (bolza.pointOf x) = atSquare u z b x := by
  let h := bolza.pointOf_surjective (bolza.pointOf x)
  have hx : bolza.frame.map h.choose = bolza.frame.map x := by
    rw [← bolza.project_pointOf, h.choose_spec, bolza.project_pointOf]
  exact atSquare_eq_of_code u z b ((bolza.frame.map_eq_iff _ _).mp hx)

end Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.ReferenceOverlap
