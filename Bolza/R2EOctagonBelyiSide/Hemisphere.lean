/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.SectorDisk
public import Bolza.SphereMarking
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Signed hemisphere coordinates on the two halves of the closed sector. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.Hemisphere

open Metric Set Topology
open scoped UpperHalfPlane
open Bolza.R2EOctagonBelyiSide.SectorDisk
open Bolza.R2EOctagonBelyiSide.TriangleSector (doubledSector)
open Bolza.SphereMarking (Ambient Sphere)

def height (w : closedBall (0 : ℂ) 1) : ℝ := Real.sqrt (1 - ‖(w : ℂ)‖ ^ 2)

theorem height_nonneg (w : closedBall (0 : ℂ) 1) : 0 ≤ height w :=
  Real.sqrt_nonneg _

private theorem norm_sq_le_one (w : closedBall (0 : ℂ) 1) : ‖(w : ℂ)‖ ^ 2 ≤ 1 := by
  simpa only [one_pow] using
    (sq_le_sq₀ (norm_nonneg (w : ℂ)) zero_le_one).mpr (mem_closedBall_zero_iff.mp w.property)

theorem height_sq (w : closedBall (0 : ℂ) 1) : height w ^ 2 = 1 - ‖(w : ℂ)‖ ^ 2 :=
  Real.sq_sqrt (sub_nonneg.mpr (norm_sq_le_one w))

theorem height_zero_iff (w : closedBall (0 : ℂ) 1) :
    height w = 0 ↔ (w : ℂ) ∈ sphere 0 1 := by
  rw [mem_sphere_zero_iff_norm]
  constructor
  · intro h
    have he := height_sq w
    rw [h, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at he
    apply (sq_eq_sq₀ (norm_nonneg (w : ℂ)) zero_le_one).mp
    linarith only [he]
  · intro h
    simp only [height, h, one_pow, sub_self, Real.sqrt_zero]

theorem height_continuous : Continuous height := by
  have hn : Continuous (fun w : closedBall (0 : ℂ) 1 => ‖(w : ℂ)‖) :=
    continuous_norm.comp IsEmbedding.subtypeVal.continuous
  exact Real.continuous_sqrt.comp (continuous_const.sub (hn.pow 2))

def signedHeight (z : doubledSector) : ℝ :=
  if 0 ≤ (z : ℍ).re then height (toDisk z) else -height (toDisk z)

theorem signedHeight_of_nonneg {z : doubledSector} (hz : 0 ≤ (z : ℍ).re) :
    signedHeight z = height (toDisk z) := if_pos hz

theorem signedHeight_of_nonpos {z : doubledSector} (hz : (z : ℍ).re ≤ 0) :
    signedHeight z = -height (toDisk z) := by
  rcases lt_or_eq_of_le hz with hlt | he
  · exact if_neg (not_le_of_gt hlt)
  · have h0 := (height_zero_iff (toDisk z)).mpr ((toDisk_circle_iff z).mpr (Or.inl he))
    simp only [signedHeight, h0, neg_zero, ite_self]

theorem signedHeight_sq (z : doubledSector) :
    signedHeight z ^ 2 = 1 - ‖(toDisk z : ℂ)‖ ^ 2 := by
  unfold signedHeight
  split <;> simp only [neg_sq, height_sq]

theorem signedHeight_continuous : Continuous signedHeight := by
  have hR : Continuous (fun z : doubledSector => (z : ℍ).re) :=
    UpperHalfPlane.continuous_re.comp IsEmbedding.subtypeVal.continuous
  have hh := height_continuous.comp toDisk_continuous
  refine Continuous.if_le hh hh.neg continuous_const hR fun z he => ?_
  have hz := (height_zero_iff (toDisk z)).mpr ((toDisk_circle_iff z).mpr (Or.inl he.symm))
  change height (toDisk z) = -height (toDisk z)
  rw [hz, neg_zero]

def vector (z : doubledSector) : Ambient :=
  WithLp.toLp 2 ![(toDisk z : ℂ).re, (toDisk z : ℂ).im, signedHeight z]

theorem vector_norm (z : doubledSector) : ‖vector z‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [vector, Fin.sum_univ_three, signedHeight_sq, Complex.sq_norm, Complex.normSq_apply] <;> ring

def point (z : doubledSector) : Sphere := ⟨vector z, mem_sphere_zero_iff_norm.mpr (vector_norm z)⟩

@[simp] theorem point_re (z : doubledSector) : (point z : Ambient) 0 = (toDisk z : ℂ).re := rfl
@[simp] theorem point_im (z : doubledSector) : (point z : Ambient) 1 = (toDisk z : ℂ).im := rfl
@[simp] theorem point_height (z : doubledSector) : (point z : Ambient) 2 = signedHeight z := rfl

theorem point_eq_of_coords {z : doubledSector} {q : Sphere}
    (hr : (toDisk z : ℂ).re = (q : Ambient) 0)
    (hi : (toDisk z : ℂ).im = (q : Ambient) 1)
    (hh : signedHeight z = (q : Ambient) 2) : point z = q := by
  apply Subtype.ext
  ext j
  fin_cases j
  · exact hr
  · exact hi
  · exact hh

theorem signedHeight_eq_zero_of_height_eq_zero {z : doubledSector} (h : height (toDisk z) = 0) :
    signedHeight z = 0 := by
  simp only [signedHeight, h, neg_zero, ite_self]

theorem point_continuous : Continuous point := by
  have hc : Continuous (fun z : doubledSector => (toDisk z : ℂ)) :=
    IsEmbedding.subtypeVal.continuous.comp toDisk_continuous
  have hl : Continuous (fun z : doubledSector =>
      (![ (toDisk z : ℂ).re, (toDisk z : ℂ).im, signedHeight z] : Fin 3 → ℝ)) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact Complex.continuous_re.comp hc
    · exact Complex.continuous_im.comp hc
    · exact signedHeight_continuous
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp hl).subtype_mk _

end Bolza.R2EOctagonBelyiSide.Hemisphere
