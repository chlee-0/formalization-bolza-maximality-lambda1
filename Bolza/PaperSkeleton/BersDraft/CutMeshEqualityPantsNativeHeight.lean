/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinementBoundary
public import Bolza.PaperSkeleton.BersDraft.CutMeshTriangleCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeHeight

open Set
open ThinPartFermi (Plane)
open ThinPartNativeHalfspaces ThinPartFanTriangles ThinPartFanMeasure ThinPartTriangleSquare
open CutMeshTriangleCoordinates CutMeshEqualityPantsNativeRefinement
open CutMeshEqualityPantsNativeMidpoint
open HyperellipticMidpoint
open scoped UpperHalfPlane

def vertexSet (T : NativeTriangle) : Set ℍ := {T.x, T.y, T.z}

structure Height where
  value : ℍ → ℝ
  barycentric : ∀ (x y z w : ℍ) (s t : ℝ),
    coordinates w = faceAffine x y z (s, t) →
      value w = (1 - s - t) * value x + s * value y + t * value z

def Height.zeroSet (H : Height) : Set ℍ := {w | H.value w = 0}

def height (T : NativeTriangle) (a b c : ℝ) : Height where
  value w := let v := faceWeights T.x T.y T.z (coordinates w)
             a + (b - a) * v.1 + (c - a) * v.2
  barycentric x y z w s t hw := by
    simp only [hw, faceWeights, faceAffine, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, div_eq_mul_inv]
    ring

theorem height_vertices (T : NativeTriangle) (h : determinant T.x T.y T.z ≠ 0)
    (a b c : ℝ) :
    (height T a b c).value T.x = a ∧ (height T a b c).value T.y = b ∧
      (height T a b c).value T.z = c := by
  have hx : faceAffine T.x T.y T.z (0, 0) = coordinates T.x := by simp [faceAffine]
  have hy : faceAffine T.x T.y T.z (1, 0) = coordinates T.y := by simp [faceAffine]
  have hz : faceAffine T.x T.y T.z (0, 1) = coordinates T.z := by simp [faceAffine]
  constructor
  · simp only [height, ← hx, faceWeights_affine _ _ _ h]
    ring
  constructor
  · simp only [height, ← hy, faceWeights_affine _ _ _ h]
    ring
  · simp only [height, ← hz, faceWeights_affine _ _ _ h]
    ring

theorem spoke_left (p q : ℍ) : p ∈ spoke p q :=
  (spoke_mem_iff _ _ _).mpr (left_mem_segment ℝ _ _)

theorem spoke_right (p q : ℍ) : q ∈ spoke p q :=
  (spoke_mem_iff _ _ _).mpr (right_mem_segment ℝ _ _)

theorem height_spoke {H : Height} {x y w : ℍ} {t : ℝ}
    (ht : coordinates w = (1 - t) • coordinates x + t • coordinates y) :
    H.value w = (1 - t) * H.value x + t * H.value y := by
  simpa only [sub_zero, zero_mul, add_zero] using
    H.barycentric x y x w t 0 (by simpa [faceAffine] using ht)

theorem height_midpoint (H : Height) (x y : ℍ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      H.value (midpoint x y) = (1 - t) * H.value x + t * H.value y := by
  obtain ⟨t, ht, ht', he⟩ := midpoint_affine x y
  exact ⟨t, ht, ht', height_spoke he⟩

def Height.negated (H : Height) : Height where
  value w := -H.value w
  barycentric x y z w s t hw := by rw [H.barycentric x y z w s t hw]; ring

theorem triangle_height_nonneg (T : NativeTriangle) (H : Height)
    (hx : 0 ≤ H.value T.x) (hy : 0 ≤ H.value T.y) (hz : 0 ≤ H.value T.z) :
    ∀ w ∈ T.region, 0 ≤ H.value w := by
  rintro w ⟨s, t, hs, ht, hst, he⟩
  rw [H.barycentric T.x T.y T.z w s t he]
  exact add_nonneg (add_nonneg (mul_nonneg (by linarith only [hst]) hx) (mul_nonneg hs hy))
    (mul_nonneg ht hz)

private theorem zero_terms {H : Height} {T : NativeTriangle} {w : ℍ}
    (hx : 0 ≤ H.value T.x) (hy : 0 ≤ H.value T.y) (hz : 0 ≤ H.value T.z)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≤ 1)
    (he : coordinates w = faceAffine T.x T.y T.z (s, t)) (hw : H.value w = 0) :
    (1 - s - t) * H.value T.x = 0 ∧ s * H.value T.y = 0 ∧ t * H.value T.z = 0 := by
  rw [H.barycentric T.x T.y T.z w s t he] at hw
  have h₀ := mul_nonneg (show 0 ≤ 1 - s - t by linarith only [hst]) hx
  have h₁ := mul_nonneg hs hy
  have h₂ := mul_nonneg ht hz
  exact ⟨by linarith only [hw, h₀, h₁, h₂], by linarith only [hw, h₀, h₁, h₂],
    by linarith only [hw, h₀, h₁, h₂]⟩

theorem triangle_zero_empty (T : NativeTriangle) (H : Height)
    (hx : 0 < H.value T.x) (hy : 0 < H.value T.y) (hz : 0 < H.value T.z) :
    T.region ∩ H.zeroSet = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro w ⟨⟨s, t, hs, ht, hst, he⟩, hw⟩
  obtain ⟨h₀, h₁, h₂⟩ := zero_terms (T := T) hx.le hy.le hz.le hs ht hst he hw
  have ha := (mul_eq_zero.mp h₀).resolve_right hx.ne'
  have hb := (mul_eq_zero.mp h₁).resolve_right hy.ne'
  have hc := (mul_eq_zero.mp h₂).resolve_right hz.ne'
  linarith only [ha, hb, hc]

theorem triangle_zero_first (T : NativeTriangle) (H : Height)
    (hx : H.value T.x = 0) (hy : 0 < H.value T.y) (hz : 0 < H.value T.z) :
    T.region ∩ H.zeroSet = {T.x} := by
  ext w
  constructor
  · rintro ⟨⟨s, t, hs, ht, hst, he⟩, hw⟩
    obtain ⟨_, h₁, h₂⟩ := zero_terms (T := T) hx.ge hy.le hz.le hs ht hst he hw
    have hb := (mul_eq_zero.mp h₁).resolve_right hy.ne'
    have hc := (mul_eq_zero.mp h₂).resolve_right hz.ne'
    exact mem_singleton_iff.mpr (coordinates_injective (by simpa [hb, hc] using he))
  · rintro hw
    obtain rfl := mem_singleton_iff.mp hw
    exact ⟨T.vertices_mem.1, hx⟩

theorem triangle_zero_side (T : NativeTriangle) (H : Height)
    (hx : H.value T.x = 0) (hy : H.value T.y = 0) (hz : 0 < H.value T.z) :
    T.region ∩ H.zeroSet = spoke T.x T.y := by
  ext w
  constructor
  · rintro ⟨⟨s, t, hs, ht, hst, he⟩, hw⟩
    obtain ⟨_, _, h₂⟩ := zero_terms (T := T) hx.ge hy.ge hz.le hs ht hst he hw
    have hc := (mul_eq_zero.mp h₂).resolve_right hz.ne'
    exact ⟨s, hs, by simpa [hc] using hst, by simpa only [hc, sub_zero, zero_smul, add_zero] using he⟩
  · rintro ⟨t, ht, ht', he⟩
    refine ⟨⟨t, 0, ht, le_rfl, by simpa using ht', by simpa using he⟩, ?_⟩
    change H.value w = 0
    simp only [height_spoke (H := H) he, hx, hy, mul_zero, add_zero]

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeHeight
