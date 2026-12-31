/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.OctagonTriangleInteriors

/-! Compactness and the boundary equations of the reflected arithmetic interior. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.OctagonReflectedClosure

open Set Topology
open scoped UpperHalfPlane
open TauCeti.UpperHalfPlane (imaginaryAxisReflection imaginaryAxisReflection_re imaginaryAxisReflection_im)
open R2EOctagonBelyiSide.SectorReflection (mirror mirror_re mirror_im)
open R2AOctagonGenerators.MatrixBase (a u)
open SpectralTrace.BolzaTriangleGeometryBase (edgeHeight edgeHeight_sq)
open SpectralTrace.BolzaTriangleGeometryChamber (chamber)
open OctagonTriangleInteriors (reflectedRegion mem_reflectedRegion_iff)

private theorem mirror_eq (z : ℍ) : mirror z = imaginaryAxisReflection z := by
  apply UpperHalfPlane.ext_re_im
  · exact (imaginaryAxisReflection_re z).symm
  · exact (imaginaryAxisReflection_im z).symm

theorem mirror_continuous : Continuous mirror := by
  exact imaginaryAxisReflection.continuous.congr fun z => (mirror_eq z).symm

theorem reflectedRegion_open : IsOpen reflectedRegion := by
  have h : reflectedRegion = mirror ⁻¹' KleinOctagonMirrors.region :=
    Set.ext mem_reflectedRegion_iff
  rw [h, KleinOctagonMirrorInterior.region_eq_interior]
  exact isOpen_interior.preimage mirror_continuous

theorem closure_compact : IsCompact (closure reflectedRegion) := by
  have hk : IsCompact (mirror '' chamber.carrier) :=
    chamber.isCompact_carrier.image mirror_continuous
  apply hk.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hk.isClosed
  exact image_mono (by rw [KleinOctagonMirrorInterior.region_eq_interior]; exact interior_subset)

private theorem reflected_inequalities (z : ℍ) : z ∈ reflectedRegion ↔
    z.re < 0 ∧ -(2 * a * z.re) < Complex.normSq (z : ℂ) - 1 ∧
      Complex.normSq (z : ℂ) < u := by
  rw [mem_reflectedRegion_iff]
  change (0 < (mirror z).re ∧ 2 * a * (mirror z).re <
    Complex.normSq (mirror z : ℂ) - 1 ∧ Complex.normSq (mirror z : ℂ) < edgeHeight ^ 2) ↔ _
  have hn : Complex.normSq (mirror z : ℂ) = Complex.normSq (z : ℂ) := by
    simp only [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
      mirror_re, mirror_im]
    ring
  rw [mirror_re, hn, edgeHeight_sq, mul_neg, neg_pos]

/-- Every point in the closure outside the open triangle lies on one of its
three exact arithmetic walls. -/
theorem wall_of_mem_closure {z : ℍ} (hz : z ∈ closure reflectedRegion)
    (ho : z ∉ reflectedRegion) :
    z.re = 0 ∨ 2 * z.re = -(Real.sqrt 2 - 1) * (Complex.normSq (z : ℂ) - 1) ∨
      Complex.normSq (z : ℂ) = u := by
  let n (w : ℍ) := Complex.normSq (w : ℂ)
  have hn : Continuous n := Complex.continuous_normSq.comp UpperHalfPlane.continuous_coe
  have hr : Continuous (fun w : ℍ => w.re) := UpperHalfPlane.continuous_re
  have hweak : closure reflectedRegion ⊆
      {w : ℍ | w.re ≤ 0 ∧ -(2 * a * w.re) ≤ n w - 1 ∧ n w ≤ u} := by
    apply closure_minimal
    · intro w hw
      obtain ⟨h₁, h₂, h₃⟩ := (reflected_inequalities w).mp hw
      exact ⟨h₁.le, h₂.le, h₃.le⟩
    · exact (isClosed_le hr continuous_const).inter
        ((isClosed_le ((continuous_const.mul hr).neg) (hn.sub continuous_const)).inter
          (isClosed_le hn continuous_const))
  obtain ⟨h₁, h₂, h₃⟩ := hweak hz
  rcases h₁.lt_or_eq with h₁ | h₁
  · rcases h₂.lt_or_eq with h₂ | h₂
    · rcases h₃.lt_or_eq with h₃ | h₃
      · exact (ho ((reflected_inequalities z).mpr ⟨h₁, h₂, h₃⟩)).elim
      · exact Or.inr (Or.inr h₃)
    · have hχ : (Real.sqrt 2 - 1) * a = 1 := by
        have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
        unfold a
        nlinarith only [hsq]
      right
      left
      calc
        2 * z.re = -(Real.sqrt 2 - 1) * (-(2 * a * z.re)) := by
          linear_combination (-2 * z.re) * hχ
        _ = _ := by rw [h₂]
  · exact Or.inl h₁

end Bolza.KYBall.OctagonReflectedClosure

#print axioms Bolza.KYBall.OctagonReflectedClosure.reflectedRegion_open
#print axioms Bolza.KYBall.OctagonReflectedClosure.closure_compact
#print axioms Bolza.KYBall.OctagonReflectedClosure.wall_of_mem_closure
