/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2TriangleMap.HalfSector
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-! The planar Riemann domain in the original complex upper-half-plane coordinate. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace Bolza.R2TriangleMap.PlanarDomain

open Metric Set Topology
open scoped UpperHalfPlane
open Bolza.R2AOctagonGenerators.MatrixBase (u)
open Bolza.R2EOctagonBelyiSide.CompactBisectors (modulusSq)
open Bolza.R2EOctagonBelyiSide.SectorMirrorGluing (boundary)
open Bolza.R2EOctagonBelyiSide.TriangleSector (doubledSector)
open Bolza.R2TriangleMap.HalfSector

def openTriangle : Set ℂ :=
  {z | 0 < z.im ∧ 0 < z.re ∧
    2 * z.re < (Real.sqrt 2 - 1) * (Complex.normSq z - 1) ∧ Complex.normSq z < u ^ 2}

theorem isOpen_openTriangle : IsOpen openTriangle :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt (continuous_const.mul Complex.continuous_re)
        (continuous_const.mul (Complex.continuous_normSq.sub continuous_const))).inter
        (isOpen_lt Complex.continuous_normSq continuous_const)))

theorem mem_positiveHalf_of_openTriangle {z : ℍ} (hz : (z : ℂ) ∈ openTriangle) :
    z ∈ positiveHalf := by
  have hr : 0 < z.re := hz.2.1
  refine ⟨⟨?_, hz.2.2.2.le⟩, hr.le⟩
  change |2 * z.re| ≤ _
  rw [abs_of_nonneg (mul_nonneg (by norm_num) hr.le)]
  exact hz.2.2.1.le

theorem mem_openTriangle_iff (z : positiveHalf) :
    ((z : ℍ) : ℂ) ∈ openTriangle ↔
      (positiveDiskHomeomorph z : ℂ) ∈ ball (0 : ℂ) 1 := by
  have hz : (z : ℍ) ∈ doubledSector := z.property.1
  have hr : 0 ≤ (z : ℍ).re := z.property.2
  have hA : |2 * (z : ℍ).re| ≤ (Real.sqrt 2 - 1) * (modulusSq (z : ℍ) - 1) := hz.1
  have hB : modulusSq (z : ℍ) ≤ u ^ 2 := hz.2
  have ha : |2 * (z : ℍ).re| = 2 * (z : ℍ).re := abs_of_nonneg (mul_nonneg (by norm_num) hr)
  have hnorm : ‖(positiveDiskHomeomorph z : ℂ)‖ ≤ 1 :=
    mem_closedBall_zero_iff.mp (positiveDiskHomeomorph z).property
  have hball : (positiveDiskHomeomorph z : ℂ) ∈ ball (0 : ℂ) 1 ↔
      (positiveDiskHomeomorph z : ℂ) ∉ sphere (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm]
    exact ⟨fun h => h.ne, lt_of_le_of_ne hnorm⟩
  rw [hball, positiveDiskHomeomorph_circle_iff]
  change (0 < (z : ℍ).im ∧ 0 < (z : ℍ).re ∧
    2 * (z : ℍ).re < (Real.sqrt 2 - 1) * (modulusSq (z : ℍ) - 1) ∧
    modulusSq (z : ℍ) < u ^ 2) ↔ ¬((z : ℍ).re = 0 ∨ boundary (z : ℍ))
  rw [boundary, ha, not_or, not_or]
  rw [ha] at hA
  exact ⟨fun ⟨_, hr', ha', hb'⟩ => ⟨hr'.ne', ha'.ne, hb'.ne⟩,
    fun ⟨hr', ha', hb'⟩ => ⟨(z : ℍ).im_pos, lt_of_le_of_ne hr (fun h => hr' h.symm),
      lt_of_le_of_ne hA ha', lt_of_le_of_ne hB hb'⟩⟩

private theorem openTriangle_image :
    (fun z : positiveHalf => ((z : ℍ) : ℂ)) ''
        (positiveDiskHomeomorph ⁻¹' (Subtype.val ⁻¹' ball (0 : ℂ) 1)) = openTriangle := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (mem_openTriangle_iff w).mpr hw
  · intro hz
    have hi : 0 < z.im := hz.1
    let w : ℍ := ⟨z, hi⟩
    have hhalf : w ∈ positiveHalf := mem_positiveHalf_of_openTriangle hz
    exact ⟨⟨w, hhalf⟩, (mem_openTriangle_iff ⟨w, hhalf⟩).mp hz, rfl⟩

theorem isSimplyConnected_openTriangle : IsSimplyConnected openTriangle := by
  let B : Set ℂ := ball (0 : ℂ) 1
  have hb : IsSimplyConnected B := by
    letI contractibleBall : ContractibleSpace B :=
      (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self zero_lt_one⟩
    exact SimplyConnectedSpace.ofContractible B
  have hB : (Subtype.val : ClosedDisk → ℂ) '' (Subtype.val ⁻¹' B) = B := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hz
      exact ⟨⟨z, ball_subset_closedBall hz⟩, hz, rfl⟩
  have hC : IsSimplyConnected ((Subtype.val : ClosedDisk → ℂ) ⁻¹' B) := by
    apply (IsEmbedding.subtypeVal.isSimplyConnected_image).mp
    rwa [hB]
  have hIncl : IsEmbedding (Subtype.val : positiveHalf → ℍ) := IsEmbedding.subtypeVal
  rw [← openTriangle_image]
  exact ((UpperHalfPlane.isEmbedding_coe.comp hIncl).isSimplyConnected_image).mpr
    ((positiveDiskHomeomorph.isSimplyConnected_preimage).mpr hC)

theorem openTriangle_ne_univ : openTriangle ≠ univ := by
  intro he
  have hz : (0 : ℂ) ∈ openTriangle := he.symm ▸ mem_univ 0
  exact (lt_irrefl (0 : ℝ)) hz.1

end Bolza.R2TriangleMap.PlanarDomain
