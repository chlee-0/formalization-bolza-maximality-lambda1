/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeMarkedInverseCenter
import Bolza.R2EOctagonBelyiSide.CenterRotation
import Bolza.R2EOctagonBelyiSide.CayleyRotation
import Bolza.H0QuadraticSections

/-! The physical disk readout in the finite zero chart is odd.
The negative disk coordinate acts by the actual hyperelliptic
involution, which negates the ramified chart parameter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KYNativeZCenterOdd

open Filter Set Topology GluedCurve
open scoped UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open R2EOctagonBelyiSide.Points (center)
open R2EOctagonBelyiSide.CenterRotation (cayley_center_generator)
open R2EOctagonBelyiSide.CayleyRotation (cayley_multiplier_pow toDisk_fromDisk toDisk_injective)
open ThinPartCayleySchwarz (toDisk fromDisk)
open NativeMarkedClosedChamber (CenterMark)
open NativeMarkedDiskCoframe (diskMap)
open NativeMarkedInverseCenter (diskMap_center)
open NativeMarkedInverseContinuation (diskMap_complex)
open OctagonMarkedInterior (point)
open OctagonFirstSheetImage (point_rotation)
open H0QuadraticSectionsPrepared (deck_point deck_parameters deckKind deckCoord)

local notation "rot" => R2EOctagonBelyiSide.Action.rotation
local notation "zeroChart" => CurveAtlas.chart false CurveAtlas.Kind.zero

private theorem toDisk_fourth_turn (w : ℍ) :
    toDisk UpperHalfPlane.I ((rot ^ 4) w) = -toDisk UpperHalfPlane.I w := by
  let z : ℂ := Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)
  have h (z₀ : ℍ) : toDisk center (rot z₀) = z * toDisk center z₀ :=
    cayley_center_generator z₀
  have hpow : z ^ 4 = (-1 : ℂ) := by
    change Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) ^ 4 = _
    rw [← Complex.exp_natCast_mul]
    convert Complex.exp_pi_mul_I using 2
    push_cast
    <;> ring
  have hturn := cayley_multiplier_pow rot center z h 4 w
  rw [hpow, neg_one_mul] at hturn
  exact hturn

private theorem diskMap_negative (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ)
    (he : e = 1 ∨ e = rot ^ 4) {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    diskMap G F e (-ζ) = GlobalReciprocal.hyperelliptic (diskMap G F e ζ) := by
  let I₀ := UpperHalfPlane.I
  have hFrom : fromDisk I₀ (-ζ) = (rot ^ 4) (fromDisk I₀ ζ) := by
    apply toDisk_injective I₀
    change toDisk UpperHalfPlane.I (fromDisk I₀ (-ζ)) =
      toDisk UpperHalfPlane.I ((rot ^ 4) (fromDisk I₀ ζ))
    rw [toDisk_fourth_turn, toDisk_fromDisk I₀ hζ,
      toDisk_fromDisk I₀ (by simpa only [norm_neg] using hζ)]
  have hComm (z : ℍ) : e ((rot ^ 4) z) = (rot ^ 4) (e z) := by
    rcases he with rfl | rfl
    · simp
    · rfl
  change point G F (e (fromDisk I₀ (-ζ))) =
    GlobalReciprocal.hyperelliptic (point G F (e (fromDisk I₀ ζ)))
  rw [hFrom, hComm, point_rotation]

/-- Both marked first-sheet lifts have the odd readout germ at the
coordinate center. -/
theorem marked_center_odd (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ)
    (hc : CenterMark F) (he : e = 1 ∨ e = rot ^ 4) :
    (fun ζ => zeroChart (diskMap G F e (-ζ))) =ᶠ[𝓝 (0 : ℂ)]
      (fun ζ => -zeroChart (diskMap G F e ζ)) := by
  have hIn : (0 : ℂ) ∈ (zeroChart).target := by
    rw [CurveAtlas.chart_target]
    exact BranchChart.zero_in_domain
  have hAt : diskMap G F e 0 ∈ (zeroChart).source := by
    rw [diskMap_center G F e hc he]
    exact (zeroChart).map_target hIn
  have hNorm : ‖(0 : ℂ)‖ < 1 := by norm_num
  have hNear := (diskMap_complex G F e hNorm he).continuousAt.eventually
    ((zeroChart).open_source.mem_nhds hAt)
  filter_upwards [hNear, (isOpen_lt continuous_norm continuous_const).mem_nhds hNorm] with ζ hSrc hζ
  let u := zeroChart (diskMap G F e ζ)
  have hu : u ∈ CurveAtlas.parameters .zero := by
    have hu' := (zeroChart).map_source hSrc
    rwa [CurveAtlas.chart_target] at hu'
  have hNeg : -u ∈ (zeroChart).target := by
    rw [CurveAtlas.chart_target]
    change -u ∈ CurveAtlas.parameters .zero
    simpa only [deckCoord, deckKind] using deck_parameters .zero u hu
  have hDeck : GlobalReciprocal.hyperelliptic (diskMap G F e ζ) = (zeroChart).symm (-u) := by
    simpa only [u, (zeroChart).left_inv hSrc, deckKind, deckCoord] using deck_point false .zero u hu
  rw [diskMap_negative G F e he hζ, hDeck, (zeroChart).right_inv hNeg]

end Bolza.KYBall.KYNativeZCenterOdd

#print axioms Bolza.KYBall.KYNativeZCenterOdd.marked_center_odd
