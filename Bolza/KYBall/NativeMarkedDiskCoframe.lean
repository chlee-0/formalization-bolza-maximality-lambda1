/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeMarkedTrialC1
import Bolza.KYBall.OctagonTriangleArea
import Batteries.Tactic.OpenPrivate

/-! Full disk-coframe derivatives of the actual marked degree-52 trial. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeMarkedDiskCoframe

open Complex Filter GluedCurve Set Topology
open scoped ComplexConjugate ContDiff UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open ThinPartFermi (Plane)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeMarkedClosedChamber (CenterMark MidpointMark)
open OctagonMarkedInterior (point)
open OctagonTriangleInteriors (reflectedRegion)
open OctagonTrialFold (extend)
open NativeMarkedTrialC1 (trial)
open NativeMarkedTrialClosedFold (referenceColumns folded_at_motion)
open KleinDiskCoframe (diskPoint diskToKlein fullCoframe fullCoframe_of_klein)
open OctagonKleinCayley (reflectedLift coordinates_reflectedLift cayley_reflectedLift)
open KleinOctagonSquare (triangle)
open KleinOctagonMirrorBijection (triangle_d_pos)
open OctagonTriangleArea (triangle_open)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity (d)
open ThinPartCayleySchwarz (fromDisk toDisk_lt fromDisk_toDisk)
open ThinPartCoordinateChambers (V motion motion_apply sign)

open private reflectedLift_mem from Bolza.KYBall.NativeMarkedClosedChamber
open private diskPoint_readout from Bolza.KYBall.KleinDiskCoframe
open private coord_hyperelliptic from Bolza.KYBall.OctagonFirstSheetImage

local notation "coord" => SphereGeneratorAction.coordinates

/-- The disk and Klein coordinates are inverse in the direction
needed to transport a disk germ to the open triangle. -/
theorem diskPoint_diskToKlein {z : ℂ} (hz : ‖z‖ < 1) :
    0 < d (diskToKlein z) ∧ diskPoint (diskToKlein z) = z := by
  let n := normSq z
  let b := 1 + n
  have hn : n < 1 := by
    dsimp only [n]
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  have hb : 0 < b := add_pos_of_pos_of_nonneg zero_lt_one (normSq_nonneg z)
  have hnEq : z.re ^ 2 + z.im ^ 2 = n := by
    dsimp only [n]
    rw [normSq_apply]
    ring
  have hd : d (diskToKlein z) = ((1 - n) / b) ^ 2 := by
    simp only [d, diskToKlein, ← pow_two]
    change 1 - (2 * z.re / b) ^ 2 - (2 * z.im / b) ^ 2 = _
    calc
      _ = (b ^ 2 - 4 * (z.re ^ 2 + z.im ^ 2)) / b ^ 2 := by
        field_simp [hb.ne'] <;> ring
      _ = _ := by
        rw [hnEq, div_pow]
        congr 1
        dsimp only [b]
        ring
  have hratio : 0 < (1 - n) / b := div_pos (sub_pos.mpr hn) hb
  have hs : Real.sqrt (d (diskToKlein z)) = (1 - n) / b := by
    rw [hd, Real.sqrt_sq hratio.le]
  have hden : 1 + Real.sqrt (d (diskToKlein z)) = 2 / b := by
    rw [hs]
    dsimp only [b]
    field_simp [show (1 + n : ℝ) ≠ 0 from hb.ne'] <;> ring
  refine ⟨hd.symm ▸ sq_pos_of_pos hratio, ?_⟩
  apply Complex.ext <;>
    simp only [diskPoint, Complex.div_ofReal_re, Complex.div_ofReal_im, hden] <;>
    change (2 * _ / b) / (2 / b) = _ <;> field_simp [hb.ne'] <;> ring

/-- The reflected native cover lift of the disk point agrees with the
literal inverse Klein map whenever the disk coordinate is inside the disk. -/
theorem fromDisk_eq_reflectedLift {z : ℂ} (hz : ‖z‖ < 1) :
    fromDisk UpperHalfPlane.I z = reflectedLift (diskToKlein z) (diskPoint_diskToKlein hz).1 := by
  let hp := (diskPoint_diskToKlein hz).1
  have h := cayley_reflectedLift (diskToKlein z) hp
  rw [(diskPoint_diskToKlein hz).2] at h
  calc
    _ = fromDisk UpperHalfPlane.I (ThinPartCayleySchwarz.toDisk UpperHalfPlane.I
        (reflectedLift (diskToKlein z) hp)) := congrArg (fromDisk UpperHalfPlane.I) h.symm
    _ = _ := fromDisk_toDisk _ _

variable (G : Geometry) {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))
variable (hc : CenterMark F) (hm : MidpointMark F)

/-- Use the disk coordinates of the marked cover, with either chosen lift
whose marking acts trivially on the sphere coordinates. -/
def diskMap (e : ℍ ≃ᵢ ℍ) (z : ℂ) : Space := point G F (e (fromDisk UpperHalfPlane.I z))

private theorem literal_value (e : ℍ ≃ᵢ ℍ)
    (he : ∀ z, coord (point G F (e z)) = coord (point G F z))
    {p : Plane} (hp : p ∈ triangle) (i : Fin 3) :
    trial G F hc hm (i + 1) (point G F (e (reflectedLift p (triangle_d_pos hp)))) =
      OctagonTrialColumns.column p i := by
  let z : closure reflectedRegion := ⟨_, subset_closure (reflectedLift_mem hp)⟩
  let idLabel : ThinPartCoordinateChambers.Label := NativeChamberLabels.perm (Equiv.refl _)
  have hId (v : V) : motion idLabel v = v := by
    funext j
    simp [idLabel, NativeChamberLabels.perm, motion_apply, sign]
  have h := folded_at_motion G F hc hm z idLabel
  rw [hId, hId] at h
  unfold trial
  rw [he]
  change extend (NativeMarkedClosedChamber.closedSeed G F hc hm) (coord (point G F z.val)) (i + 1) = _
  rw [h, referenceColumns]
  change OctagonTrialColumns.column (KleinOctagonMirrors.coordinates
    (R2EOctagonBelyiSide.SectorReflection.mirror (reflectedLift p (triangle_d_pos hp)))) ((i + 1) + 2) = _
  rw [coordinates_reflectedLift]
  have hi : (i + 1) + 2 = i := by fin_cases i <;> rfl
  rw [hi]

/-- The two derivatives in the disk coframe expression are exactly the real
Klein partial derivatives in the literal X, Y, Z column order. -/
def fullTrial (p : Plane) (i : Fin 3) : ℂ :=
  let D := fderiv ℝ (fun q => OctagonTrialColumns.column q i) p
  let a := D (1, 0)
  let b := D (0, 1)
  (Real.sqrt (d p) : ℂ) * ((a : ℂ) - I * (b : ℂ) -
    conj (diskPoint p) * ((p.1 * a + p.2 * b : ℝ) : ℂ))

/-- The full gradient computed from the degree-52 polynomial in the disk
coframe is the derivative of the actual folded scalar on the first sheet. -/
theorem fullTrial_readout (e : ℍ ≃ᵢ ℍ)
    (he : ∀ z, coord (point G F (e z)) = coord (point G F z))
    {p : Plane} (hp : p ∈ triangle) (i : Fin 3) :
    fullCoframe (trial G F hc hm (i + 1) ∘ diskMap G F e) (diskPoint p) = fullTrial p i := by
  have hd := triangle_d_pos hp
  have hinv := (diskPoint_readout p hd).1
  have hnorm : ‖diskPoint p‖ < 1 := by
    rw [← cayley_reflectedLift p hd]
    exact toDisk_lt _ _
  have hDisk : {z : ℂ | ‖z‖ < 1} ∈ 𝓝 (diskPoint p) :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds hnorm
  have hNear : diskToKlein ⁻¹' triangle ∈ 𝓝 (diskPoint p) := by
    have hden (z : ℂ) : 1 + normSq z ≠ 0 :=
      (add_pos_of_pos_of_nonneg zero_lt_one (normSq_nonneg z)).ne'
    have hcont : Continuous diskToKlein := by
      unfold diskToKlein
      apply Continuous.prodMk
      · exact (continuous_const.mul Complex.continuous_re).div
          (continuous_const.add Complex.continuous_normSq) hden
      · exact (continuous_const.mul Complex.continuous_im).div
          (continuous_const.add Complex.continuous_normSq) hden
    exact (triangle_open.preimage hcont).mem_nhds (by change diskToKlein (diskPoint p) ∈ triangle; rwa [hinv])
  have heq : trial G F hc hm (i + 1) ∘ diskMap G F e =ᶠ[𝓝 (diskPoint p)]
      (fun q => OctagonTrialColumns.column q i) ∘ diskToKlein := by
    filter_upwards [hDisk, hNear] with z hz hz'
    change trial G F hc hm (i + 1) (point G F (e (fromDisk UpperHalfPlane.I z))) =
      OctagonTrialColumns.column (diskToKlein z) i
    rw [fromDisk_eq_reflectedLift hz]
    exact literal_value G F hc hm e he hz' i
  have hC : DifferentiableAt ℝ (fun q => OctagonTrialColumns.column q i) p :=
    (OctagonTrialColumns.column_contDiffAt hd i).differentiableAt (by norm_num)
  have hF := fullCoframe_of_klein hd hC.hasFDerivAt
  change fullCoframe ((fun q => OctagonTrialColumns.column q i) ∘ diskToKlein)
    (diskPoint p) = fullTrial p i at hF
  simpa only [fullCoframe, heq.fderiv_eq] using hF

/-- The other sheet has the same literal scalar disk derivative, using
the deck-related disk chart rather than changing its phase by hand. -/
theorem fullTrial_deck_readout (e : ℍ ≃ᵢ ℍ)
    (he : ∀ z, coord (point G F (e z)) = coord (point G F z))
    {p : Plane} (hp : p ∈ triangle) (i : Fin 3) :
    fullCoframe ((trial G F hc hm (i + 1) ∘ GlobalReciprocal.hyperelliptic) ∘ diskMap G F e)
      (diskPoint p) = fullTrial p i := by
  have h : trial G F hc hm (i + 1) ∘ GlobalReciprocal.hyperelliptic = trial G F hc hm (i + 1) := by
    funext y
    change trial G F hc hm (i + 1) (GlobalReciprocal.hyperelliptic y) = _
    unfold trial
    rw [coord_hyperelliptic]
  rw [h]
  exact fullTrial_readout G F hc hm e he hp i

end Bolza.KYBall.NativeMarkedDiskCoframe

#print axioms Bolza.KYBall.NativeMarkedDiskCoframe.diskPoint_diskToKlein
#print axioms Bolza.KYBall.NativeMarkedDiskCoframe.fullTrial_readout
#print axioms Bolza.KYBall.NativeMarkedDiskCoframe.fullTrial_deck_readout
