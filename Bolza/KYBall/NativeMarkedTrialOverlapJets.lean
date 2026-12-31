/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeMarkedTrialTileRigidity
import Bolza.KYBall.NativeMarkedTrialKleinCover
import Bolza.KYBall.OctagonTrialFaceJets
import Bolza.KYBall.OctagonMarkedCircle
import Batteries.Tactic.OpenPrivate

/-! Identify first derivatives across the actual marked tile overlaps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeMarkedTrialOverlapJets

open Filter Set Topology
open scoped ContDiff UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open ThinPartFermi (Plane)
open ThinPartCoordinateChambers (Label V motion)
open NativeChamberLabels (LR mul motion_LR motion_mul)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2EOctagonBelyiSide.SectorReflection (mirror)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeMarkedClosedChamber (CenterMark MidpointMark label_eq_of_marked_actions)
open NativeMarkedTrialTessellation (TileIndex tileIsometry tile coordinates)
open NativeMarkedTrialSideRigidity (Face faceReflection referenceFace faceReflection_axis
  faceReflection_circular faceReflection_oblique faceReflection_fixes)
open NativeMarkedTrialKleinCover (kleinTile contDiffAt_tileReadout)
open NativeKleinMetric (upperPoint coordinates_upperPoint)
open NativeKleinPatch (disk coordinates_mem_disk upperPoint_coordinates)
open OctagonTriangleInteriors (reflectedRegion)
open OctagonTrialFaceJets (columns circleLabel obliqueLabel motion_circle motion_oblique
  circle_eventuallyEq oblique_eq axis_firstJet)
open OctagonTrialBoundary (axisReflection)
open OctagonTrialColumns (swapZX swapXY)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity (d)

open private mirror_eq from Bolza.KYBall.OctagonReflectedClosure
open private faceReflection_involutive from Bolza.KYBall.NativeMarkedTrialSideRigidity

def faceLabel : Face → Label
  | .axis => LR
  | .circular => circleLabel
  | .oblique => obliqueLabel

def planeReflection : Face → Plane → Plane
  | .axis => axisReflection
  | .circular => swapZX
  | .oblique => swapXY

private theorem coordinates_face (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (hc : CenterMark F) (hm : MidpointMark F)
    (face : Face) (z : ℍ) :
    coordinates G F (faceReflection face z) =
      motion (faceLabel face) (coordinates G F z) := by
  cases face with
  | axis =>
    rw [faceReflection_axis]
    exact NativeMarkedTrialTessellation.coordinates_axis G F hm z
  | circular =>
    change coordinates G F ((faceReflection .circular : ℍ → ℍ) z) =
      motion circleLabel (coordinates G F z)
    rw [faceReflection_circular, motion_circle]
    exact OctagonMarkedMirrorFaces.coordinates_circle_mirror G F hc hm z
  | oblique =>
    change coordinates G F ((faceReflection .oblique : ℍ → ℍ) z) =
      motion obliqueLabel (coordinates G F z)
    rw [faceReflection_oblique, motion_oblique]
    exact OctagonMarkedOblique.coordinates_reflectedOblique G F hm z

def reflectedCoordinates (z : ℍ) : Plane := KleinOctagonMirrors.coordinates (mirror z)

theorem reflectedCoordinates_face (face : Face) (z : ℍ) :
    reflectedCoordinates (faceReflection face z) = planeReflection face (reflectedCoordinates z) := by
  cases face with
  | axis =>
    rw [faceReflection_axis]
    rw [← mirror_eq]
    exact OctagonMarkedCircle.klein_axis (mirror z)
  | circular =>
    change reflectedCoordinates ((faceReflection .circular : ℍ → ℍ) z) =
      swapZX (reflectedCoordinates z)
    rw [faceReflection_circular]
    exact OctagonMarkedCircle.klein_circle_reflected z
  | oblique =>
    change reflectedCoordinates ((faceReflection .oblique : ℍ → ℍ) z) =
      swapXY (reflectedCoordinates z)
    rw [faceReflection_oblique]
    exact OctagonMarkedOblique.klein_reflectedOblique z

private def tileCoordinates (i : TileIndex) (p : Plane) : Plane :=
  reflectedCoordinates ((tileIsometry i).symm (upperPoint p))

private theorem tileCoordinates_contDiffAt (i : TileIndex) {p : Plane} (hp : p ∈ disk) :
    ContDiffAt ℝ 1 (tileCoordinates i) p := by
  let ψ := KleinOctagonMirrors.coordinates ∘ (tileIsometry i).symm ∘ upperPoint
  have hψ : ContDiffAt ℝ 1 ψ p := (contDiffAt_tileReadout i hp).of_le (by simp)
  have hA : ContDiffAt ℝ 1 axisReflection (ψ p) := by unfold axisReflection; fun_prop
  have he : tileCoordinates i = axisReflection ∘ ψ :=
    funext fun q => OctagonMarkedCircle.klein_axis ((tileIsometry i).symm (upperPoint q))
  rw [he]
  exact hA.comp p hψ

private theorem native_mem_tile {i : TileIndex} {p : Plane} (hp : p ∈ kleinTile i) :
    upperPoint p ∈ tile i := by
  obtain ⟨z, hz, rfl⟩ := hp
  rw [upperPoint_coordinates]
  exact hz

/-- A relative reference reflection determines both the inverse chart and
the signed label on the neighboring tile. -/
theorem face_transition (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (hc : CenterMark F) (hm : MidpointMark F)
    {i j : TileIndex} {l m : Label} {face : Face}
    (hrel : (tileIsometry i)⁻¹ * tileIsometry j = faceReflection face)
    (hi : ∀ z, coordinates G F (tileIsometry i z) = motion l (coordinates G F z))
    (hj : ∀ z, coordinates G F (tileIsometry j z) = motion m (coordinates G F z)) :
    (∀ z, (tileIsometry j).symm z = faceReflection face ((tileIsometry i).symm z)) ∧
      m = mul l (faceLabel face) := by
  have hF (z : ℍ) : tileIsometry i (faceReflection face z) = tileIsometry j z := by
    rw [← hrel]
    change tileIsometry i ((tileIsometry i).symm (tileIsometry j z)) = tileIsometry j z
    exact (tileIsometry i).apply_symm_apply _
  have hback (z : ℍ) : (tileIsometry j).symm z = faceReflection face ((tileIsometry i).symm z) := by
    apply (tileIsometry j).injective
    rw [(tileIsometry j).apply_symm_apply, ← hF, faceReflection_involutive,
      (tileIsometry i).apply_symm_apply]
  have hlabel : m = mul l (faceLabel face) := by
    apply label_eq_of_marked_actions G F
    intro z
    change motion m (coordinates G F z) = motion (mul l (faceLabel face)) (coordinates G F z)
    rw [← hj, ← hF, hi, coordinates_face G F hc hm, motion_mul]
  exact ⟨hback, hlabel⟩

/-- On two-point overlaps the two marked branches have the same first derivative.
The chosen labels are the actual coordinate actions of the tile isometries. -/
theorem firstDeriv_eq_on_overlap (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (hc : CenterMark F) (hm : MidpointMark F)
    {i j : TileIndex} {l m : Label} {p q : Plane} (hp : p ∈ disk) (hq : q ∈ disk) (hne : q ≠ p)
    (hpi : p ∈ kleinTile i) (hpj : p ∈ kleinTile j) (hqi : q ∈ kleinTile i) (hqj : q ∈ kleinTile j)
    (hdisj : Disjoint (tileIsometry i '' reflectedRegion) (tileIsometry j '' reflectedRegion))
    (hi : ∀ z, coordinates G F (tileIsometry i z) = motion l (coordinates G F z))
    (hj : ∀ z, coordinates G F (tileIsometry j z) = motion m (coordinates G F z))
    (n : Fin 3) :
    fderiv ℝ (fun x => motion l (columns (tileCoordinates i x)) n) p =
      fderiv ℝ (fun x => motion m (columns (tileCoordinates j x)) n) p := by
  have hne' : upperPoint p ≠ upperPoint q := by
    intro he
    exact hne ((coordinates_upperPoint hq).symm.trans
      ((congrArg KleinOctagonMirrors.coordinates he.symm).trans (coordinates_upperPoint hp)))
  obtain ⟨_, face, hface, _, hrel⟩ := NativeMarkedTrialTileRigidity.shared_face G F hc hm hne'
    hdisj ⟨native_mem_tile hpi, native_mem_tile hpj⟩
    ⟨native_mem_tile hqi, native_mem_tile hqj⟩ hi hj
  obtain ⟨hback, hlabel⟩ := face_transition G F hc hm hrel hi hj
  have hψ : tileCoordinates j = planeReflection face ∘ tileCoordinates i := by
    funext x
    unfold tileCoordinates
    rw [hback]
    exact reflectedCoordinates_face face _
  have hd : 0 < d (tileCoordinates i p) := coordinates_mem_disk
    (mirror ((tileIsometry i).symm (upperPoint p)))
  have hreg := tileCoordinates_contDiffAt i hp
  rw [hlabel, hψ]
  cases face with
  | axis =>
    have hfix := congrArg reflectedCoordinates (faceReflection_fixes hface)
    rw [reflectedCoordinates_face] at hfix
    have hzero : (tileCoordinates i p).2 = 0 := by
      have h := congrArg Prod.snd hfix
      change -(tileCoordinates i p).2 = (tileCoordinates i p).2 at h
      linarith
    have hx : tileCoordinates i p = ((tileCoordinates i p).1, 0) := Prod.ext rfl hzero
    exact (axis_firstJet (hreg.differentiableAt one_ne_zero) hx hd l n).2.symm
  | circular =>
    have he := circle_eventuallyEq hreg.continuousAt hd l
    have hscalar : (fun x => motion (mul l circleLabel) (columns (swapZX (tileCoordinates i x))) n)
        =ᶠ[𝓝 p] (fun x => motion l (columns (tileCoordinates i x)) n) :=
      he.mono fun _ h => congrFun h n
    exact hscalar.fderiv_eq.symm
  | oblique =>
    have he : (fun x => motion (mul l obliqueLabel) (columns (swapXY (tileCoordinates i x))) n) =
        (fun x => motion l (columns (tileCoordinates i x)) n) :=
      funext fun x => congrFun (oblique_eq (tileCoordinates i x) l) n
    exact congrArg (fun f : Plane → ℝ => fderiv ℝ f p) he.symm

end Bolza.KYBall.NativeMarkedTrialOverlapJets

#print axioms Bolza.KYBall.NativeMarkedTrialOverlapJets.firstDeriv_eq_on_overlap

#print axioms Bolza.KYBall.NativeMarkedTrialOverlapJets.face_transition
