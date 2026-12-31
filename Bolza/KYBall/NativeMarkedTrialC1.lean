/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeMarkedTrialClosedFold
import Bolza.KYBall.NativeMarkedTrialKleinCover
import Bolza.KYBall.NativeKleinRegularity
import Bolza.KYBall.OctagonMarkedCircle
import Bolza.KYBall.MarkedTrialStar
import Bolza.KYBall.ClosedPieceTrial

/-! Assemble the actual trial's native C¹ regularity from the shared-face first derivatives. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeMarkedTrialC1

open GluedCurve Set
open scoped ContDiff Manifold UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open ThinPartFermi (Plane)
open ThinPartCoordinateChambers (Label V motion motion_apply sign)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2EOctagonBelyiSide.SectorReflection (mirror)
open R2FMetricTransport.Base (BiholomorphicComparison)
open OctagonMarkedInterior (point)
open OctagonMarkedDeveloping (comparisonIsometry)
open OctagonTrialFold (extend)
open NativeMarkedClosedChamber (CenterMark MidpointMark closedSeed)
open NativeMarkedTrialClosedFold (referenceColumns folded_at_motion)
open NativeMarkedTrialTessellation (TileIndex tileIsometry coordinates_tile_families)
open NativeMarkedTrialKleinCover (kleinTile kleinTile_closed kleinTile_limit
  kleinTiles_cover kleinTiles_finite_near contDiffAt_tileReadout)
open NativeKleinMetric (upperPoint)
open NativeKleinPatch (disk disk_open coordinates_mem_disk upperPoint_coordinates)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity (d)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "coord" => SphereGeneratorAction.coordinates
local notation "P" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable (G : Geometry) {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))
variable (hc : CenterMark F) (hm : MidpointMark F)

include hc hm in
theorem exists_tileLabel (i : TileIndex) :
    ∃ l : Label, ∀ z : ℍ, coord (point G F (tileIsometry i z)) =
      motion l (coord (point G F z)) := by
  cases i with
  | inl g =>
    obtain ⟨l, _, hl, _⟩ := coordinates_tile_families G F hc hm g
    exact ⟨_, hl⟩
  | inr g =>
    obtain ⟨l, _, _, hl⟩ := coordinates_tile_families G F hc hm g
    exact ⟨_, hl⟩

def tileLabel (i : TileIndex) : Label := (exists_tileLabel G F hc hm i).choose

theorem tileLabel_action (i : TileIndex) (z : ℍ) :
    coord (point G F (tileIsometry i z)) =
      motion (tileLabel G F hc hm i) (coord (point G F z)) :=
  (exists_tileLabel G F hc hm i).choose_spec z

def trial (n : Fin 3) (x : Space) : ℝ := extend (closedSeed G F hc hm) (coord x) n

def tileBranch (n : Fin 3) (i : TileIndex) (p : Plane) : ℝ :=
  motion (tileLabel G F hc hm i) (referenceColumns ((tileIsometry i).symm (upperPoint p))) n

theorem tileBranch_readout (n : Fin 3) {i : TileIndex} {p : Plane} (hp : p ∈ kleinTile i) :
    trial G F hc hm n (NativeKleinMetric.point G (comparisonIsometry G F) p) =
      tileBranch G F hc hm n i p := by
  rcases hp with ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  change extend (closedSeed G F hc hm)
      (coord (point G F (upperPoint (KleinOctagonMirrors.coordinates (tileIsometry i z))))) n =
    motion (tileLabel G F hc hm i)
      (referenceColumns ((tileIsometry i).symm
        (upperPoint (KleinOctagonMirrors.coordinates (tileIsometry i z))))) n
  rw [upperPoint_coordinates, (tileIsometry i).symm_apply_apply, tileLabel_action G F hc hm]
  exact congrFun (folded_at_motion G F hc hm ⟨z, hz⟩ (tileLabel G F hc hm i)) n

theorem contDiffAt_tileBranch (n : Fin 3) (i : TileIndex) {p : Plane} (hp : p ∈ disk) :
    ContDiffAt ℝ 1 (tileBranch G F hc hm n i) p := by
  let z := (tileIsometry i).symm ∘ upperPoint
  let ψ := KleinOctagonMirrors.coordinates ∘ z
  let ψ' := KleinOctagonMirrors.coordinates ∘ mirror ∘ z
  have hψ : ContDiffAt ℝ 1 ψ p :=
    (contDiffAt_tileReadout i hp).of_le (by simp)
  have hA : ContDiffAt ℝ 1 OctagonTrialBoundary.axisReflection (ψ p) := by
    unfold OctagonTrialBoundary.axisReflection
    fun_prop
  have hcomp : ψ' = OctagonTrialBoundary.axisReflection ∘ ψ :=
    funext fun q => OctagonMarkedCircle.klein_axis (z q)
  have hψ' : ContDiffAt ℝ 1 ψ' p := by
    rw [hcomp]
    exact hA.comp p hψ
  have hd : 0 < d (ψ' p) := coordinates_mem_disk (mirror (z p))
  let l := tileLabel G F hc hm i
  let a := sign (l.2 n)
  let j := l.1 n + 2
  have hcol : ContDiffAt ℝ 1 (fun q => OctagonTrialColumns.column q j) (ψ' p) :=
    (OctagonTrialColumns.column_contDiffAt hd j).of_le (by norm_num)
  change ContDiffAt ℝ 1 (fun q => a * OctagonTrialColumns.column (ψ' q) j) p
  exact contDiffAt_const.mul (hcol.comp p hψ')

/-- It suffices to compare first derivatives at two-point overlaps.
The incident overlap graph propagates that comparison to vertices. -/
theorem trial_contMDiff (n : Fin 3)
    (hmatch : ∀ i j p, p ∈ disk → p ∈ kleinTile i → p ∈ kleinTile j →
      ∀ q ∈ disk, q ≠ p → q ∈ kleinTile i → q ∈ kleinTile j →
        fderiv ℝ (tileBranch G F hc hm n i) p = fderiv ℝ (tileBranch G F hc hm n j) p) :
    ContMDiff P IR 1 (trial G F hc hm n) := by
  classical
  let branch := tileBranch G F hc hm n
  let f := trial G F hc hm n ∘ NativeKleinMetric.point G (comparisonIsometry G F)
  have hcover (p : Plane) (hp : p ∈ disk) : ∃ i, p ∈ kleinTile i := mem_iUnion.mp (kleinTiles_cover hp)
  let pick (p : Plane) : TileIndex := if hp : p ∈ disk then (hcover p hp).choose else
    Sum.inl 1
  have hpick (p : Plane) (hp : p ∈ disk) : p ∈ kleinTile (pick p) := by
    simpa only [pick, dif_pos hp] using (hcover p hp).choose_spec
  have hval (i : TileIndex) (p : Plane) (hi : p ∈ kleinTile i) : f p = branch i p :=
    tileBranch_readout G F hc hm n hi
  have hjet (i j : TileIndex) (p : Plane) (hp : p ∈ disk)
      (hi : p ∈ kleinTile i) (hj : p ∈ kleinTile j) :
      fderiv ℝ (branch i) p = fderiv ℝ (branch j) p :=
    MarkedTrialStar.eq_of_incident_overlaps disk_open kleinTile kleinTile_closed
      kleinTiles_cover hp (kleinTiles_finite_near hp) (fun _ => kleinTile_limit)
      (fun k => fderiv ℝ (branch k) p) (fun k l => hmatch k l p hp) hi hj
  have hC : ContDiffOn ℝ 1 (fun p => branch (pick p) p) disk :=
    ClosedPieceTrial.contDiffOn_of_matching_near disk_open kleinTile kleinTile_closed
      (fun _ => kleinTiles_finite_near) pick hpick branch
      (fun i p hp _ => contDiffAt_tileBranch G F hc hm n i hp)
      (fun i j p _ hi hj => (hval i p hi).symm.trans (hval j p hj))
      hjet
  exact NativeKleinRegularity.contMDiff_of_klein_lift G (comparisonIsometry G F)
    (hC.congr fun p hp => hval (pick p) p (hpick p hp))

end Bolza.KYBall.NativeMarkedTrialC1

#print axioms Bolza.KYBall.NativeMarkedTrialC1.tileLabel_action
#print axioms Bolza.KYBall.NativeMarkedTrialC1.tileBranch_readout
#print axioms Bolza.KYBall.NativeMarkedTrialC1.contDiffAt_tileBranch
#print axioms Bolza.KYBall.NativeMarkedTrialC1.trial_contMDiff
