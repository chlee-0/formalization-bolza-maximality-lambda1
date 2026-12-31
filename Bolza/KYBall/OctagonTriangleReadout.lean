/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.OctagonKleinCayley
import Bolza.KYBall.OctagonFirstSheetLift
import Bolza.KYBall.NativeTrialBranchSeed
import Bolza.KYBall.NativeKleinPatch

/-! The reflected Klein triangle maps bijectively to the real coordinates
of the marked first sheet. The chart inverse returns the same marked lift. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.OctagonTriangleReadout

open Set GluedCurve MeasureTheory
open ThinPartCoordinateChambers (V)
open scoped UpperHalfPlane
open ThinPartFermi (Plane)
open KleinOctagonSquare (triangle)
open KleinOctagonMirrors (coordinates region mem_region_iff)
open KleinOctagonMirrorBijection (coordinates_bijOn triangle_d_pos)
open OctagonTriangleInteriors (reflectedRegion mem_reflectedRegion_iff)
open R2EOctagonBelyiSide.SectorReflection (mirror mirror_mirror)
open OctagonKleinCayley (reflectedLift coordinates_reflectedLift)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding)
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open OctagonMarkedDeveloping (comparisonIsometry)

local notation "C" => ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0
local notation "c" => ThinPartHolomorphicSheets.complexCharts firstInclusion firstInclusion_openEmbedding 0
local notation "X" => ThinPartRealModel.coordinates
local notation "D" => ThinPartChamberTopology.domain
local notation "coord" => SphereGeneratorAction.coordinates

private def liftPoint (p : triangle) : reflectedRegion := by
  let z := reflectedLift p.val (triangle_d_pos p.property)
  refine ⟨z, (mem_reflectedRegion_iff z).mpr ((mem_region_iff _).mpr ?_)⟩
  rw [coordinates_reflectedLift]
  exact p.property

private theorem liftPoint_bijective : Function.Bijective liftPoint := by
  constructor
  · intro p q he
    apply Subtype.ext
    have h := congrArg (fun z : reflectedRegion => coordinates (mirror z.val)) he
    simpa only [liftPoint, coordinates_reflectedLift] using h
  · intro z
    have hz := (mem_reflectedRegion_iff z.val).mp z.property
    let p : triangle := ⟨coordinates (mirror z.val), coordinates_bijOn.mapsTo hz⟩
    refine ⟨p, Subtype.ext ?_⟩
    have he : mirror (liftPoint p).val = mirror z.val := by
      apply coordinates_bijOn.injOn ((mem_reflectedRegion_iff _).mp (liftPoint p).property) hz
      exact coordinates_reflectedLift p.val (triangle_d_pos p.property)
    simpa only [mirror_mirror] using congrArg mirror he

private theorem chart_target : (C).target = X '' D :=
  ThinPartPromotedSheets.charts_target firstInclusion firstInclusion_openEmbedding 0

/-- Apply the native sheet chart to the marked image of the Klein point. -/
def readout (H : reflectedRegion ≃ₜ (C).source) (p : Plane) : Plane := by
  classical
  exact if hp : p ∈ triangle then C (H (liftPoint ⟨p, hp⟩)) else 0

private theorem readout_eq (H : reflectedRegion ≃ₜ (C).source) {p : Plane} (hp : p ∈ triangle) :
    readout H p = C (H (liftPoint ⟨p, hp⟩)) := by
  simp [readout, hp]

theorem readout_bijOn (H : reflectedRegion ≃ₜ (C).source) :
    BijOn (readout H) triangle (X '' D) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rw [readout_eq H hp, ← chart_target]
    exact (C).map_source (H (liftPoint ⟨p, hp⟩)).property
  · intro p hp q hq he
    rw [readout_eq H hp, readout_eq H hq] at he
    have h := (C).injOn (H (liftPoint ⟨p, hp⟩)).property (H (liftPoint ⟨q, hq⟩)).property he
    exact congrArg Subtype.val (liftPoint_bijective.1 (H.injective (Subtype.ext h)))
  · intro u hu
    rw [← chart_target] at hu
    let q : (C).source := ⟨(C).symm u, (C).map_target hu⟩
    obtain ⟨p, hp⟩ := liftPoint_bijective.2 (H.symm q)
    refine ⟨p.val, p.property, ?_⟩
    rw [readout_eq H p.property, hp, H.apply_symm_apply]
    exact (C).right_inv hu

/-- The analytic lift at the native chart coordinate lands at the same
point as the marked reflected Klein lift. -/
theorem branchLift_readout (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ)
    (H : reflectedRegion ≃ₜ (C).source) {p : Plane} (hp : p ∈ triangle) :
    OctagonFirstSheetLift.branchLift G F e H ((X).symm (readout H p)) =
      comparisonIsometry G F (e (reflectedLift p (triangle_d_pos hp))) := by
  have hw : (X).symm (readout H p) ∈ D := by
    obtain ⟨w, hw, he⟩ := (readout_bijOn H).mapsTo hp
    rw [← he, ContinuousLinearEquiv.symm_apply_apply]
    exact hw
  rw [OctagonFirstSheetLift.branchLift_eq G F e H hw]
  let z := liftPoint ⟨p, hp⟩
  change _ = comparisonIsometry G F (e z.val)
  apply congrArg (fun v : reflectedRegion => comparisonIsometry G F (e v.val))
  apply H.injective
  rw [H.apply_symm_apply]
  apply Subtype.ext
  change (c).symm ((X).symm (readout H p)) = (H z : Space)
  rw [ThinPartHolomorphicSheets.inverse_coordinates, readout_eq H hp]
  exact (C).left_inv (H z).property

/-- The inverse of the native first-sheet chart returns the marked
projection of the reflected Klein point. -/
theorem inverse_readout (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ)
    (H : reflectedRegion ≃ₜ (C).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = OctagonMarkedInterior.point G F (e z))
    {p : Plane} (hp : p ∈ triangle) :
    (C).symm (readout H p) =
      OctagonMarkedInterior.point G F (e (reflectedLift p (triangle_d_pos hp))) := by
  rw [readout_eq H hp, (C).left_inv (H (liftPoint ⟨p, hp⟩)).property, hH]
  rfl

/-- Invert the native `(Z,X,Y)` stereographic coordinates. -/
private abbrev affineCoordinate := NativeTrialBranchSeed.branchCoordinate

private def sheetPoint (u : D) : (C).source :=
  ⟨(C).symm (X u.val), (C).map_target (by
    rw [ThinPartPromotedSheets.charts_target]
    exact mem_image_of_mem X u.property)⟩

/-- The two real readouts use the same inverse affine sheet. -/
private theorem affineCoordinate_sheetPoint (u : D) :
    affineCoordinate (coord (sheetPoint u)) = u.val := by
  simp only [sheetPoint]
  rw [← ThinPartHolomorphicSheets.inverse_coordinates,
    ContinuousLinearEquiv.symm_apply_apply, NativeChamberFirstSheet.first_sheet_symm]
  change affineCoordinate
    (coord (inclusion false (NativeChamberSheetChart.toCurve (ThinPartChamberSheets.parameter false u.val)))) =
      u.val
  rw [NativeChamberFirstSheet.first_coordinates]
  change affineCoordinate ![BranchTrial.sphereZ (ThinPartChamberSheets.parameter false u.val).val.1,
    BranchTrial.sphereX (ThinPartChamberSheets.parameter false u.val).val.1,
    BranchTrial.sphereY (ThinPartChamberSheets.parameter false u.val).val.1] = u.val
  rw [ThinPartChamberSheets.parameter_val _ _ u.property]
  exact NativeTrialBranchSeed.branchCoordinate_recover u.val

private def seedPoint (H : reflectedRegion ≃ₜ (C).source) (u : D) : Plane :=
  coordinates (mirror ((H.symm (sheetPoint u)).val))

private theorem seedPoint_mem (H : reflectedRegion ≃ₜ (C).source) (u : D) :
    seedPoint H u ∈ triangle :=
  (mem_region_iff _).mp ((mem_reflectedRegion_iff _).mp (H.symm (sheetPoint u)).property)

private theorem sheetPoint_continuous : Continuous sheetPoint := by
  have hc : Continuous (fun u : D => X u.val) := (X).continuous.comp continuous_subtypeVal
  have ht (u : D) : X u.val ∈ (C).target := by
    rw [chart_target]
    exact mem_image_of_mem X u.property
  exact ((C).continuousOn_symm.comp_continuous hc ht).subtype_mk _

private theorem seedPoint_continuous (H : reflectedRegion ≃ₜ (C).source) :
    Continuous (seedPoint H) :=
  NativeKleinPatch.coordinates_continuous.comp
    (OctagonReflectedClosure.mirror_continuous.comp
      (continuous_subtypeVal.comp (H.symm.continuous.comp sheetPoint_continuous)))

/-- Transport an arbitrary literal branch on the open triangle to the sphere.
The field on the walls is supplied separately for the C¹ gluing proof. -/
def openSeed (H : reflectedRegion ≃ₜ (C).source) (f : Plane → V) (x : V) : V := by
  classical
  exact if hx : affineCoordinate x ∈ D then
    f (seedPoint H ⟨_, hx⟩)
  else 0

/-- The native seed evaluates to the intended branch at every point of
the literal open triangle. -/
theorem openSeed_readout (H : reflectedRegion ≃ₜ (C).source) (f : Plane → V)
    {p : Plane} (hp : p ∈ triangle) :
    openSeed H f (coord ((C).symm (readout H p))) = f p := by
  have hw : (X).symm (readout H p) ∈ D := by
    obtain ⟨w, hw, he⟩ := (readout_bijOn H).mapsTo hp
    rw [← he, ContinuousLinearEquiv.symm_apply_apply]
    exact hw
  let u : D := ⟨(X).symm (readout H p), hw⟩
  have hU : (sheetPoint u : Space) = (C).symm (readout H p) := by
    simp only [sheetPoint, u, ContinuousLinearEquiv.apply_symm_apply]
  have hA := affineCoordinate_sheetPoint u
  rw [hU] at hA
  have hbranch : sheetPoint u = H (liftPoint ⟨p, hp⟩) := by
    apply Subtype.ext
    rw [hU, readout_eq H hp, (C).left_inv (H (liftPoint ⟨p, hp⟩)).property]
  unfold openSeed
  split
  · rename_i hx
    have he : (⟨affineCoordinate (coord ((C).symm (readout H p))), hx⟩ : D) = u :=
      Subtype.ext hA
    rw [he, seedPoint, hbranch, H.symm_apply_apply]
    simp only [liftPoint, coordinates_reflectedLift]
  · rename_i hx
    exact (hx (hA.symm ▸ u.property)).elim

/-- Bounded continuous interior branches admit native square-integrable
folds. This applies to the column, its weak load, and the shifted load. -/
theorem openSeed_memLp (G : Geometry) (H : reflectedRegion ≃ₜ (C).source)
    (f : Plane → V) (i : Fin 3) {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ j, ContinuousOn (fun p => f p j) triangle)
    (hb : ∀ j, ∀ p ∈ triangle, ‖f p j‖ ≤ B) :
    MemLp (fun p : Space => OctagonTrialFold.extend (openSeed H f) (coord p) i)
      2 (BolzaSpectralInput.nativeVolume G) := by
  classical
  apply NativeTrialFoldMemLp.memLp G (openSeed H f) i B
  · intro j
    let b (z : ℂ) : ℝ := if hz : z ∈ D then f (seedPoint H ⟨z, hz⟩) j else 0
    have h₁ : ContinuousOn b D := by
      apply continuousOn_iff_continuous_restrict.mpr
      apply ((hc j).comp_continuous (seedPoint_continuous H) (seedPoint_mem H)).congr
      intro u
      change f (seedPoint H u) j = b u.val
      simp [b, u.property]
    have h₂ : ContinuousOn (fun _ : ℂ => (0 : ℝ)) Dᶜ := continuousOn_const
    have hM := h₁.measurable_piecewise h₂ ThinPartChamberTopology.domain_open.measurableSet
    convert hM.comp NativeTrialBranchSeed.branchCoordinate_measurable using 1
    funext x
    by_cases hx : affineCoordinate x ∈ D <;> simp [openSeed, b, hx]
  · intro x _ j
    unfold openSeed
    split
    · exact hb j _ (seedPoint_mem H _)
    · simpa using hB

end Bolza.KYBall.OctagonTriangleReadout

#print axioms Bolza.KYBall.OctagonTriangleReadout.readout_bijOn
#print axioms Bolza.KYBall.OctagonTriangleReadout.branchLift_readout

#print axioms Bolza.KYBall.OctagonTriangleReadout.inverse_readout

#print axioms Bolza.KYBall.OctagonTriangleReadout.openSeed_readout

#print axioms Bolza.KYBall.OctagonTriangleReadout.openSeed_memLp
