/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeMarkedTrialBranch
import Bolza.KYBall.NativeMarkedTrialKleinCover
import Bolza.KYBall.NativeMarkedClosedChamber
import Batteries.Tactic.OpenPrivate

/-! Read the literal folded load on the open tiles of the actual marked cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeMarkedTrialOpenLoad

open GluedCurve Set Topology
open scoped UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open ThinPartFermi (Plane)
open ThinPartCoordinateChambers (Label V motion chamber)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding)
open NativeMarkedClosedChamber (CenterMark MidpointMark)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2EOctagonBelyiSide.SectorReflection (mirror)
open R2FMetricTransport.Base (BiholomorphicComparison)
open OctagonMarkedInterior (point)
open OctagonTrialFold (extend)
open OctagonTriangleReadout (openSeed)
open OctagonTriangleInteriors (reflectedRegion)
open NativeMarkedTrialTessellation (TileIndex tileIsometry inverseLabel)
open NativeMarkedTrialKleinCover (kleinOpenTile kleinOpenTile_open)
open NativeKleinMetric (upperPoint)
open NativeKleinPatch (upperPoint_coordinates)

open private liftPoint liftPoint_bijective from Bolza.KYBall.OctagonTriangleReadout
open private image_open_eq from Bolza.KYBall.NativeMarkedClosedChamber

local notation "C" => ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0
local notation "coord" => SphereGeneratorAction.coordinates

variable (G : Geometry) {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))

private theorem reference_open_value (e : ℍ ≃ᵢ ℍ)
    (he : ∀ z, coord (point G F (e z)) = coord (point G F z))
    (H : reflectedRegion ≃ₜ (C).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = point G F (e z))
    (f : Plane → V) (z : reflectedRegion) :
    extend (openSeed H f) (coord (point G F z.val)) = f (KleinOctagonMirrors.coordinates (mirror z.val)) := by
  obtain ⟨p, hp⟩ := liftPoint_bijective.surjective z
  rw [← hp]
  have h := NativeMarkedTrialBranch.folded_branch G F e H hH f p.property
  rw [OctagonReflectedDifferential.lift_eq (KleinOctagonMirrorBijection.triangle_d_pos p.property), he] at h
  change extend (openSeed H f) (coord (point G F (liftPoint p).val)) = f p.val at h
  have hk : KleinOctagonMirrors.coordinates (mirror (liftPoint p).val) = p.val :=
    OctagonKleinCayley.coordinates_reflectedLift p.val
      (KleinOctagonMirrorBijection.triangle_d_pos p.property)
  rw [hk]
  exact h

/-- Any literal open seed, including the load, transports by the
same marked signed labels as the trial. -/
theorem fold_on_open_tile (hc : CenterMark F) (hm : MidpointMark F) (e : ℍ ≃ᵢ ℍ)
    (he : ∀ z, coord (point G F (e z)) = coord (point G F z))
    (H : reflectedRegion ≃ₜ (C).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = point G F (e z))
    (f : Plane → V) (i : TileIndex) (l : Label)
    (hl : ∀ z, coord (point G F (tileIsometry i z)) = motion l (coord (point G F z)))
    {p : Plane} (hp : p ∈ kleinOpenTile i) :
    extend (openSeed H f) (coord (point G F (upperPoint p))) =
      motion l (f (KleinOctagonMirrors.coordinates (mirror ((tileIsometry i).symm (upperPoint p))))) := by
  rcases hp with ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  rw [upperPoint_coordinates, (tileIsometry i).symm_apply_apply, hl]
  let x := coord (point G F z)
  have hch : x ∈ chamber := by
    have hx : x ∈ (coord ∘ point G F) '' reflectedRegion := ⟨z, hz, rfl⟩
    rw [image_open_eq G F hc hm] at hx
    exact hx.1
  have hnorm : motion (inverseLabel l) (motion l x) = x :=
    (motion l).symm_apply_apply x
  have hpre : motion (inverseLabel l) (motion l x) ∈ chamber := hnorm.symm ▸ hch
  rw [NativeTrialFoldedMoments.extend_of_open_label (openSeed H f) (inverseLabel l) hpre, hnorm]
  have hInv (v : V) : (motion (inverseLabel l)).symm v = motion l v := by
    apply (motion (inverseLabel l)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact ((motion l).symm_apply_apply v).symm
  rw [hInv, ← NativeTrialFoldedMoments.extend_eq_on_open_chamber (openSeed H f) hch,
    reference_open_value G F e he H hH f ⟨z, hz⟩]

theorem fold_open_tile_germ (hc : CenterMark F) (hm : MidpointMark F) (e : ℍ ≃ᵢ ℍ)
    (he : ∀ z, coord (point G F (e z)) = coord (point G F z))
    (H : reflectedRegion ≃ₜ (C).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = point G F (e z))
    (f : Plane → V) (i : TileIndex) (l : Label)
    (hl : ∀ z, coord (point G F (tileIsometry i z)) = motion l (coord (point G F z)))
    {p : Plane} (hp : p ∈ kleinOpenTile i) :
    (fun q => extend (openSeed H f) (coord (point G F (upperPoint q)))) =ᶠ[𝓝 p]
      (fun q => motion l (f (KleinOctagonMirrors.coordinates
        (mirror ((tileIsometry i).symm (upperPoint q)))))) := by
  filter_upwards [(kleinOpenTile_open i).mem_nhds hp] with q hq
  exact fold_on_open_tile G F hc hm e he H hH f i l hl hq

end Bolza.KYBall.NativeMarkedTrialOpenLoad

#print axioms Bolza.KYBall.NativeMarkedTrialOpenLoad.fold_on_open_tile
#print axioms Bolza.KYBall.NativeMarkedTrialOpenLoad.fold_open_tile_germ
