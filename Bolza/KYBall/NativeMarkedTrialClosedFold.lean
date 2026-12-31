/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeMarkedClosedChamber

/-! Evaluate the physical closed trial on any marked triangle branch. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeMarkedTrialClosedFold

open GluedCurve Set
open scoped UpperHalfPlane
open ThinPartCoordinateChambers (V Label motion)
open OctagonTriangleInteriors (reflectedRegion)
open OctagonMarkedInterior (point)
open OctagonTrialFold (closedChamber extend extend_motion extend_of_label normalized_unique)
open NativeMarkedClosedChamber (CenterMark MidpointMark closedSeed closedSeed_boundaryValues
  closedSeed_apply closedHomeomorph closedHomeomorph_apply closedReadout
  coordinates_injOn_closed_reflected)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2EOctagonBelyiSide.SectorReflection (mirror)
open R2FMetricTransport.Base (BiholomorphicComparison)
open WPNativeBolzaEvaluation (Geometry)

local notation "coord" => SphereGeneratorAction.coordinates

variable (G : Geometry) {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))
variable (hc : CenterMark F) (hm : MidpointMark F)

/-- In the native order (Z,X,Y), evaluate the literal columns at the
coordinates of the reflected reference point. -/
def referenceColumns (z : ℍ) : V :=
  fun i => OctagonTrialColumns.column (KleinOctagonMirrors.coordinates (mirror z)) (i + 2)

theorem seed_at_reference (z : closure reflectedRegion) :
    closedSeed G F hc hm (coord (point G F z.val)) = referenceColumns z.val := by
  let x := closedHomeomorph G F hc hm z
  have hx : (x : V) = coord (point G F z.val) := closedHomeomorph_apply G F hc hm z
  rw [← hx]
  funext i
  rw [closedSeed_apply G F hc hm x i, referenceColumns, closedReadout]
  change OctagonTrialColumns.column
      (KleinOctagonMirrors.coordinates (mirror (((closedHomeomorph G F hc hm).symm
        (closedHomeomorph G F hc hm z)).val))) (i + 2) = _
  rw [Homeomorph.symm_apply_apply]

/-- The reference-point value of the global fold transports by the same
signed label as the marked coordinates, including on the closed faces. -/
theorem folded_at_motion (z : closure reflectedRegion) (g : Label) :
    extend (closedSeed G F hc hm) (motion g (coord (point G F z.val))) =
      motion g (referenceColumns z.val) := by
  let x := closedHomeomorph G F hc hm z
  have hx : (x : V) = coord (point G F z.val) := closedHomeomorph_apply G F hc hm z
  have hseed := closedSeed_boundaryValues G F hc hm
  rw [← hx, extend_motion hseed x.property.2]
  congr 1
  have hunit := x.property.2
  have hch := x.property.1
  let one := NativeChamberLabels.perm (Equiv.refl (Fin 3))
  have h₁ : motion one (x : V) = x.val := by
    funext i
    simp [one, NativeChamberLabels.perm, ThinPartCoordinateChambers.motion_apply,
      ThinPartCoordinateChambers.sign]
  have hnorm : motion one (x : V) ∈ closedChamber := h₁.symm ▸ hch
  rw [extend_of_label hseed hunit one hnorm, h₁, hx, seed_at_reference G F hc hm z]
  apply (motion one).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  funext i
  simp [one, NativeChamberLabels.perm, ThinPartCoordinateChambers.motion_apply,
    ThinPartCoordinateChambers.sign]

include hc hm

/-- Two back-transports that normalize the same physical sphere coordinates
land at the same point of the closed reference triangle. -/
theorem reference_eq_of_normalizations (z w : closure reflectedRegion) (v : V) (g k : Label)
    (hz : motion g v = coord (point G F z.val))
    (hw : motion k v = coord (point G F w.val)) :
    z = w := by
  have hj (y : closure reflectedRegion) : coord (point G F y.val) ∈ closedChamber :=
    (closedHomeomorph_apply G F hc hm y) ▸ (closedHomeomorph G F hc hm y).property.1
  have he := normalized_unique (hz.symm ▸ hj z) (hw.symm ▸ hj w)
  apply Subtype.ext
  exact coordinates_injOn_closed_reflected G F z.property w.property (hz.symm.trans (he.trans hw))

end Bolza.KYBall.NativeMarkedTrialClosedFold

#print axioms Bolza.KYBall.NativeMarkedTrialClosedFold.seed_at_reference
#print axioms Bolza.KYBall.NativeMarkedTrialClosedFold.folded_at_motion
#print axioms Bolza.KYBall.NativeMarkedTrialClosedFold.reference_eq_of_normalizations
