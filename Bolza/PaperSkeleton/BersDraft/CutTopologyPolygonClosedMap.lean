/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyDenseGluing
public import Bolza.PaperSkeleton.BersDraft.CutTopologyPolygonInteriorDomain
import Bolza.PaperSkeleton.BersDraft.CutTopologyCollarRegions
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyPolygonClosedMap

open Set Topology Metric Model Geodesics
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyDirichletChambers
open CutTopologyCutCore CutTopologyPolygonBoundary CutTopologyPolygonCollarSign
open CutTopologyPolygonInteriorDomain CutTopologyTubeCoordinates CutTopologySignedTubeExtension
open CutTopologyClosedHalfCompression CutTopologyHalfPatches CutTopologyCollarRegions
open CutTopologyDenseGluing ThinPartNativeHalfspaces
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffAxes c} {D : CuffCollars c} {x z : ℍ}

/-- The compatibility of a chosen core compression with the closed collar formula. -/
def HasClosedHalfFormula (C : CutCore D) : Prop :=
  ∀ (q : Fin 3 × Bool) (p : Ioo (0 : ℝ) 2 × UnitAddCircle)
    (hp : halfMap D (le_rfl : (0 : ℝ) ≤ 0) q p ∈ cuffComplement c),
    (C.compression ⟨halfMap D (le_rfl : (0 : ℝ) ≤ 0) q p, hp⟩).val =
      closedHalfCompression D q (⟨p.1.val, p.1.property.1.le, p.1.property.2⟩, p.2)

theorem exists_compatible_cutCore (D : CuffCollars c) :
    ∃ C : CutCore D, HasClosedHalfFormula C :=
  CutTopologyCompressionBoundaryFormula.exists_cutCore_with_closed_half_formula D

def interiorMap (C : CutCore D) (hz : z ∈ cellWithoutCuffs c x)
    (p : interiorDomain A x z) : X.carrier :=
  (C.compression ⟨polygonProjection p.val, polygonProjection_mem_complement hz p⟩).val

/-- A signed patch of a polygon has its image in one closed half of a cuff tube. -/
structure SignedPatch (D : CuffCollars c) (A : CuffAxes c) (x z : ℍ) where
  cuff : Fin 3
  sign : Bool
  domain : Set (weakRegion A x z)
  open_domain : IsOpen domain
  inTube : ∀ p : domain, polygonProjection p.val ∈ D.tube cuff
  signed : ∀ p : domain, 0 ≤ signedValue sign (tubeRadius D cuff ⟨polygonProjection p.val, inTube p⟩)

def SignedPatch.map (P : SignedPatch D A x z) (p : P.domain) : X.carrier :=
  signedTubeExtension D P.cuff P.sign ⟨polygonProjection p.val, P.inTube p⟩

private theorem SignedPatch.continuous_map (P : SignedPatch D A x z) : Continuous P.map :=
  (signedTubeExtension_continuous D P.cuff P.sign).comp
    ((polygonProjection_continuous.comp continuous_subtypeVal).subtype_mk _)

private def SignedPatch.extension (P : SignedPatch D A x z) (C : CutCore D)
    (hC : HasClosedHalfFormula C) (hz : z ∈ cellWithoutCuffs c x) :
    ExtensionPatch (interiorMap (A := A) C hz) where
  domain := P.domain
  open_domain := P.open_domain
  map := P.map
  continuous_map := P.continuous_map
  agrees p hp :=
    (signedTubeExtension_agrees C hC P.cuff P.sign ⟨_, P.inTube p⟩
      (polygonProjection_mem_complement hz ⟨p.val, hp⟩) (P.signed p)).symm

private def offCuffPatch (C : CutCore D) (hz : z ∈ cellWithoutCuffs c x) :
    ExtensionPatch (interiorMap (A := A) C hz) where
  domain := polygonProjection ⁻¹' cuffComplement c
  open_domain := by
    have ho : IsOpen (cuffComplement c) := by
      change IsOpen ((⋃ i, range (c i).path)ᶜ : Set X.carrier)
      rw [← clearAt_zero D]
      exact clearAt_open D (by norm_num)
    exact ho.preimage polygonProjection_continuous
  map := fun p => (C.compression ⟨polygonProjection p.val, p.property⟩).val
  continuous_map := continuous_subtypeVal.comp (C.compression.continuous.comp
    ((polygonProjection_continuous.comp continuous_subtypeVal).subtype_mk _))
  agrees _ _ := rfl

/-- Every point of a polygon in a cuff tube has an open signed patch. -/
theorem exists_signedPatch (D : CuffCollars c) (hz : z ∈ cellWithoutCuffs c x)
    (hz' : coordinates z ∈ interior (weakRegion A x z)) (p : weakRegion A x z)
    (i : Fin 3) (hi : polygonProjection p ∈ D.tube i) :
    ∃ P : SignedPatch D A x z, P.cuff = i ∧ p ∈ P.domain := by
  obtain ⟨r, hr, hball, b, hb⟩ := exists_polygon_collar_sign (w := polygonLift p) D i hz hz' hi
  have hball' : ball p.val r ⊆ tubeCoordinates D i := by
    rw [← coordinates_polygonLift p]
    exact hball
  let U : Set (weakRegion A x z) := Subtype.val ⁻¹' ball p.val r
  let v (s : U) : tubeCoordinates D i := ⟨s.val.val, hball' s.property⟩
  have he (s : U) : tubeLift D i (v s) = polygonLift s.val :=
    coordinates_injective ((coordinates_tubeLift D i (v s)).trans (coordinates_polygonLift s.val).symm)
  have hTube (s : U) : polygonProjection s.val ∈ D.tube i := by
    have h := tubeLift_projects_into_tube D i (v s)
    rw [he s] at h
    exact h
  have hsign (s : U) : 0 ≤ signedValue b (tubeRadius D i ⟨polygonProjection s.val, hTube s⟩) := by
    have ht : tubeProjection D i (v s) = ⟨polygonProjection s.val, hTube s⟩ :=
      Subtype.ext (congrArg X.projection (he s))
    rw [← ht]
    apply hb
    rw [coordinates_polygonLift p]
    exact ⟨s.val.property, s.property⟩
  exact ⟨⟨i, b, U, isOpen_ball.preimage continuous_subtypeVal, hTube, hsign⟩,
    rfl, mem_ball_self hr⟩

/-- The closed polygon map carries the chosen compression and its signed formulas. -/
structure ClosedMap (C : CutCore D) (hz : z ∈ cellWithoutCuffs c x) where
  map : weakRegion A x z → X.carrier
  continuous_map : Continuous map
  offCuff : ∀ (p : weakRegion A x z) (hp : polygonProjection p ∈ cuffComplement c),
    map p = (C.compression ⟨polygonProjection p, hp⟩).val
  onPatch : ∀ (P : SignedPatch D A x z) (p : P.domain), map p.val = P.map p

/-- Extend the compression to the entire polygon. The same map satisfies
all admissible signed formulas, including on patch overlaps. -/
theorem exists_closedMap (C : CutCore D) (hC : HasClosedHalfFormula C)
    (hz : z ∈ cellWithoutCuffs c x) (hz' : coordinates z ∈ interior (weakRegion A x z)) :
    Nonempty (ClosedMap (A := A) C hz) := by
  classical
  have cover (p : weakRegion A x z) : ∃ P : ExtensionPatch (interiorMap (A := A) C hz), p ∈ P.domain := by
    by_cases hp : polygonProjection p ∈ cuffComplement c
    · exact ⟨offCuffPatch C hz, hp⟩
    · have h : polygonProjection p ∈ ⋃ i, range (c i).path := by
        by_contra hn
        exact hp hn
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      obtain ⟨P, _, hP⟩ := exists_signedPatch D hz hz' p i
        (CutTopologySignedEdgeCopies.cuff_subset_tube D i hi)
      exact ⟨P.extension C hC hz, hP⟩
  obtain ⟨F, hF, hpatch⟩ := exists_extension (interiorDomain_dense hz') cover
  exact ⟨⟨F, hF, fun p hp => hpatch (offCuffPatch C hz) ⟨p, hp⟩,
    fun P p => hpatch (P.extension C hC hz) p⟩⟩

end Bolza.PaperSkeleton.BersDraft.CutTopologyPolygonClosedMap
