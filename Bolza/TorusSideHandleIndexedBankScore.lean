/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleBankRadiusSamples
public import Bolza.TorusSideHandleBankEdgeHeight
import all Bolza.TorusTwoHoledCutPolygonSigns
import all Bolza.PaperSkeleton.BersDraft.CutMeshExistSignedAffineBank
import Bolza.PaperSkeleton.ClosedGeodesicsLoops
import Bolza.ThinPartCellRadial
import Mathlib.Tactic.Linarith

@[expose] public section
set_option autoImplicit false

namespace Bolza.TorusSideHandleIndexedBankScore

open Set Metric Filter Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.ClosedGeodesicsLoops (projection_continuous)
open PaperSkeleton.BersDraft.CutTopologyHalfPatches (signedValue)
open PaperSkeleton.BersDraft.CutMeshExistSignedAffineBank (sign_agrees_with_score)
open PaperSkeleton.BersDraft.CutMeshExistSlotHeight PaperSkeleton.BersDraft.CutMeshExistSlotHalves
open HyperbolicPolygons.Lines HyperbolicPolygons.Hexagon
open ThinPartNativeHalfspaces
open ThinPartCellRadial (coordinates_openMap)
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutPolygonSigns TorusTwoHoledCutSignedExtension
open TorusSideHandleBankRadiusSamples TorusSideHandleBankEdgeHeight
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X}

/-- In a lifted cuff chart, the weak signed radius agrees with the
appropriate multiple of the affine wall score. -/
theorem indexed_radius_sign_of_local_cuff (A : Collars c) (q : Fin n × Bool)
    (L : GeodesicLine) (z : ℍ) (hz : X.projection z ∈ range (c q.1).path)
    {r : ℝ} (hr : 0 < r)
    (hline : ∀ u ∈ ball z r, X.projection u ∈ range (c q.1).path ↔ u ∈ L.carrier) :
    ∃ d : ℝ, d ≠ 0 ∧ ∀ᶠ u in 𝓝 z, ∀ h : X.projection u ∈ A.tube q.1,
      (0 ≤ signedValue q.2 (radius A q.1 ⟨X.projection u, h⟩)) ↔
        0 ≤ d * affineScore L (coordinates u) := by
  let O := ball z r ∩ X.projection ⁻¹' A.tube q.1
  have hO : IsOpen O := isOpen_ball.inter ((A.openTube q.1).preimage (projection_continuous X))
  have hzT : X.projection z ∈ A.tube q.1 := by
    obtain ⟨θ, hθ⟩ := (A.centerTrace q.1).symm.le hz
    change (A.chart q.1 (PaperSkeleton.BersDraft.CutTopologyCuffCylinder.center, θ)).val = X.projection z at hθ
    exact hθ ▸ (A.chart q.1 (PaperSkeleton.BersDraft.CutTopologyCuffCylinder.center, θ)).property
  have hzO : z ∈ O := ⟨mem_ball_self hr, hzT⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
    (coordinates_openMap O hO) (coordinates z) (mem_image_of_mem coordinates hzO)
  let V := tubeCoordinates A q.1
  have hV : ball (coordinates z) ε ⊆ V := by
    intro p hp
    obtain ⟨u, hu, rfl⟩ := hball hp
    exact mem_image_of_mem coordinates hu.2
  let f (p : V) := signedValue q.2 (radius A q.1 (projectTube A q.1 p))
  have hf : Continuous f := by
    have h := (radius_continuous A q.1).comp (projectTube_continuous A q.1)
    cases hq : q.2
    · simpa [f, signedValue, hq, Function.comp_def] using h.neg
    · simpa [f, signedValue, hq, Function.comp_def] using h
  have hzero (p : V) (hp : p.val ∈ ball (coordinates z) ε) :
      f p = 0 ↔ affineScore L p.val = 0 := by
    obtain ⟨u, hu, he⟩ := hball hp
    have ht : liftTube A q.1 p = u :=
      coordinates_injective ((liftTube_coordinates A q.1 p).trans he.symm)
    have hfr : f p = 0 ↔ radius A q.1 (projectTube A q.1 p) = 0 := by
      cases hq : q.2 <;> simp [f, signedValue, hq]
    rw [hfr, radius_zero_iff]
    change X.projection (liftTube A q.1 p) ∈ range (c q.1).path ↔ _
    rw [ht, hline u hu.1, ← he]
    exact carrier_iff_equation L u
  let U := coordinates ⁻¹' ball (coordinates z) ε
  have hU : IsOpen U := isOpen_ball.preimage coordinates_continuous
  have hzU : z ∈ U := mem_ball_self hε
  let lift (u : U) : V := ⟨coordinates u.val, hV u.property⟩
  have hval (u : U) (h : X.projection u.val ∈ A.tube q.1) :
      projectTube A q.1 (lift u) = ⟨X.projection u.val, h⟩ :=
    Subtype.ext (congrArg X.projection (coordinates_injective (liftTube_coordinates A q.1 (lift u))))
  obtain ⟨p, hp, ht, hpos⟩ := exists_strict_signed_radius A q.1 q.2 hU hzU hz
  obtain ⟨v, hv, ht', hneg⟩ := exists_strict_signed_radius A q.1 (!q.2) hU hzU hz
  have hp' : 0 < f (lift ⟨p, hp⟩) := by
    change 0 < signedValue q.2 (radius A q.1 (projectTube A q.1 (lift ⟨p, hp⟩)))
    rw [hval ⟨p, hp⟩ ht]
    exact hpos
  have hv' : f (lift ⟨v, hv⟩) < 0 := by
    change signedValue q.2 (radius A q.1 (projectTube A q.1 (lift ⟨v, hv⟩))) < 0
    rw [hval ⟨v, hv⟩ ht']
    cases hq : q.2 <;> simp [signedValue, hq] at hneg ⊢ <;> linarith only [hneg]
  obtain ⟨d, hd, hsign⟩ := sign_agrees_with_score L (coordinates z) hV f hf hzero
    (lift ⟨p, hp⟩) (lift ⟨v, hv⟩) hp hv hp' hv'
  refine ⟨d, hd, ?_⟩
  filter_upwards [hU.mem_nhds hzU] with u hu ht
  have hs := hsign (lift ⟨u, hu⟩) hu
  change (0 ≤ signedValue q.2 (radius A q.1 (projectTube A q.1 (lift ⟨u, hu⟩)))) ↔
    0 ≤ d * affineScore L (coordinates u) at hs
  rw [hval ⟨u, hu⟩ ht] at hs
  exact hs

end Bolza.TorusSideHandleIndexedBankScore
