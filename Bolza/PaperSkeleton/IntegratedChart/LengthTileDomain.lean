/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.NativeFundamentalDomain
import Bolza.ThetaFamily.OrbitSurface.PieceVolume

/-! A fundamental region obtained from placements of the four closed
hexagons in the native cover of the sewn theta double. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.LengthTileDomain

open Filter MeasureTheory Set
open HyperbolicPolygons.Hexagon (RightAngledHexagon)
open HyperbolicPolygons.Area (region)
open HyperbolicPants.Gluing (Piece)
open ThetaFamily.Double (incl_eq_iff)
open ThetaFamily.DoubleAtlasBall (pieceInclusion_isometry pieceOrientation)
open ThetaFamily.OrbitSurface.ConcreteAtlas (pieceCover)
open ThetaFamily.OrbitSurface.DoublePieces (pieceMap pieceMaps_cover pieceMap_overlap piece_side_null)
open ThetaFamily.OrbitSurface.ReflectionVolume (pieceMotion_measurePreserving)
open ThinPartAmbientCharts (action)
open ThinPartUniformizingAction (nativeSL2)
open scoped UpperHalfPlane MatrixGroups Pointwise

/-- The actual developed motion of one of the four hexagons. -/
def motion (a : Bool × Bool → SL(2, ℝ)) (i : Bool × Bool) : ℍ ≃ᵢ ℍ :=
  nativeSL2 (a i) * pieceOrientation i.2

def tile (H : RightAngledHexagon) (a : Bool × Bool → SL(2, ℝ)) (i : Bool × Bool) : Set ℍ :=
  motion a i '' region H

private theorem side_image_null (H : RightAngledHexagon)
    (a : Bool × Bool → SL(2, ℝ)) (i : Bool × Bool) :
    (volume : Measure ℍ) (motion a i '' ⋃ j, H.side j) = 0 := by
  let m := motion a i
  have hm : MeasurePreserving (m : ℍ → ℍ) volume volume :=
    pieceMotion_measurePreserving i.2 (a i)
  have he : MeasurableEmbedding (m : ℍ → ℍ) := m.toHomeomorph.measurableEmbedding
  calc
    _ = (Measure.map m (volume : Measure ℍ)) (m '' ⋃ j, H.side j) :=
      congrArg (fun μ : Measure ℍ => μ (m '' ⋃ j, H.side j)) hm.map_eq.symm
    _ = 0 := by
      rw [he.map_apply, preimage_image_eq _ m.injective]
      exact piece_side_null H

variable {H : RightAngledHexagon} {t : Fin 3 → ℝ} {a : Bool × Bool → SL(2, ℝ)}

/-- Two different lifted tiles overlap only on a null set. -/
theorem tiles_aedisjoint
    (ha : ∀ i (p : Piece H), (pieceCover H t).pr (motion a i p.val) = pieceMap H t i p) :
    Pairwise (fun i j => AEDisjoint (volume : Measure ℍ) (tile H a i) (tile H a j)) := by
  intro i j hij
  change (volume : Measure ℍ) (tile H a i ∩ tile H a j) = 0
  apply measure_mono_null (t := motion a i '' ⋃ j, H.side j) _ (side_image_null H a i)
  rintro z ⟨⟨p, hp, hzp⟩, ⟨q, hq, hzq⟩⟩
  have hproj : pieceMap H t i ⟨p, hp⟩ = pieceMap H t j ⟨q, hq⟩ :=
    (ha i ⟨p, hp⟩).symm.trans
      ((congrArg (pieceCover H t).pr (hzp.trans hzq.symm)).trans (ha j ⟨q, hq⟩))
  exact ⟨p, pieceMap_overlap H t hij hproj, hzp⟩

/-- Deck translates of the tile union cover the native plane. -/
theorem translates_cover
    (ha : ∀ i (p : Piece H), (pieceCover H t).pr (motion a i p.val) = pieceMap H t i p) :
    ∀ z : ℍ, ∃ (g : (pieceCover H t).G) (i : Bool × Bool) (p : Piece H),
      (g : ℍ ≃ᵢ ℍ) (motion a i p.val) = z := by
  intro z
  obtain ⟨i, p, hp⟩ := pieceMaps_cover H t ((pieceCover H t).pr z)
  obtain ⟨g, hg⟩ := ((pieceCover H t).fiber_eq _ z).mp ((ha i p).trans hp)
  exact ⟨g, i, p, hg⟩

/-- The union of these four placements is a fundamental region for the
actual deck group. No separation of boundary representatives is needed. -/
theorem tiles_fundamental
    (ha : ∀ i (p : Piece H), (pieceCover H t).pr (motion a i p.val) = pieceMap H t i p) :
    letI := action (pieceCover H t).G
    IsFundamentalDomain (pieceCover H t).G (⋃ i, tile H a i) (volume : Measure ℍ) := by
  classical
  let D := pieceCover H t
  letI := action D.G
  letI : Countable D.G := SpectralTrace.NativeFundamentalDomain.countable D.G D.localDisjoint
  let T := ⋃ i, tile H a i
  have compactTile (i : Bool × Bool) : IsCompact (tile H a i) :=
    (HyperbolicPants.Topology.region_compact H).image (motion a i).continuous
  have hT : MeasurableSet T := (isCompact_iUnion compactTile).isClosed.measurableSet
  have hpres (g : D.G) : MeasurePreserving (fun z : ℍ => g • z) volume volume :=
    SpectralTrace.NativeDeckVolume.measurePreserving D.G D.localDisjoint
      (ThinPartIsometryAnalytic.groups_analytic D.G) g
  refine IsFundamentalDomain.mk'' hT.nullMeasurableSet
    (Eventually.of_forall fun z => ?_) (fun g hg => ?_)
    (fun g => (hpres g).quasiMeasurePreserving)
  · obtain ⟨g, i, p, hgp⟩ := translates_cover ha z
    have he : g • motion a i p.val = z := hgp
    refine ⟨g⁻¹, ?_⟩
    rw [← he, inv_smul_smul]
    exact mem_iUnion.mpr ⟨i, p.val, p.property, rfl⟩
  · change (volume : Measure ℍ) ((g • T) ∩ T) = 0
    apply measure_mono_null (t := ⋃ i, motion a i '' ⋃ j, H.side j) _
      (measure_iUnion_null (side_image_null H a))
    rintro z ⟨hp, hq⟩
    rw [← Set.image_smul] at hp
    obtain ⟨w, hw, hwz⟩ := hp
    obtain ⟨i, p, hpr, hpw⟩ := mem_iUnion.mp hw
    obtain ⟨j, q, hqr, hqz⟩ := mem_iUnion.mp hq
    have hdeck : (g : ℍ ≃ᵢ ℍ) (motion a i p) = motion a j q := by
      rw [hpw, hqz]
      exact hwz
    have hproj : pieceMap H t i ⟨p, hpr⟩ = pieceMap H t j ⟨q, hqr⟩ :=
      (ha i ⟨p, hpr⟩).symm.trans
        (((D.fiber_eq _ _).mpr ⟨g, hdeck⟩).trans (ha j ⟨q, hqr⟩))
    by_cases hij : j = i
    · subst j
      have hSame := (incl_eq_iff H t i.1 i.1 _ _).mp hproj
      have hPoint : (⟨p, hpr⟩ : Piece H) = ⟨q, hqr⟩ :=
        (pieceInclusion_isometry H i.2).injective (hSame.resolve_right fun h => h.1 rfl).2
      have hfixed : (g : ℍ ≃ᵢ ℍ) (motion a i p) = motion a i p :=
        hdeck.trans (congrArg (fun r : Piece H => motion a i r.val) hPoint).symm
      obtain ⟨V, hV, hd⟩ := D.localDisjoint (motion a i p)
      have hm := mem_of_mem_nhds hV
      exact (hg (hd g ⟨_, ⟨_, hm, hfixed⟩, hm⟩)).elim
    · exact mem_iUnion.mpr ⟨j, q, pieceMap_overlap H t hij hproj.symm, hqz⟩

end Bolza.PaperSkeleton.IntegratedChart.LengthTileDomain

#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthTileDomain.tiles_aedisjoint
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthTileDomain.translates_cover
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthTileDomain.tiles_fundamental
