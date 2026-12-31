/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaWalls
import Bolza.PeakTraceLemmasWallContact
import Mathlib.Topology.Subpath

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaWallContraction

open Set Model Geodesics
open HyperbolicPolygons.Lines PeakTraceLemmasWallContact
open ThinPartNativeHalfspaces
open HighSystoleGeometryBetaWalls
open scoped UpperHalfPlane

private theorem segment_avoids_wall (L : GeodesicLine) (g : C(unitInterval, ℍ))
    (hg : ∀ t, g t ∉ L.carrier) (s t : unitInterval) :
    pathPoint (g t) (g 0) s ∉ L.carrier := by
  let a : Path (g 0) (g 1) := ⟨g, rfl, rfl⟩
  intro h
  obtain ⟨u, hu⟩ := path_hits_wall_of_chord_hit L (a.subpath 0 t).symm (hg t) (hg 0) h
  have hv : (a.subpath 0 t).symm u ∈ range (a.subpath 0 t).symm := mem_range_self u
  rw [Path.symm_range, Path.range_subpath_of_le a 0 t (show (0 : unitInterval) ≤ t from t.property.1)]
    at hv
  obtain ⟨v, _, hv⟩ := hv
  apply hg v
  change a v ∈ L.carrier
  rw [hv]
  exact hu

/-- A lifted loop avoiding a cuff can be contracted towards its starting
point without the projected segments meeting that cuff. -/
theorem projected_contraction_avoids_cuff {X : Surface} (c : SimpleGeodesic X)
    (g : C(unitInterval, ℍ)) (hg : ∀ t, X.projection (g t) ∉ range c.path)
    (s t : unitInterval) :
    X.projection (pathPoint (g t) (g 0) s) ∉ range c.path := by
  obtain ⟨L, hL⟩ := exists_lifted_cuff_walls c
  intro hc
  have hm : pathPoint (g t) (g 0) s ∈ ⋃ i, (L i).carrier := by
    rw [hL]
    exact hc
  obtain ⟨i, hi⟩ := mem_iUnion.mp hm
  apply segment_avoids_wall (L i) g _ s t hi
  intro u hu
  apply hg u
  have hw : g u ∈ ⋃ j, (L j).carrier := mem_iUnion.mpr ⟨i, hu⟩
  rwa [hL] at hw

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaWallContraction
