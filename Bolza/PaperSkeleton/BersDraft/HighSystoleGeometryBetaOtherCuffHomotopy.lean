/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaDeckChord
public import Bolza.PaperSkeleton.ClosedGeodesicsHomotopy
import all Bolza.PaperSkeleton.Straightening.GeodesicLift
import Bolza.PeakTriple.CutAxisIncidence
import all Bolza.PeakTriple.CutFrontierOrbit
import all Bolza.PeakTriple.SeparatorSideConvex
import Bolza.PaperSkeleton.BersDraft.FiniteTraces.Realization
import Bolza.PaperSkeleton.Straightening.SimpleGeodesics

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaOtherCuffHomotopy

open Set Model Geodesics ClosedGeodesics ClosedGeodesicsLoops ClosedGeodesicsAxis
open ClosedGeodesicsHomotopy
open Straightening.Carriers Straightening.GeodesicLift Straightening.SimpleGeodesics
open MetricPants.LiftedSides MetricPants.FermiStrips
open PeakTriple.CutAxisIncidence (axis_incident_of_stabilizer)
open PeakTriple.CutFrontierOrbit (frontier_projection)
open PeakTriple.SeparatorSideConvex (chord_avoids_walls)
open PeakTraceLemmasWallFamily (cuff_walls)
open FiniteTraces.Realization (path_range_eq_periodic_range)
open ThinPartFanMeasure (spoke spoke_eq_range)
open HighSystoleGeometryBetaDeckChord
open scoped UpperHalfPlane

private theorem carrier_entered_chamber {X : Surface} (d : SimpleGeodesic X)
    {z : ℍ} (hz : X.projection z ∉ range d.path)
    {g : X.group} (a : AxisData X g)
    (hg : g ∈ stabilizer X (piece X (range d.path)ᶜ z))
    (hoff : Disjoint (X.projection '' carrier g) (range d.path)) :
    carrier g ⊆ piece X (range d.path)ᶜ z := by
  let U := (range d.path)ᶜ
  let C := piece X U z
  have ho : IsOpen U := (isCompact_range d.path.continuous).isClosed.isOpen_compl
  have ha : carrier g ⊆ X.projection ⁻¹' U :=
    fun w hw h => disjoint_left.mp hoff (mem_image_of_mem _ hw) h
  obtain ⟨w, hw, hcl⟩ := axis_incident_of_stabilizer d hz a hg
  have hwC : w ∈ C := by
    by_contra hn
    have hfront : w ∈ frontier C := by
      rw [(piece_open ho).frontier_eq]
      exact ⟨hcl, hn⟩
    have hf := frontier_projection ho hfront
    change X.projection w ∈ frontier U at hf
    rw [ho.frontier_eq] at hf
    exact hf.2 (ha hw)
  have hcon : IsPreconnected (carrier g) := by
    rw [← axisCarrier_eq_carrier a]
    have haxis : Continuous (axisLift a) :=
      (chart a).continuous.comp (continuous_const.prodMk continuous_id)
    exact isPreconnected_range haxis
  have he : C = piece X U w := connectedComponentIn_eq hwC
  change carrier g ⊆ C
  rw [he]
  exact hcon.subset_connectedComponentIn hw ha

private theorem spoke_mem_chamber {X : Surface} (d : SimpleGeodesic X) {z u v w : ℍ}
    (hu : u ∈ piece X (range d.path)ᶜ z) (hv : v ∈ piece X (range d.path)ᶜ z)
    (hw : w ∈ spoke u v) : X.projection w ∉ range d.path := by
  obtain ⟨W, _⟩ := cuff_walls d
  have hsets : (X.projection ⁻¹' range d.path)ᶜ = X.projection ⁻¹' (range d.path)ᶜ := rfl
  change u ∈ connectedComponentIn (X.projection ⁻¹' (range d.path)ᶜ) z at hu
  change v ∈ connectedComponentIn (X.projection ⁻¹' (range d.path)ᶜ) z at hv
  rw [← hsets] at hu hv
  rw [spoke_eq_range] at hw
  obtain ⟨t, rfl⟩ := hw
  exact chord_avoids_walls W hu hv t

/-- A hypothetical homotopy to a disjoint cuff can be placed in the
complement of the other cuff. Both lifts then lie in one chamber. -/
theorem cuff_homotopy_off_other {X : Surface} (c d : SimpleGeodesic X)
    (hcd : Disjoint (range c.path) (range d.path)) {x : X.carrier} (p : Path x x)
    (hp : ∀ t, p t ∉ range d.path)
    (h : FreeHomotopic X p c.path) :
    ∃ H : C(unitInterval × unitInterval, X.carrier),
      (∀ t, H (0, t) = p t) ∧ (∀ t, H (1, t) = c.path t) ∧
      (∀ s, H (s, 1) = H (s, 0)) ∧ ∀ w, H w ∉ range d.path := by
  obtain ⟨g, hg, _, hrep, hlen⟩ := simpleGeodesic_class X c
  obtain ⟨a⟩ := axisData_nonempty X g hg.1
  obtain ⟨G, hG, hGend⟩ := represents_of_freeHomotopic X g c.path p hrep h.symm
  have hproj (t : unitInterval) : X.projection (G t) = p t := congrFun hG t
  let U := (range d.path)ᶜ
  let C := piece X U (G 0)
  have hGC (t : unitInterval) : G t ∈ C := by
    apply (isPreconnected_range G.continuous).subset_connectedComponentIn (mem_range_self 0) ?_
      (mem_range_self t)
    rintro _ ⟨u, rfl⟩
    change X.projection (G u) ∉ range d.path
    rw [hproj]
    exact hp u
  have hstab : g ∈ stabilizer X C := fiber_motion_mem g (hGC 0) (hGC 1) hGend.symm
  have he : X.projection '' carrier g = range c.path :=
    ((path_range_eq_periodic_range c).trans
      (simpleGeodesic_range_eq_projected_carrier c a hrep hlen)).symm
  have haxis : carrier g ⊆ C := by
    have hz : X.projection (G 0) ∉ range d.path := by rw [hproj]; exact hp 0
    exact carrier_entered_chamber d hz a hstab (by rwa [he])
  obtain ⟨K, hK, hKend⟩ := hrep
  have hvar : eVariationOn K univ = ENNReal.ofReal (translationLength X g) :=
    (projection_variation X c.path K hK).symm.trans
      (c.variation.trans (congrArg ENNReal.ofReal hlen))
  obtain ⟨_, _, _, hKaxis⟩ := lift_on_axis a K hKend hvar
  have hKC (t : unitInterval) : K t ∈ C := haxis ((axisCarrier_eq_carrier a) ▸ hKaxis t)
  let H : C(unitInterval × unitInterval, X.carrier) :=
    ⟨fun w => X.projection (deckChord a (G w.2) (K w.2) w.1),
      (projection_continuous X).comp (continuous_deckChord_paths a G K)⟩
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · intro t
    exact (congrArg X.projection (deckChord_zero a (G t) (K t))).trans (hproj t)
  · intro t
    exact (congrArg X.projection (deckChord_one a (G t) (K t))).trans (congrFun hK t)
  · intro s
    change X.projection (deckChord a (G 1) (K 1) s) = X.projection (deckChord a (G 0) (K 0) s)
    rw [hGend, hKend, deckChord_equivariant, projection_invariant]
  · intro w
    exact spoke_mem_chamber d (hGC w.2) (hKC w.2) (deckChord_mem_spoke a _ _ _)

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaOtherCuffHomotopy
