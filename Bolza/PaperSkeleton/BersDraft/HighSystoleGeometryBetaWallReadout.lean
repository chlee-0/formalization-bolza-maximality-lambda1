/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaPartitionDevelopment
public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaIdealReadout
import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaRimSigns
import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaWalls
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaWallReadout

open Set Model Geodesics ClosedGeodesics ClosedGeodesicsHomotopy ClosedGeodesicsLoops
open Straightening.Carriers Straightening.SimpleGeodesics Straightening.Simplicity
open HighSystoleGeometryBetaPartitionDevelopment HighSystoleGeometryBetaIsolatedLift
open HighSystoleGeometryBetaDiskBanks HighSystoleGeometryBetaIdealReadout
open HighSystoleGeometryBetaRimSigns HighSystoleGeometryBetaWalls
open PaperSkeleton.BersDraft.FiniteTraces.Realization (path_range_eq_periodic_range)
open HyperbolicPolygons.Lines MetricPants.LorentzLineMotion ThinPartUniformizingAction
open scoped UpperHalfPlane

/-- The signed real coordinate in the vertical chart of a translated wall. -/
def wallRe {X : Surface} {g : X.group} (A : AxisData X g) (k : X.group) (z : ℍ) : ℝ :=
  ((nativeSL2 A.matrix).symm ((k : ℍ ≃ᵢ ℍ).symm z)).re

theorem wallRe_zero_iff {X : Surface} {g : X.group} (A : AxisData X g) (k : X.group) (z : ℍ) :
    wallRe A k z = 0 ↔ z ∈ (k : ℍ ≃ᵢ ℍ) '' carrier g := by
  rw [wallRe, ← mem_axisCarrier_iff A, axisCarrier_eq_carrier]
  exact ⟨fun h => ⟨_, h, (k : ℍ ≃ᵢ ℍ).apply_symm_apply z⟩,
    fun ⟨_, h, e⟩ => by rw [← e, (k : ℍ ≃ᵢ ℍ).symm_apply_apply]; exact h⟩

private theorem normalized_old_line {X : Surface} {g : X.group} (A : AxisData X g)
    (k : X.group) {c₀ : SimpleGeodesic X} {z : ℍ} (hz : X.projection z ∈ range c₀.path) :
    ∃ L : GeodesicLine, (nativeSL2 A.matrix).symm ((k : ℍ ≃ᵢ ℍ).symm z) ∈ L.carrier ∧
      ∀ v ∈ L.carrier, X.projection ((k : ℍ ≃ᵢ ℍ) (nativeSL2 A.matrix v)) ∈ range c₀.path := by
  obtain ⟨W, hW⟩ := exists_lifted_cuff_walls c₀
  have hm : z ∈ ⋃ j, (W j).carrier := by
    rw [hW]
    exact hz
  obtain ⟨j, hj⟩ := mem_iUnion.mp hm
  let e := (k : ℍ ≃ᵢ ℍ).symm
  let E := (nativeSL2 A.matrix).symm
  let L := transportLine E (transportLine e (W j))
  have he : L.carrier = E '' (e '' (W j).carrier) := by
    dsimp only [L]
    rw [transportLine_carrier, transportLine_carrier]
  refine ⟨L, ?_, ?_⟩
  · rw [he]
    exact ⟨e z, ⟨z, hj, rfl⟩, rfl⟩
  intro v hv
  rw [he] at hv
  obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hv
  change X.projection (e.symm (E.symm (E (e w)))) ∈ range c₀.path
  rw [E.symm_apply_apply, e.symm_apply_apply]
  have hh : w ∈ X.projection ⁻¹' range c₀.path := hW ▸ mem_iUnion.mpr ⟨j, hw⟩
  exact hh

private theorem readout_translated_anchor {X : Surface} {g : X.group} {A : AxisData X g}
    {G : C(ℝ, ℍ)} (B : RootTraceBanks A G) (c₀ β : SimpleGeodesic X)
    {pTrace : Set X.carrier} (hproj : MapsTo X.projection (range G) pTrace)
    (hdp : Disjoint pTrace (range c₀.path)) (hdβ : Disjoint (range β.path) (range c₀.path))
    (hβ : X.projection '' carrier g = range β.path)
    (k : X.group) {z : ℍ} (hz : X.projection z ∈ range c₀.path)
    {b : Bool} (hb : z ∈ (k : ℍ ≃ᵢ ℍ) '' B.split.bank b) :
    ∃ q ∈ range (B.rim b), wallRe A k z * q.im < 0 := by
  let e : ℍ ≃ᵢ ℍ := k
  let E := nativeSL2 A.matrix
  have hz' : e.symm z ∈ B.split.bank b := by
    obtain ⟨v, hv, he⟩ := hb
    rwa [← he, e.symm_apply_apply]
  obtain ⟨L, hL, hLproj⟩ := normalized_old_line A k hz
  have hd : Disjoint L.carrier (E.symm '' range G) := by
    apply Set.disjoint_left.mpr
    rintro _ h ⟨v, hv, rfl⟩
    have hc := hLproj _ h
    change X.projection ((k : ℍ ≃ᵢ ℍ) (E (E.symm v))) ∈ range c₀.path at hc
    rw [E.apply_symm_apply, projection_invariant] at hc
    exact Set.disjoint_left.mp hdp (hproj hv) hc
  have hn : wallRe A k z ≠ 0 := by
    intro he
    obtain ⟨v, hv, rfl⟩ := (wallRe_zero_iff A k z).mp he
    have hm : X.projection v ∈ range β.path := hβ ▸ mem_image_of_mem _ hv
    exact Set.disjoint_left.mp hdβ hm ((projection_invariant X k v) ▸ hz)
  exact exists_rim_readout B L hd hz' hL hn

private theorem compare_rim_products {a b u v : ℝ} (hu : a * u < 0) (hv : b * v < 0) :
    0 < (a * b) * (u * v) := by
  rw [mul_mul_mul_comm]
  exact mul_pos_of_neg_of_neg hu hv

/-- The two anchors have opposite strict signs at the selected native
geodesic wall and equal strict signs at all distinct translated walls. -/
theorem exists_anchor_wall_signs {X : Surface} (c₀ β : SimpleGeodesic X)
    {x : X.carrier} (p : Path x x) (hp : InjOn p {t : unitInterval | (t : ℝ) < 1})
    (hf : FreeHomotopic X p β.path) (hc : IsPreconnected (range p)ᶜ)
    (hdp : Disjoint (range p) (range c₀.path)) (hdβ : Disjoint (range β.path) (range c₀.path)) :
    ∃ (g : X.group) (A : AxisData X g) (z : Bool → ℍ),
      g ≠ 1 ∧ (∀ k : X.group, ¬ Crosses g (k * g * k⁻¹)) ∧
      X.projection '' carrier g = range β.path ∧
      (∀ b, X.projection (z b) = c₀.path 0) ∧
      wallRe A 1 (z false) * wallRe A 1 (z true) < 0 ∧
      ∀ k : X.group, (k : ℍ ≃ᵢ ℍ) '' carrier g ≠ carrier g →
        0 < wallRe A k (z false) * wallRe A k (z true) := by
  have hy : c₀.path 0 ∉ range p := fun h => Set.disjoint_left.mp hdp h (mem_range_self 0)
  obtain ⟨g, A, G, B, z, hg, hrep, hlen, hproj, hG, _, hz, hb, ho⟩ :=
    exists_partition_development β p hp hf hc hy
  have hβ : X.projection '' carrier g = range β.path :=
    (simpleGeodesic_range_eq_projected_carrier β A hrep hlen).symm.trans
      (path_range_eq_periodic_range β).symm
  have hread (k : X.group) (b d : Bool)
      (h : z b ∈ (k : ℍ ≃ᵢ ℍ) '' B.split.bank d) :
      ∃ q ∈ range (B.rim d), wallRe A k (z b) * q.im < 0 := by
    apply readout_translated_anchor B c₀ β (lifted_trace_projects p G hproj hG) hdp hdβ hβ k _ h
    rw [hz]
    exact mem_range_self 0
  have hnc := no_crossing_conjugate_of_axis_injective A (simpleGeodesic_axis_injective β A hrep hlen)
  refine ⟨g, A, z, hg.1, hnc, hβ, hz, ?_, ?_⟩
  · have h₀ (b : Bool) : z b ∈ ((1 : X.group) : ℍ ≃ᵢ ℍ) '' B.split.bank b :=
      ⟨z b, hb b, rfl⟩
    obtain ⟨u, hu, hs⟩ := hread 1 false false (h₀ false)
    obtain ⟨v, hv, ht⟩ := hread 1 true true (h₀ true)
    have hne {a b : ℝ} (h : a * b < 0) : b ≠ 0 := fun e => by rw [e, mul_zero] at h; exact (lt_irrefl _) h
    have huv := opposite_rim_height_of_mem (B.rim_injective false) (B.rim_injective true)
      (B.rim_sphere false) (B.rim_sphere true) B.rim_inter hu hv (hne hs) (hne ht)
    exact ((mul_pos_iff.mp (compare_rim_products hs ht)).resolve_left
      (fun h => (not_lt_of_ge h.2.le) huv)).1
  · intro k hk
    obtain ⟨d, hd⟩ := ho k hk
    obtain ⟨u, hu, hs⟩ := hread k false d (hd false)
    obtain ⟨v, hv, ht⟩ := hread k true d (hd true)
    have hne {a b : ℝ} (h : a * b < 0) : b ≠ 0 := fun e => by rw [e, mul_zero] at h; exact (lt_irrefl _) h
    have huv := same_rim_height_product (B.rim_injective d) (B.rim_sphere d) hu hv (hne hs) (hne ht)
    exact ((mul_pos_iff.mp (compare_rim_products hs ht)).resolve_right
      (fun h => (not_lt_of_ge huv.le) h.2)).1

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaWallReadout
