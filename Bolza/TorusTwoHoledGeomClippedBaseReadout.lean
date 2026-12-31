/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledGeomClippedBaseTransport
import Bolza.PaperSkeleton.BersDraft.CutTopologyCoreFrontier
import Bolza.PaperSkeleton.BersDraft.CutTopologyFrontierSpokeSupport
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedDeckSpokes
import Bolza.PaperSkeleton.Straightening.Simplicity
import Bolza.ThinPartCellRadial

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledGeomClippedBaseReadout

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft
open CutMeshTriangleBoundary CutMeshFanBases CutMeshEqualityPantsNativeEdgeSupport
open CutMeshEqualityPantsRefinedDeckSpokes
open CutTopologyCoreFrontier CutTopologyCuffAxes CutTopologyDirichletChambers CutTopologyDirichletCuffs
open CutTopologyDirichletLines CutTopologyFrontierSpokeSupport CutTopologyPolygonBoundary
open PaperSkeleton.Straightening.Simplicity (projection_eq_iff_deck)
open HyperbolicPolygons.Lines
open ThinPartNativeDirichlet ThinPartNativeHalfspaces ThinPartFanMeasure ThinPartFanTriangles
open ThinPartCellRadial (coordinateHomeomorph)
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedBands TorusTwoHoledCutBankCoordinates
open TorusTwoHoledCutCompatibleCore TorusTwoHoledCutMarkedClipping TorusTwoHoledCutClippedTriangles
open TorusTwoHoledGeomClippedFaceSelection TorusTwoHoledGeomClippedParentReadout
open TorusTwoHoledGeomClippedParentSides TorusTwoHoledGeomClippedBaseTransport
open TorusTwoHoledGeomClippedRadialSewing
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {o : ℍ} {C : CompatibleCore A} {M : MarkedClipping c o} {d : ℕ}

private theorem base_cuff_trace (q : Face M) {u : (nativeTriangle M q).region}
    (hu : u.val ∈ openSpoke (baseLeft q.2) (baseRight q.2))
    (hc : X.projection u.val ∈ ⋃ i, range (c i).path) :
    ∃ i, MapsTo X.projection (spoke (baseLeft q.2) (baseRight q.2)) (range (c i).path) := by
  have hw : u.val ∈ cell X.group o ∩ (X.projection ⁻¹' ⋃ i, range ((c ∘ M.index) i).path) :=
    ⟨clipped_parent_subset_cell q u.property, (cuff_trace_eq M).symm ▸ hc⟩
  rw [intersect_cuff_preimage M.axes] at hw
  obtain ⟨j, hj⟩ := mem_iUnion.mp hw.2
  have hj' : u.val ∈ (wall j).carrier := (meetingLine_carrier j).symm ▸ hj
  have hF (w : ℍ) (hwS : w ∈ spoke (baseLeft q.2) (baseRight q.2)) :
      coordinates w ∈ frontier (weakRegion M.axes o (M.center q.1).val) := by
    rw [M.region_eq q.1]
    exact (base_spec q.2).2.2.2.2.1 ((spoke_mem_iff _ _ _).mp hwS)
  have hsub := frontier_spoke_subset_cuff_of_open_contact (M.center q.1).property.1 hF hu j hj'
  obtain ⟨g, hg⟩ := j.property.1
  have htrace : X.projection '' (wall j).carrier = range (c (M.index j.val.1)).path := by
    rw [show (wall j).carrier = j.val.2 from meetingLine_carrier j, hg]
    exact projected_translate M.axes j.val.1 g
  exact ⟨M.index j.val.1, fun w hwS => htrace ▸ mem_image_of_mem X.projection (hsub hwS)⟩

private theorem closed_base_readout_preconnected (S : ClippedFaceSelection C M d) (q : Face M) :
    IsPreconnected (parentCutPoint S q '' (Subtype.val ⁻¹' spoke (baseLeft q.2) (baseRight q.2))) := by
  have hc : IsInducing (coordinates : ℍ → _) := IsInducing.subtypeVal.comp coordinateHomeomorph.isInducing
  have hSp : IsPreconnected (spoke (baseLeft q.2) (baseRight q.2)) := by
    apply hc.isPreconnected_image.mp
    rw [coordinates_spoke]
    exact (show Convex ℝ (segment ℝ (coordinates (baseLeft q.2))
      (coordinates (baseRight q.2))) from convex_segment _ _).isPreconnected
  have hpre : IsPreconnected (Subtype.val ⁻¹' spoke (baseLeft q.2) (baseRight q.2) :
      Set (nativeTriangle M q).region) := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [image_preimage_eq_of_subset (fun z hz =>
      ⟨⟨z, baseSpoke_subset_triangle _ _ _ hz⟩, rfl⟩)]
    exact hSp
  exact hpre.image (parentCutPoint S q) (parent_cut_continuous S q).continuousOn

private theorem base_readout_stays_on_bank (S : ClippedFaceSelection C M d) (q : Face M)
    (i : Fin n) (hc : MapsTo X.projection (spoke (baseLeft q.2) (baseRight q.2)) (range (c i).path)) :
    ∃ b : Bool, ∀ w : (nativeTriangle M q).region, w.val ∈ spoke (baseLeft q.2) (baseRight q.2) →
      ∃ θ : UnitAddCircle, X.projection w.val = cuffPoint A i θ ∧
        parentCutPoint S q w = bankPoint A (i, b) θ := by
  let V := parentCutPoint S q '' (Subtype.val ⁻¹' spoke (baseLeft q.2) (baseRight q.2))
  have hpre : IsPreconnected V := closed_base_readout_preconnected S q
  have hcover : V ⊆ bank A (i, false) ∪ bank A (i, true) := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨b, θ, _, h⟩ := parent_cut_cuff_coordinates S w i (hc hw)
    cases b
    · exact Or.inl ⟨θ, h.symm⟩
    · exact Or.inr ⟨θ, h.symm⟩
  have hne : (i, false) ≠ (i, true) := by
    intro h
    cases (congrArg Prod.snd h)
  have hd := banks_disjoint A hne
  have hclosed (b : Bool) : IsClosed (bank A (i, b)) := (isCompact_range (bankPoint_continuous A (i, b))).isClosed
  have hempty : V ∩ (bank A (i, false) ∩ bank A (i, true)) = ∅ :=
    eq_empty_of_forall_notMem (fun _ h => disjoint_left.mp hd h.2.1 h.2.2)
  have hex : ∃ b : Bool, V ⊆ bank A (i, b) := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hpre _ _ (hclosed false) (hclosed true) hcover hempty with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨b, hsub⟩ := hex
  refine ⟨b, fun w hw => ?_⟩
  obtain ⟨b', θ, hproj, hbank⟩ := parent_cut_cuff_coordinates S w i (hc hw)
  obtain ⟨φ, hφ⟩ := hsub (mem_image_of_mem (parentCutPoint S q) hw)
  have hθφ := ((bankPoint_eq_iff A _ _ θ φ).mp (hbank.symm.trans hφ.symm)).2
  exact ⟨φ, hθφ ▸ hproj, hφ.symm⟩

private theorem matching_open_bases_agree (S : ClippedFaceSelection C M d) {q r : Face M}
    (u : (nativeTriangle M q).region) (v : (nativeTriangle M r).region)
    (hu : u.val ∈ openSpoke (baseLeft q.2) (baseRight q.2))
    (hv : v.val ∈ openSpoke (baseLeft r.2) (baseRight r.2))
    (h : parentCutPoint S q u = parentCutPoint S r v) (g : X.group)
    (hpair : s((g : ℍ ≃ᵢ ℍ) (baseLeft q.2), (g : ℍ ≃ᵢ ℍ) (baseRight q.2)) =
      s(baseLeft r.2, baseRight r.2))
    (w : (nativeTriangle M q).region) (z : (nativeTriangle M r).region)
    (hw : w.val ∈ openSpoke (baseLeft q.2) (baseRight q.2)) (hz : (g : ℍ ≃ᵢ ℍ) w.val = z.val) :
    parentCutPoint S q w = parentCutPoint S r z := by
  let H : ℍ ≃ᵢ ℍ := g
  have hEnds (p : Face M) :
      baseLeft p.2 ∈ cell X.group o ∧ baseRight p.2 ∈ cell X.group o :=
    ⟨clipped_parent_subset_cell p (baseSpoke_subset_triangle _ _ _
      ((spoke_mem_iff _ _ _).mpr (left_mem_segment ℝ _ _))),
      clipped_parent_subset_cell p (baseSpoke_subset_triangle _ _ _
        ((spoke_mem_iff _ _ _).mpr (right_mem_segment ℝ _ _)))⟩
  have hH : H (baseLeft q.2) ∈ cell X.group o ∧ H (baseRight q.2) ∈ cell X.group o := by
    rcases Sym2.eq_iff.mp hpair with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact ⟨hl.symm ▸ (hEnds r).1, hr.symm ▸ (hEnds r).2⟩
    · exact ⟨hl.symm ▸ (hEnds r).2, hr.symm ▸ (hEnds r).1⟩
  have hne : baseLeft q.2 ≠ baseRight q.2 := fun he => (base_spec q.2).2.2.2.1 (congrArg coordinates he)
  have hOpen := (deck_openSpoke_of_spoke_image H hne
    (deck_spoke_of_cell_endpoints X o g (hEnds q).1 (hEnds q).2 hH.1 hH.2)).trans
    (openSpoke_eq_of_pair_eq hpair)
  have hzS := hOpen.le ⟨w.val, hw, hz⟩
  have hp := (projection_eq_iff_deck X w.val z.val).mpr ⟨g, hz⟩
  by_cases hc : X.projection u.val ∈ clearAt A 0
  · have hc' : X.projection v.val ∈ clearAt A 0 := (projected_parent_contact S h) ▸ hc
    have off (p : Face M) (y t : (nativeTriangle M p).region)
        (hy : y.val ∈ openSpoke (baseLeft p.2) (baseRight p.2))
        (hyc : X.projection y.val ∈ clearAt A 0)
        (ht : t.val ∈ openSpoke (baseLeft p.2) (baseRight p.2)) :
        X.projection t.val ∈ clearAt A 0 := by
      by_contra hn
      rw [clearAt_zero A] at hn hyc
      have hmem : X.projection t.val ∈ ⋃ i, range (c i).path := Classical.byContradiction hn
      obtain ⟨l, hl⟩ := base_cuff_trace p ht hmem
      exact hyc (mem_iUnion.mpr ⟨l, hl (openSpoke_subset_spoke _ _ hy)⟩)
    exact parent_cut_eq_off_cuffs S w z (off q u w hu hc hw) (off r v z hv hc' hzS) hp
  · have hvC : X.projection v.val ∉ clearAt A 0 := fun hvC =>
      hc ((projected_parent_contact S h).symm ▸ hvC)
    rw [clearAt_zero A] at hc hvC
    obtain ⟨i, hi⟩ := base_cuff_trace q hu (Classical.byContradiction hc)
    obtain ⟨j, hj⟩ := base_cuff_trace r hv (Classical.byContradiction hvC)
    obtain ⟨b, hb⟩ := base_readout_stays_on_bank S q i hi
    obtain ⟨d, hd⟩ := base_readout_stays_on_bank S r j hj
    obtain ⟨θ, _, hθ⟩ := hb u (openSpoke_subset_spoke _ _ hu)
    obtain ⟨φ, _, hφ⟩ := hd v (openSpoke_subset_spoke _ _ hv)
    have hij := ((bankPoint_eq_iff A _ _ θ φ).mp (hθ.symm.trans (h.trans hφ))).1
    obtain ⟨ψ, hwP, hwB⟩ := hb w (openSpoke_subset_spoke _ _ hw)
    obtain ⟨ζ, hzP, hzB⟩ := hd z (openSpoke_subset_spoke _ _ hzS)
    have hj' : i = j := congrArg Prod.fst hij
    have hp' : cuffPoint A i ψ = cuffPoint A i ζ := by
      rw [hwP, hzP, ← hj'] at hp
      exact hp
    have hangle : ψ = ζ := congrArg Prod.snd ((ambientChart_openEmbedding A i).injective hp')
    exact (hwB.trans ((bankPoint_eq_iff A _ _ _ _).mpr ⟨hij, hangle⟩)).trans hzB.symm

/-- The signed seam readout agrees on the transported open original
side. On a cuff, continuity retains its actual bank label. -/
theorem original_slot_sewing (S : ClippedFaceSelection C M d) : OriginalSlotSewing S := by
  intro q r i u v hu hv h
  by_cases hi : i = 1
  · subst i
    have huB : u.val ∈ openSpoke (baseLeft q.2) (baseRight q.2) := hu
    have hvB := clipped_receiving_open_base S u v huB hv h
    obtain ⟨g, hmove, hpair⟩ := clipped_base_deck_endpoints S u v huB hvB h
    exact ⟨1, g, hvB, hmove, hpair, fun w z hw hz =>
      matching_open_bases_agree S u v huB hvB h g hpair w z hw hz⟩
  · obtain ⟨j, hvj, hmove, hpair, hreg⟩ := clipped_radial_slot_transport S q r i hi u v hu hv h
    exact ⟨j, 1, hvj, hmove, hpair, fun w z _ hwz => parent_cut_eq_of_same_polygon S hreg w z hwz⟩

end Bolza.TorusTwoHoledGeomClippedBaseReadout
