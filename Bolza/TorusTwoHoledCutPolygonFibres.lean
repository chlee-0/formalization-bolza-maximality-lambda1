/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutClosedPolygon
public import Bolza.TorusTwoHoledCutBankCoordinates

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutPolygonFibres

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft
open CutTopologyCellRegions CutTopologyPolygonInteriorDomain
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedBands
open TorusTwoHoledCutCompressionFormula TorusTwoHoledCutSignedExtension
open TorusTwoHoledCutMarkedClipping TorusTwoHoledCutPolygonSigns TorusTwoHoledCutClosedPolygon
open TorusTwoHoledCutBankCoordinates
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {o : ℍ} {A : Collars c}
variable {P : MarkedClipping c o} {R S : regions P.axes o} {F : Compression A}

/-- A closed polygon point projecting to cuff i retains the angular
coordinate of that projection and its actual chosen bank. -/
theorem polygon_cuff_coordinates (G : ClosedPolygon F P R) (p : Polygon P R) (i : Fin n)
    (hi : polygonProjection p ∈ range (c i).path) :
    ∃ (b : Bool) (θ : UnitAddCircle),
      polygonProjection p = cuffPoint A i θ ∧ G.map p = bankPoint A (i, b) θ := by
  have ht : polygonProjection p ∈ A.tube i := by
    rw [← A.centerTrace i] at hi
    obtain ⟨θ, hθ⟩ := hi
    rw [← hθ]
    exact (A.chart i (CutTopologyCuffCylinder.center, θ)).property
  obtain ⟨Q, hQ, hpQ⟩ := exists_signed_patch A i P R p ht
  let u : Q.domain := ⟨p, hpQ⟩
  have hc : polygonProjection p ∈ range (c Q.cuff).path := by rwa [hQ]
  obtain ⟨θ, hθ, hm⟩ :=
    extendSigned_coordinates A Q.cuff Q.sign ⟨polygonProjection p, Q.inTube u⟩ hc
  have hmap : G.map p = bankPoint A (Q.cuff, Q.sign) θ := (G.onPatch Q u).trans hm
  have hp : polygonProjection p = cuffPoint A Q.cuff θ := hθ
  exact ⟨Q.sign, θ, hp.trans (congrArg (fun j => cuffPoint A j θ) hQ),
    hmap.trans (congrArg (fun j => bankPoint A (j, Q.sign) θ) hQ)⟩

private theorem polygon_cuff_of_not_clear (G : ClosedPolygon F P R) (p : Polygon P R)
    (hp : polygonProjection p ∉ clearAt A 0) :
    ∃ (q : Fin n × Bool) (θ : UnitAddCircle),
      polygonProjection p = cuffPoint A q.1 θ ∧ G.map p = bankPoint A q θ := by
  rw [clearAt_zero A] at hp
  have hc : polygonProjection p ∈ ⋃ i, range (c i).path := Classical.byContradiction hp
  obtain ⟨i, hi⟩ := mem_iUnion.mp hc
  obtain ⟨b, θ, hθ, hm⟩ := polygon_cuff_coordinates G p i hi
  exact ⟨(i, b), θ, hθ, hm⟩

/-- Equality of compact polygon values forces equality of the original
projected points, both off the cuff and on a signed bank. -/
theorem polygonProjection_eq_of_closed_eq (G : ClosedPolygon F P R) (H : ClosedPolygon F P S)
    (p : Polygon P R) (q : Polygon P S) (h : G.map p = H.map q) :
    polygonProjection p = polygonProjection q := by
  by_cases hp : polygonProjection p ∈ clearAt A 0
  · by_cases hq : polygonProjection q ∈ clearAt A 0
    · exact (closed_polygon_eq_iff_off_cuff G H p q hp hq).mp h
    obtain ⟨j, φ, _, hm⟩ := polygon_cuff_of_not_clear H q hq
    have ho : G.map p ∈ clearAt A 1 := by
      rw [G.offCuff p hp]
      exact (F.map ⟨_, hp⟩).property
    rw [h, hm] at ho
    exact (bankPoint_not_clear A j φ ho).elim
  · obtain ⟨i, θ, hθ, hn⟩ := polygon_cuff_of_not_clear G p hp
    by_cases hq : polygonProjection q ∈ clearAt A 0
    · have ho : H.map q ∈ clearAt A 1 := by
        rw [H.offCuff q hq]
        exact (F.map ⟨_, hq⟩).property
      rw [← h, hn] at ho
      exact (bankPoint_not_clear A i θ ho).elim
    · obtain ⟨j, φ, hφ, hm⟩ := polygon_cuff_of_not_clear H q hq
      obtain ⟨hij, hθφ⟩ :=
        (bankPoint_eq_iff A i j θ φ).mp (hn.symm.trans (h.trans hm))
      rw [hθ, hφ, hij, hθφ]

end Bolza.TorusTwoHoledCutPolygonFibres
