/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaModelRim
public import Bolza.PaperSkeleton.Geodesics

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaPartitionReadout

open Set Topology Model Geodesics
open ThinPartFermi (Plane)
open TorusTwoHoledGeomMinimum (fourHoledRegion)
open TorusTwoHoledCutModelBoundary (modelBank)
open HighSystoleGeometryBetaPartitionModel HighSystoleGeometryBetaPartitionLabels
open HighSystoleGeometryBetaModelSides HighSystoleGeometryBetaModelRim

/-- A compact four-bank model with its actual regluing map. The map
is a homeomorphism on the interior and identifies the two marked banks
of each old cuff with its original trace. -/
structure MarkedFourBankReadout {X : Surface} (c₀ α : SimpleGeodesic X) where
  project : C(fourHoledRegion, X.carrier)
  interiorEquiv : ↥(interior fourHoledRegion) ≃ₜ ↥((range c₀.path ∪ range α.path)ᶜ)
  project_interior : ∀ y : interior fourHoledRegion,
    project ⟨y.val, interior_subset y.property⟩ = (interiorEquiv y).val
  label : Fin 2 × Bool ≃ Fin 4
  bank_trace : ∀ i d, project '' modelBank (label (i,d)) =
    (![range c₀.path, range α.path] : Fin 2 → Set X.carrier) i

private theorem projected_side_connected {X : Surface} {c₀ α : SimpleGeodesic X}
    (R : MarkedFourBankReadout c₀ α) {V : Set Plane}
    (hV : IsConnected V) (hVsub : V ⊆ fourHoledRegion) :
    IsConnected (R.project '' ((Subtype.val : fourHoledRegion → Plane) ⁻¹' V)) := by
  have himage : (Subtype.val : fourHoledRegion → Plane) ''
      ((Subtype.val : fourHoledRegion → Plane) ⁻¹' V) = V := by
    apply image_preimage_eq_of_subset
    rintro p hp
    exact ⟨⟨p, hVsub hp⟩, rfl⟩
  have hC : IsConnected ((Subtype.val : fourHoledRegion → Plane) ⁻¹' V) := by
    constructor
    · obtain ⟨p, hp⟩ := hV.nonempty
      exact ⟨⟨p, hVsub hp⟩, hp⟩
    · apply IsInducing.subtypeVal.isPreconnected_image.mp
      rw [himage]
      exact hV.isPreconnected
  exact hC.image _ R.project.continuous.continuousOn

private theorem projected_side_closure {X : Surface} {c₀ α : SimpleGeodesic X}
    (R : MarkedFourBankReadout c₀ α) {V : Set Plane}
    (hV : V ⊆ fourHoledRegion) {i : Fin 4}
    (hi : ∀ p ∈ modelBank i, p.val ∈ closure V) :
    R.project '' modelBank i ⊆
      closure (R.project '' ((Subtype.val : fourHoledRegion → Plane) ⁻¹' V)) := by
  rintro _ ⟨p, hp, rfl⟩
  let W : Set fourHoledRegion := (Subtype.val : fourHoledRegion → Plane) ⁻¹' V
  have he : (Subtype.val : fourHoledRegion → Plane) '' W = V := by
    apply image_preimage_eq_of_subset
    rintro z hz
    exact ⟨⟨z, hV hz⟩, rfl⟩
  have hc : p ∈ closure W := by
    rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, he]
    exact hi p hp
  exact image_closure_subset_closure_image R.project.continuous ⟨p, hc, rfl⟩

private theorem project_injects_on_interior {X : Surface} {c₀ α : SimpleGeodesic X}
    (R : MarkedFourBankReadout c₀ α) :
    InjOn R.project {p : fourHoledRegion | p.val ∈ interior fourHoledRegion} := by
  intro u hu v hv he
  have hu' : u.val ∈ interior fourHoledRegion := hu
  have hv' : v.val ∈ interior fourHoledRegion := hv
  have hp : R.interiorEquiv ⟨u.val, hu'⟩ = R.interiorEquiv ⟨v.val, hv'⟩ := by
    apply Subtype.ext
    exact (R.project_interior ⟨u.val, hu'⟩).symm.trans
      (he.trans (R.project_interior ⟨v.val, hv'⟩))
  apply Subtype.ext
  exact congrArg (Subtype.val : ↥(interior fourHoledRegion) → Plane)
    (R.interiorEquiv.injective hp)

/-- The model rim yields the embedded loop and the two connected pieces
of the double cut. At regluing, both pieces approach both old cuffs. -/
theorem exists_partition_trace {X : Surface} {c₀ α : SimpleGeodesic X}
    (R : MarkedFourBankReadout c₀ α) :
    ∃ (x : X.carrier) (p : Path x x) (U V : Set X.carrier),
      InjOn p {t : unitInterval | (t : ℝ) < 1} ∧
      Disjoint (range p) (range c₀.path ∪ range α.path) ∧
      IsConnected U ∧ IsConnected V ∧
      U ∪ V = ((range c₀.path ∪ range α.path) ∪ range p)ᶜ ∧
      range c₀.path ∪ range α.path ⊆ closure U ∩ closure V := by
  obtain ⟨b, hb⟩ := exists_cross_partition_labels R.label
  let I := inside b
  let O := outside b
  have hI : I ⊆ interior fourHoledRegion := fun _ h => h.1
  have hO : O ⊆ interior fourHoledRegion := fun _ h => h.1
  let U := R.project '' ((Subtype.val : fourHoledRegion → Plane) ⁻¹' I)
  let V := R.project '' ((Subtype.val : fourHoledRegion → Plane) ⁻¹' O)
  let q := partitionLoop b
  have hq (t : unitInterval) : q t ∈ interior fourHoledRegion := by
    apply partition_rim_interior b
    rw [← partitionLoop_range b]
    exact mem_range_self t
  let f : C(unitInterval, fourHoledRegion) :=
    ⟨fun t => ⟨q t, interior_subset (hq t)⟩, q.continuous.subtype_mk _⟩
  have hfend : f 1 = f 0 := by
    apply Subtype.ext
    exact q.target.trans q.source.symm
  let x := R.project (f 0)
  let p : Path x x := ⟨R.project.comp f, rfl, congrArg R.project hfend⟩
  have hproj (y : fourHoledRegion) (hy : y.val ∈ interior fourHoledRegion) :
      R.project y ∈ (range c₀.path ∪ range α.path)ᶜ := by
    change R.project ⟨y.val, interior_subset hy⟩ ∈ _
    rw [R.project_interior ⟨y.val, hy⟩]
    exact (R.interiorEquiv ⟨y.val, hy⟩).property
  refine ⟨x, p, U, V, ?_, ?_, projected_side_connected R (inside_connected b) (hI.trans interior_subset),
    projected_side_connected R (outside_connected b) (hO.trans interior_subset), ?_, ?_⟩
  · intro s hs t ht he
    have hfs : (f s).val ∈ interior fourHoledRegion := hq s
    have hft : (f t).val ∈ interior fourHoledRegion := hq t
    have hval : f s = f t := project_injects_on_interior R hfs hft he
    exact partitionLoop_half_open b hs ht
      (congrArg (Subtype.val : fourHoledRegion → Plane) hval)
  · exact Set.disjoint_left.mpr (by rintro _ ⟨t, rfl⟩ h; exact hproj (f t) (hq t) h)
  · have he : U ∪ V = R.project '' ((Subtype.val : fourHoledRegion → Plane) ⁻¹' (I ∪ O)) := by
      rw [preimage_union, image_union]
    rw [he, show I ∪ O = interior fourHoledRegion \ frontier (partitionBox b) from covers_except_rim b]
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩ h
      rcases h with h | ⟨t, ht⟩
      · exact hproj v hv.1 h
      · have heq : f t = v := project_injects_on_interior R (hq t) hv.1 ht
        have heval : q t = v.val := congrArg (Subtype.val : fourHoledRegion → Plane) heq
        apply hv.2
        rw [← heval, ← partitionLoop_range b]
        exact mem_range_self t
    · intro hy
      obtain ⟨v, hv⟩ := R.interiorEquiv.surjective
        ⟨y, fun h => hy (Or.inl h)⟩
      let w : fourHoledRegion := ⟨v.val, interior_subset v.property⟩
      have heq : R.project w = y :=
        (R.project_interior v).trans
          (congrArg (fun z : ↥((range c₀.path ∪ range α.path)ᶜ) => z.val) hv)
      refine ⟨w, ⟨v.property, ?_⟩, heq⟩
      intro h
      rw [← partitionLoop_range b] at h
      obtain ⟨t, ht⟩ := h
      exact hy (Or.inr ⟨t, (congrArg R.project (Subtype.ext ht)).trans heq⟩)
  · have hBoth (i : Fin 2) :
        (![range c₀.path, range α.path] : Fin 2 → Set X.carrier) i ⊆ closure U ∩ closure V := by
      obtain ⟨d, hin, hout⟩ := hb i
      intro y hy
      have htrace (bank : Bool) : y ∈ R.project '' modelBank (R.label (i, bank)) := by
        rw [R.bank_trace i bank]
        exact hy
      exact ⟨
        projected_side_closure R (hI.trans interior_subset)
          (fun _ hp => bank_in_inside_closure b (R.label (i,d)) hin hp)
          (htrace d),
        projected_side_closure R (hO.trans interior_subset)
          (fun _ hp => bank_in_outside_closure b (R.label (i, Bool.not d)) hout hp)
          (htrace (Bool.not d))⟩
    exact union_subset (hBoth 0) (hBoth 1)

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaPartitionReadout
