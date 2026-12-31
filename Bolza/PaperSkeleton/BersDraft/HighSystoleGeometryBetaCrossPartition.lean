/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaNonparallel
public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaMarkedCore
public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaEssentialRim
public import Bolza.TorusTwoHoledCutBeta
import all Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaPartitionReadout

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaCrossPartition

open Set Model Geodesics ClosedGeodesicsHomotopy
open ThinPartFermi (Plane)
open TorusTwoHoledGeomMinimum (fourHoledRegion)
open TorusTwoHoledCutModelBoundary (modelBank)
open TorusTwoHoledCutBeta (CrossPartitionLoop)
open TorusTwoHoledCutMeshEuler (TwoCutMeshData)
open TorusTwoHoledCutFourBankComparison (FourBankComparison)
open HighSystoleGeometryBetaPartitionReadout HighSystoleGeometryBetaPartitionModel
open HighSystoleGeometryBetaPartitionLabels HighSystoleGeometryBetaModelSides
open HighSystoleGeometryBetaModelRim HighSystoleGeometryBetaMarkedCore
open HighSystoleGeometryBetaEssentialRim HighSystoleGeometryBetaNonparallel

private theorem projected_complement_pieces {X : Surface} {c d : SimpleGeodesic X}
    (R : MarkedFourBankReadout c d) (b : Bool)
    (hb : ∀ i : Fin 2, ∃ s : Bool,
      insideBank b (R.label (i, s)) ∧ ¬ insideBank b (R.label (i, Bool.not s)))
    {x : ↥((range c.path ∪ range d.path)ᶜ)} (p : Path x x)
    (hp : ∀ t, (R.interiorEquiv.symm (p t)).val = partitionLoop b t) :
    ∃ U V : Set X.carrier, IsConnected U ∧ IsConnected V ∧
      U ∪ V = ((range c.path ∪ range d.path) ∪ range (p.map continuous_subtypeVal))ᶜ ∧
      range c.path ∪ range d.path ⊆ closure U ∩ closure V := by
  let I := inside b
  let O := outside b
  have hI : I ⊆ fourHoledRegion := fun _ h => interior_subset h.1
  have hO : O ⊆ fourHoledRegion := fun _ h => interior_subset h.1
  let U := R.project '' ((Subtype.val : fourHoledRegion → Plane) ⁻¹' I)
  let V := R.project '' ((Subtype.val : fourHoledRegion → Plane) ⁻¹' O)
  refine ⟨U, V, projected_side_connected R (inside_connected b) hI,
    projected_side_connected R (outside_connected b) hO, ?_, ?_⟩
  · have he : U ∪ V = R.project '' ((Subtype.val : fourHoledRegion → Plane) ⁻¹' (I ∪ O)) := by
      rw [preimage_union, image_union]
    have hIO : I ∪ O = interior fourHoledRegion \ frontier (partitionBox b) := covers_except_rim b
    rw [he, hIO]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩ ht
      let zI : interior fourHoledRegion := ⟨z.val, hz.1⟩
      have hproj : R.project z = (R.interiorEquiv zI).val := R.project_interior zI
      rcases ht with ht | ⟨t, ht⟩
      · exact (R.interiorEquiv zI).property (hproj ▸ ht)
      · have hpz : p t = R.interiorEquiv zI := Subtype.ext (ht.trans hproj)
        have heq := congrArg (fun v => (R.interiorEquiv.symm v).val) hpz
        rw [R.interiorEquiv.symm_apply_apply, hp t] at heq
        apply hz.2
        rw [← partitionLoop_range b, ← heq]
        exact mem_range_self t
    · intro hy
      let y' : ↥((range c.path ∪ range d.path)ᶜ) := ⟨y, fun h => hy (Or.inl h)⟩
      let z := R.interiorEquiv.symm y'
      have heq : R.interiorEquiv z = y' := R.interiorEquiv.apply_symm_apply y'
      refine ⟨⟨z.val, interior_subset z.property⟩, ⟨z.property, ?_⟩,
        (R.project_interior z).trans
          (congrArg (fun v : ↥((range c.path ∪ range d.path)ᶜ) => v.val) heq)⟩
      rw [← partitionLoop_range b]
      rintro ⟨t, ht⟩
      have ht' : R.interiorEquiv.symm (p t) = z := Subtype.ext ((hp t).trans ht)
      have hpt : p t = y' := by
        rw [← heq, ← ht', R.interiorEquiv.apply_symm_apply]
      exact hy (Or.inr ⟨t, congrArg (fun v => v.val) hpt⟩)
  · have hBoth (i : Fin 2) :
        (![range c.path, range d.path] : Fin 2 → Set X.carrier) i ⊆ closure U ∩ closure V := by
      obtain ⟨s, hin, hout⟩ := hb i
      intro y hy
      have htrace (e : Bool) : y ∈ R.project '' modelBank (R.label (i, e)) := by
        rw [R.bank_trace i e]
        exact hy
      exact ⟨projected_side_closure R hI
        (fun _ h => bank_in_inside_closure b (R.label (i,s)) hin h) (htrace s),
        projected_side_closure R hO
        (fun _ h => bank_in_outside_closure b (R.label (i, Bool.not s)) hout h) (htrace (Bool.not s))⟩
    exact union_subset (hBoth 0) (hBoth 1)

/-- All geometric clauses for the crossing partition use the same
parameterized rim of the marked four-bank model. -/
theorem crossPartitionLoop_of_mesh (hmesh : TwoCutMeshData) (hcomparison : FourBankComparison) :
    CrossPartitionLoop := by
  intro S c d hd hc
  obtain ⟨R⟩ := exists_marked_readout_of_mesh hmesh hcomparison hd hc
  have hcd : Disjoint (range c.path) (range d.path) := (show
    Disjoint (range d.path) (range c.path) from hd).symm
  obtain ⟨b, hb⟩ := exists_cross_partition_labels R.label
  let a := partitionLoop b
  have ha (t : unitInterval) : a t ∈ interior fourHoledRegion := by
    apply partition_rim_interior b
    rw [← partitionLoop_range b]
    exact mem_range_self t
  let f : C(unitInterval, ↥(interior fourHoledRegion)) :=
    ⟨fun t => ⟨a t, ha t⟩, a.continuous.subtype_mk _⟩
  let m : Path (f 0) (f 0) := ⟨f, rfl, Subtype.ext (a.target.trans a.source.symm)⟩
  let q := m.map (continuous_inclusion (interior_subset : interior fourHoledRegion ⊆ fourHoledRegion))
  let p := m.map R.interiorEquiv.continuous
  let P := p.map continuous_subtypeVal
  have hp (t : unitInterval) : (R.interiorEquiv.symm (p t)).val = partitionLoop b t := by
    change (R.interiorEquiv.symm (R.interiorEquiv (f t))).val = _
    rw [R.interiorEquiv.symm_apply_apply] <;> rfl
  have hP (t : unitInterval) : P t = R.project (q t) := (R.project_interior (f t)).symm
  have hq (t : unitInterval) : (q t).val = partitionLoop b t := rfl
  have hoff : Disjoint (range P) (range c.path ∪ range d.path) := by
    apply disjoint_left.mpr
    rintro _ ⟨t, rfl⟩ h
    exact (p t).property h
  obtain ⟨s₀, hs₀, hs₀'⟩ := hb 0
  obtain ⟨s₁, hs₁, hs₁'⟩ := hb 1
  refine ⟨_, P, ambient_rim_essential R b p hp, ?_,
    hoff.mono_right subset_union_left, hoff.mono_right subset_union_right,
    rim_not_parallel_first R hcd b s₁ hs₁ hs₁' q hq P hP,
    rim_not_parallel_second R hcd b s₀ hs₀ hs₀' q hq P hP,
    projected_complement_pieces R b hb p hp⟩
  intro u hu v hv he
  have he' : p u = p v := Subtype.ext he
  exact partitionLoop_half_open b hu hv ((hp u).symm.trans ((congrArg
    (fun w => (R.interiorEquiv.symm w).val) he').trans (hp v)))

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaCrossPartition
