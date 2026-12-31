/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorSingleCylinder
public import Bolza.HyperellipticQuotientG9SeparatorCrossingPair
import Mathlib.Topology.Separation.Regular
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorEmbeddedBands

open Set Metric Topology Bolza.PaperSkeleton.Model Bolza.PaperSkeleton.Geodesics
open Bolza.PaperSkeleton.BersDraft
open Bolza.PaperSkeleton.BersDraft.CutTopologyCuffCylinder
open HyperellipticQuotientG9SeparatorSingleCylinder HyperellipticQuotientG9SeparatorCrossingPair

variable {X : Surface}

def closedRadial (r : ℝ) : Set ℝ := Icc (-r) r

/-- The native embedded closed band, with the whole geodesic in its
interior. The core is the zero section in its circle coordinates. -/
structure EmbeddedBand (c : SimpleGeodesic X) where
  width : ℝ
  positive : 0 < width
  map : closedRadial width × UnitAddCircle → X.carrier
  embedded : IsEmbedding map
  core : range (fun θ : UnitAddCircle =>
    map (⟨0, ⟨(neg_lt_zero.mpr positive).le, positive.le⟩⟩, θ)) = range c.path
  trace_interior : range c.path ⊆ interior (range map)

private theorem exists_band_radius {F : Radial × UnitAddCircle → X.carrier}
    (hF : IsOpenEmbedding F) {U : Set X.carrier} (hU : IsOpen U)
    (hcore : range (fun θ : UnitAddCircle => F (CutTopologyCuffCylinder.center, θ)) ⊆ U) :
    ∃ r, 0 < r ∧ r < 2 ∧
      ∀ p : Radial × UnitAddCircle, |p.1.val| ≤ r → F p ∈ U := by
  letI positivePeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have h0 : ({CutTopologyCuffCylinder.center} : Set Radial) ×ˢ (univ : Set UnitAddCircle) ⊆ F ⁻¹' U := by
    intro p hp
    have hc : p.1 = CutTopologyCuffCylinder.center := hp.1
    apply hcore
    exact ⟨p.2, congrArg F (Prod.ext hc.symm rfl)⟩
  obtain ⟨V, W, hV, _, hcent, hW, hprod⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ
      (hU.preimage hF.continuous) h0
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hV CutTopologyCuffCylinder.center (hcent (mem_singleton _))
  let r : ℝ := min 1 (ε / 2)
  have hr : 0 < r := lt_min zero_lt_one (half_pos hε)
  refine ⟨r, hr, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  intro p hp
  apply hprod
  refine ⟨hsub ?_, hW (mem_univ _)⟩
  change dist (p.1.val) (0 : ℝ) < ε
  rw [Real.dist_eq, sub_zero]
  exact (hp.trans (min_le_right _ _)).trans_lt (half_lt_self hε)

/-- The whole circle collar can be restricted to an arbitrarily narrow
closed annulus on the given surface. -/
theorem exists_embedded_band (c : SimpleGeodesic X) {U : Set X.carrier}
    (hU : IsOpen U) (hc : range c.path ⊆ U) :
    ∃ B : EmbeddedBand c, range B.map ⊆ U := by
  obtain ⟨F, hF, hcore⟩ := exists_single_cuff_cylinder c
  obtain ⟨r, hr, hr₂, hall⟩ := exists_band_radius hF hU (hcore.subset.trans hc)
  let v : closedRadial r → Radial := fun s =>
    ⟨s.val, (abs_lt.mp ((abs_le.mpr s.property).trans_lt hr₂))⟩
  let i : closedRadial r × UnitAddCircle → Radial × UnitAddCircle :=
    fun p => (v p.1, p.2)
  let G := F ∘ i
  letI positivePeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  letI compactRadial : CompactSpace (closedRadial r) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hv : Continuous v := continuous_subtypeVal.subtype_mk _
  have hc' : Continuous i := (hv.comp continuous_fst).prodMk continuous_snd
  have hi : Function.Injective i := by
    intro p q h
    exact Prod.ext (Subtype.ext (congrArg (fun z : Radial × UnitAddCircle => z.1.val) h))
      (congrArg (fun z : Radial × UnitAddCircle => z.2) h)
  have hG : IsEmbedding G :=
    ((hF.continuous.comp hc').isClosedEmbedding (hF.injective.comp hi)).isEmbedding
  have hGcore : range (fun θ : UnitAddCircle =>
    G (⟨0, ⟨(neg_lt_zero.mpr hr).le, hr.le⟩⟩, θ)) = range c.path := hcore
  let V : Set (Radial × UnitAddCircle) := {p | |p.1.val| < r}
  have hV : IsOpen V :=
    isOpen_lt (continuous_subtypeVal.comp continuous_fst).abs continuous_const
  have hsub : F '' V ⊆ range G := by
    rintro _ ⟨p, hp, rfl⟩
    have hpr : |p.1.val| < r := hp
    let q : closedRadial r × UnitAddCircle := (⟨p.1.val, abs_le.mp hpr.le⟩, p.2)
    exact ⟨q, congrArg F (Prod.ext (Subtype.ext rfl) rfl)⟩
  have hcenter : range c.path ⊆ F '' V := by
    rw [← hcore]
    rintro _ ⟨θ, rfl⟩
    exact ⟨(CutTopologyCuffCylinder.center, θ), by simpa [V, CutTopologyCuffCylinder.center] using hr, rfl⟩
  refine ⟨⟨r, hr, G, hG, hGcore,
    hcenter.trans (interior_maximal hsub (hF.isOpenMap _ hV))⟩, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact hall (i p) (abs_le.mpr p.1.property)

variable {Y : GenusTwo}

/-- The band overlap can be confined to any open crossing patch.
This global isolation uses compactness of the two traces. -/
theorem exists_embedded_bands_with_local_overlap (P : CrossingPair Y)
    {U W : Set Y.val.carrier} (hU : IsOpen U) (hW : IsOpen W)
    (hP : P.trace ⊆ U) (hx : P.center ∈ W) :
    ∃ (B : EmbeddedBand P.first) (D : EmbeddedBand P.second),
      range B.map ⊆ U ∧ range D.map ⊆ U ∧ range B.map ∩ range D.map ⊆ W := by
  let K := range P.first.path ∩ Wᶜ
  let L := range P.second.path
  have hK : IsClosed K := (isCompact_range P.first.path.continuous).isClosed.inter hW.isClosed_compl
  have hL : IsClosed L := (isCompact_range P.second.path.continuous).isClosed
  have hdis : Disjoint K L := by
    apply disjoint_left.mpr
    intro y hy hz
    have hm : y ∈ range P.first.path ∩ range P.second.path := ⟨hy.1, hz⟩
    rw [P.meeting] at hm
    have hid := mem_singleton_iff.mp hm
    exact hy.2 (hid.symm ▸ hx)
  obtain ⟨V, Z, hV, hZ, hKV, hLZ, hVZ⟩ := normal_separation hK hL hdis
  have hfirst : range P.first.path ⊆ U ∩ (W ∪ V) := by
    intro p hp
    refine ⟨hP (Or.inl hp), ?_⟩
    by_cases hw : p ∈ W
    · exact Or.inl hw
    · exact Or.inr (hKV ⟨hp, hw⟩)
  have hsecond : L ⊆ U ∩ Z := fun _ hp => ⟨hP (Or.inr hp), hLZ hp⟩
  obtain ⟨B, hB⟩ := exists_embedded_band P.first (hU.inter (hW.union hV)) hfirst
  obtain ⟨D, hD⟩ := exists_embedded_band P.second (hU.inter hZ) hsecond
  refine ⟨B, D, hB.trans inter_subset_left, hD.trans inter_subset_left, ?_⟩
  intro p hp
  rcases (hB hp.1).2 with hw | hv
  · exact hw
  · exact (disjoint_left.mp hVZ hv (hD hp.2).2).elim

end Bolza.HyperellipticQuotientG9SeparatorEmbeddedBands
