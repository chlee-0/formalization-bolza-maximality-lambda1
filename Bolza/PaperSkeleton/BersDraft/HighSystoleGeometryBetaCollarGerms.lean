/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaCollarNeighborhood
public import Bolza.PaperSkeleton.ClosedGeodesicsLoops

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaCollarGerms

open Set Filter Topology Model Geodesics ClosedGeodesicsLoops
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedBands TorusTwoHoledCutIndexedHalfTubes
open HighSystoleGeometryBetaCollarNeighborhood
open scoped UpperHalfPlane

private theorem half_off_core {X : Surface} {β : SimpleGeodesic X}
    (A : Collars (fun _ : Fin 1 => β)) {b : Bool} {y : X.carrier}
    (hy : y ∈ range (halfMap A (le_rfl : (0 : ℝ) ≤ 0) (0, b))) :
    y ∉ range β.path := by
  obtain ⟨p, rfl⟩ := hy
  have hc := (halfMap_mem_clearAt A (le_rfl : (0 : ℝ) ≤ 0) (d := 0) (0, b) p).mpr p.1.property.1
  rw [clearAt_zero] at hc
  exact fun h => hc (mem_iUnion.mpr ⟨0, h⟩)

/-- In an injective projection chart around a wall contact, the two
germs of the cuff collar occupy opposite strict sides. -/
theorem exists_half_collar_germs {X : Surface} {β : SimpleGeodesic X}
    (A : Collars (fun _ : Fin 1 => β)) {w : ℍ}
    (hw : X.projection w ∈ range β.path) {U : Set ℍ} (hU : IsOpen U) (hwU : w ∈ U)
    {f : ℍ → ℝ} (hf : Continuous f)
    (hzero : ∀ v ∈ U, f v = 0 ↔ X.projection v ∈ range β.path)
    (hpos : w ∈ closure {v | 0 < f v}) (hneg : w ∈ closure {v | f v < 0}) :
    ∃ u v : ℍ, u ∈ U ∧ v ∈ U ∧
      X.projection u ∈ range (halfMap A (le_rfl : (0 : ℝ) ≤ 0) (0, false)) ∧
      X.projection v ∈ range (halfMap A (le_rfl : (0 : ℝ) ≤ 0) (0, true)) ∧ f u * f v < 0 := by
  let localProj := (projection_covering X).isLocalHomeomorph
  let e := localProj.localInverseAt w
  have hws : X.projection w ∈ e.source := localProj.apply_self_mem_localInverseAt_source
  have hew : e (X.projection w) = w := localProj.localInverseAt_apply_self
  have hes : ∀ y ∈ e.source, X.projection (e y) = y :=
    fun _ hy => localProj.apply_localInverseAt_of_mem hy
  have hV : e.source ∩ e ⁻¹' U ∈ 𝓝 (X.projection w) := by
    have ht : e (X.projection w) ∈ U := hew.symm ▸ hwU
    exact inter_mem (e.open_source.mem_nhds hws)
      ((e.continuousOn.continuousAt (e.open_source.mem_nhds hws)).preimage_mem_nhds (hU.mem_nhds ht))
  obtain ⟨V, H, hVo, hwV, hVsub, hH, hHsub, hcover⟩ := exists_collar_neighborhood A hw hV
  have hVs : V ⊆ e.source := hVsub.trans inter_subset_left
  have hW : IsOpen (e '' V) := e.isOpen_image_of_subset_source hVo hVs
  have hwW : w ∈ e '' V := ⟨X.projection w, hwV, hew⟩
  let S (b : Bool) := e '' H b
  have hSc (b : Bool) : IsPreconnected (S b) :=
    (hH b).image e (e.continuousOn.mono ((hHsub b).trans (inter_subset_left.trans hVs)))
  have hmem (b : Bool) {v : ℍ} (hv : v ∈ S b) :
      v ∈ U ∧ X.projection v ∈ range (halfMap A (le_rfl : (0 : ℝ) ≤ 0) (0, b)) := by
    obtain ⟨y, hy, rfl⟩ := hv
    have ht := hVsub (hHsub b hy).1
    exact ⟨ht.2, (hes y ht.1).symm ▸ (hHsub b hy).2⟩
  have hne (b : Bool) (v : ℍ) (hv : v ∈ S b) : f v ≠ 0 :=
    fun h => half_off_core A (hmem b hv).2 ((hzero v (hmem b hv).1).mp h)
  have hsplit {v : ℍ} (hv : v ∈ e '' V) (hv' : f v ≠ 0) : v ∈ S false ∪ S true := by
    obtain ⟨y, hy, rfl⟩ := hv
    have hh := hVsub hy
    rcases hcover hy with hc | hc | hc
    · exact (hv' ((hzero (e y) hh.2).mpr ((hes y hh.1).symm ▸ hc))).elim
    · exact Or.inl ⟨y, hc, rfl⟩
    · exact Or.inr ⟨y, hc, rfl⟩
  obtain ⟨p, hp, hp'⟩ := _root_.mem_closure_iff.mp hpos _ hW hwW
  obtain ⟨q, hq, hq'⟩ := _root_.mem_closure_iff.mp hneg _ hW hwW
  have hpv : 0 < f p := hp'
  have hqv : f q < 0 := hq'
  have hd (b : Bool) (hp : p ∈ S b) (hq : q ∈ S b) : False := by
    rcases (hSc b).mapsTo_Ioi_or_Iio hf.continuousOn (hne b) with hs | hs
    · exact hqv.not_gt (hs hq)
    · exact hpv.not_gt (hs hp)
  rcases hsplit hp hpv.ne' with hp₀ | hp₁ <;> rcases hsplit hq hqv.ne with hq₀ | hq₁
  · exact (hd false hp₀ hq₀).elim
  · exact ⟨p, q, (hmem false hp₀).1, (hmem true hq₁).1, (hmem false hp₀).2,
      (hmem true hq₁).2, mul_neg_of_pos_of_neg hpv hqv⟩
  · exact ⟨q, p, (hmem false hq₀).1, (hmem true hp₁).1, (hmem false hq₀).2,
      (hmem true hp₁).2, mul_neg_of_neg_of_pos hqv hpv⟩
  · exact (hd true hp₁ hq₁).elim

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaCollarGerms
