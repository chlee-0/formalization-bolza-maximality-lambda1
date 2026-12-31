/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalCircleChords
public import Bolza.CutMeshPlanarNormalBandRectangle
import Bolza.CutMeshPlanarNormalBandSlices

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalSecantColors

open Set Metric Topology
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
open CutMeshPlanarNormalCircleLift CutMeshPlanarNormalCircleOrder CutMeshPlanarNormalCircleChords
open CutMeshPlanarNormalChordLine CutMeshPlanarNormalBandRectangle CutMeshPlanarNormalBandSlices

private theorem roundPoint_exists_of_mem_sphere {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    ∃ x : UnitAddCircle, roundPoint x = z := by
  obtain ⟨x, hx⟩ := (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).surjective
    (⟨z, hz⟩ : Circle)
  exact ⟨x, congrArg (fun w : Circle => w.val) hx⟩

private theorem secant_sign_witnesses {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : p ≠ q) :
    (∃ x : UnitAddCircle, 0 < chordSide p q (roundPoint x)) ∧
    (∃ x : UnitAddCircle, chordSide p q (roundPoint x) < 0) := by
  obtain ⟨r, hr, hs⟩ := exists_width_open_slices hp hq hpq
  obtain ⟨H, hH⟩ := exists_band_rectangle p q r hr (fun t ht => hs t (abs_le.mpr ht))
  have hle : -r ≤ r := (neg_nonpos.mpr hr.le).trans hr.le
  let posLevel : ↥(Icc (-r) r) := ⟨r, hle, le_rfl⟩
  let negLevel : ↥(Icc (-r) r) := ⟨-r, le_rfl, hle⟩
  have hpos := (hH posLevel 0).2.mpr (Or.inl rfl)
  have hneg := (hH negLevel 0).2.mpr (Or.inl rfl)
  obtain ⟨x, hx⟩ := roundPoint_exists_of_mem_sphere hpos
  obtain ⟨y, hy⟩ := roundPoint_exists_of_mem_sphere hneg
  refine ⟨⟨x, ?_⟩, ⟨y, ?_⟩⟩
  · rw [hx, (hH posLevel 0).1]
    exact hr
  · rw [hy, (hH negLevel 0).1]
    exact neg_neg_of_pos hr

/-- Any closed two-part separation of the twice-punctured circle gives
the same pairwise side relation as the straight secant. -/
theorem secant_sign_iff_same_color {p q : UnitAddCircle} (hpq : p ≠ q)
    {U V : Set UnitAddCircle} (hU : IsClosed U) (hV : IsClosed V)
    (hcover : ({p, q} : Set UnitAddCircle)ᶜ ⊆ U ∪ V)
    (hdis : ∀ z ∈ ({p, q} : Set UnitAddCircle)ᶜ, z ∈ U → z ∉ V)
    (h₀ : (({p, q} : Set UnitAddCircle)ᶜ ∩ U).Nonempty)
    (h₁ : (({p, q} : Set UnitAddCircle)ᶜ ∩ V).Nonempty)
    {x y : UnitAddCircle} (hx : x ∈ ({p, q} : Set UnitAddCircle)ᶜ)
    (hy : y ∈ ({p, q} : Set UnitAddCircle)ᶜ) :
    ((0 ≤ chordSide (roundPoint p) (roundPoint q) (roundPoint x)) ↔
      (0 ≤ chordSide (roundPoint p) (roundPoint q) (roundPoint y))) ↔ (x ∈ U ↔ y ∈ U) := by
  let s := chordSide (roundPoint p) (roundPoint q) ∘ roundPoint
  let A : Set UnitAddCircle := {z | 0 ≤ s z}
  let B : Set UnitAddCircle := {z | s z ≤ 0}
  have hs : Continuous s := (chordSide_continuous _ _).comp roundPoint_continuous
  have hn : roundPoint p ≠ roundPoint q := fun h => hpq (roundPoint_injective h)
  have hz (z : UnitAddCircle) : s z = 0 ↔ z = p ∨ z = q := by
    change chordSide (roundPoint p) (roundPoint q) (roundPoint z) = 0 ↔ z = p ∨ z = q
    rw [chordSide_zero_iff (roundPoint_norm p) (roundPoint_norm q) (roundPoint_norm z) hn]
    exact or_congr roundPoint_injective.eq_iff roundPoint_injective.eq_iff
  have hab : ({p, q} : Set UnitAddCircle)ᶜ ⊆ A ∪ B := fun z _ => le_total 0 (s z)
  have hsep : ∀ z ∈ ({p, q} : Set UnitAddCircle)ᶜ, z ∈ A → z ∉ B := by
    intro z hzW ha hb
    change 0 ≤ s z at ha
    change s z ≤ 0 at hb
    exact hzW (by simpa only [mem_insert_iff, mem_singleton_iff] using (hz z).mp (le_antisymm hb ha))
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := secant_sign_witnesses (roundPoint_norm p) (roundPoint_norm q) hn
  have hnA : (({p, q} : Set UnitAddCircle)ᶜ ∩ A).Nonempty := by
    refine ⟨u, ?_, hu.le⟩
    intro h
    exact hu.ne' ((hz u).mpr (by simpa only [mem_insert_iff, mem_singleton_iff] using h))
  have hnB : (({p, q} : Set UnitAddCircle)ᶜ ∩ B).Nonempty := by
    refine ⟨v, ?_, hv.le⟩
    intro h
    exact hv.ne ((hz v).mpr (by simpa only [mem_insert_iff, mem_singleton_iff] using h))
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective p
  change circlePoint a = p at ha
  let t := circleLift a q
  have ht : circlePoint t = q := circlePoint_lift a q
  have hat : a < t := circleLift_gt (fun he => hpq (ha.symm.trans he.symm))
  have hta : t < a + 1 := (circleLift_mem a q).2
  have hreal : ({circlePoint a, circlePoint t} : Set UnitAddCircle) = {p, q} := by rw [ha, ht]
  have hx' : x ∈ ({circlePoint a, circlePoint t} : Set UnitAddCircle)ᶜ := by rwa [hreal]
  have hy' : y ∈ ({circlePoint a, circlePoint t} : Set UnitAddCircle)ᶜ := by rwa [hreal]
  have hsign := same_arc_iff_same_color hat hta
    (show IsClosed A from isClosed_le continuous_const hs)
    (show IsClosed B from isClosed_le hs continuous_const)
    (by simpa only [hreal] using hab) (by simpa only [hreal] using hsep)
    (by simpa only [hreal] using hnA) (by simpa only [hreal] using hnB) hx' hy'
  exact hsign.symm.trans (same_arc_iff_same_color hat hta hU hV
    (by simpa only [hreal] using hcover) (by simpa only [hreal] using hdis)
    (by simpa only [hreal] using h₀) (by simpa only [hreal] using h₁) hx' hy')

end Bolza.CutMeshPlanarNormalSecantColors
