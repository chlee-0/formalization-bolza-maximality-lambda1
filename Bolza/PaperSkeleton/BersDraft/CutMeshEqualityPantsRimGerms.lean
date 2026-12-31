/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRemainingArcs
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRoundRim
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRimGerms

open Set Metric Topology Function
open ThinPartFermi (Plane)
open CutMeshEqualityPantsArcAttachment CutMeshEqualityPantsMarkedTransport
open CutMeshEqualityPantsMarkedDiskAttach CutMeshEqualityPantsRemainingArcs
open CutMeshEqualityPantsRoundRim

variable {Z : Type} [TopologicalSpace Z] [T2Space Z]

private def pathCoordinate {x y : Z} (r : Path x y) (hr : Injective r) :
    unitInterval ≃ₜ range r := by
  let F (t : unitInterval) : range r := ⟨r t, mem_range_self t⟩
  have hi : Injective F := fun _ _ h => hr (congrArg (fun z : range r => z.val) h)
  have hs : Surjective F := by
    rintro ⟨z, t, ht⟩
    exact ⟨t, Subtype.ext ht⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hi, hs⟩)
    (r.continuous.subtype_mk _)

private theorem pathCoordinate_val {x y : Z} (r : Path x y) (hr : Injective r) (t : unitInterval) :
    (pathCoordinate r hr t).val = r t :=
  rfl

private theorem range_parameter_pos {u : unitInterval → unitInterval}
    (hu : Continuous u)
    (h : u 0 = 0 ∨ u 1 = 0) (t : unitInterval)
    (ht : 0 < t) (hlt : t < max (u 0) (u 1)) :
    ∃ s : unitInterval, s ≠ 0 ∧ s ≠ 1 ∧ u s = t := by
  rcases h with h | h
  · have hle : u 0 ≤ u 1 := by rw [h]; exact (u 1).property.1
    have he : max (u 0) (u 1) = u 1 := max_eq_right hle
    rw [he] at hlt
    have hlo : u 0 ≤ t := by
      rw [h]
      exact (show (0 : unitInterval) ≤ t from ht.le)
    obtain ⟨s, hs⟩ := intermediate_value_univ (0 : unitInterval) 1 hu ⟨hlo, hlt.le⟩
    refine ⟨s, ?_, ?_, hs⟩
    · rintro rfl
      exact ht.ne' (hs.symm.trans h)
    · rintro rfl
      exact hlt.ne hs.symm
  · have hle : u 1 ≤ u 0 := by rw [h]; exact (u 0).property.1
    have he : max (u 0) (u 1) = u 0 := max_eq_left hle
    rw [he] at hlt
    have hlo : u 1 ≤ t := by
      rw [h]
      exact (show (0 : unitInterval) ≤ t from ht.le)
    obtain ⟨s, hs⟩ := intermediate_value_univ (1 : unitInterval) 0 hu ⟨hlo, hlt.le⟩
    refine ⟨s, ?_, ?_, hs⟩
    · rintro rfl
      exact hlt.ne hs.symm
    · rintro rfl
      exact ht.ne' (hs.symm.trans h)

private theorem positive_max_endpoints {u : unitInterval → unitInterval} (hi : Injective u)
    (h : u 0 = 0 ∨ u 1 = 0) : 0 < max (u 0) (u 1) := by
  have he : u 0 ≠ u 1 := hi.ne zero_ne_one
  rcases h with h | h
  · rw [h] at he
    exact (lt_of_le_of_ne (show 0 ≤ u 1 from (u 1).property.1) he).trans_le (le_max_right _ _)
  · rw [h] at he
    exact (lt_of_le_of_ne (show 0 ≤ u 0 from (u 0).property.1) he.symm).trans_le (le_max_left _ _)

/-- Two embedded arcs in one parameterized interval that both touch its
initial endpoint overlap at points interior to both arcs. -/
private theorem overlapping_from_start {x y : Z} (r : Path x y) (hr : Injective r)
    (u v : unitInterval → Z) (huc : Continuous u) (hvc : Continuous v)
    (hui : Injective u) (hvi : Injective v)
    (hur : range u ⊆ range r) (hvr : range v ⊆ range r)
    (hu : u 0 = x ∨ u 1 = x) (hv : v 0 = x ∨ v 1 = x) :
    ∃ s t : unitInterval, s ≠ 0 ∧ s ≠ 1 ∧ u s = v t := by
  let E := pathCoordinate r hr
  let lift (w : unitInterval → Z) (hw : range w ⊆ range r) (t : unitInterval) : unitInterval :=
    E.symm ⟨w t, hw (mem_range_self t)⟩
  have lift_cont (w : unitInterval → Z) (hw : range w ⊆ range r) (hc : Continuous w) :
      Continuous (lift w hw) := E.symm.continuous.comp (hc.subtype_mk _)
  have lift_val (w : unitInterval → Z) (hw : range w ⊆ range r) (t : unitInterval) :
      (E (lift w hw t)).val = w t := by
    change (E (E.symm ⟨w t, hw (mem_range_self t)⟩)).val = _
    rw [E.apply_symm_apply]
  have lift_inj (w : unitInterval → Z) (hw : range w ⊆ range r) (hi : Injective w) :
      Injective (lift w hw) := by
    intro s t h
    exact hi ((lift_val w hw s).symm.trans
      ((congrArg (fun z : unitInterval => (E z).val) h).trans (lift_val w hw t)))
  have lift_zero (w : unitInterval → Z) (hw : range w ⊆ range r) (s : unitInterval)
      (hx : w s = x) : lift w hw s = 0 := by
    apply E.injective
    apply Subtype.ext
    exact (lift_val w hw s).trans (hx.trans ((pathCoordinate_val r hr 0).trans r.source).symm)
  have hu' := hu.imp (lift_zero u hur 0) (lift_zero u hur 1)
  have hv' := hv.imp (lift_zero v hvr 0) (lift_zero v hvr 1)
  let a := max (lift u hur 0) (lift u hur 1)
  let b := max (lift v hvr 0) (lift v hvr 1)
  have ha : 0 < a := positive_max_endpoints (lift_inj u hur hui) hu'
  have hb : 0 < b := positive_max_endpoints (lift_inj v hvr hvi) hv'
  let m := min a b
  have hm : 0 < m := lt_min ha hb
  let c : unitInterval := ⟨m.val / 2, div_nonneg m.property.1 (by norm_num),
    (div_le_self (show 0 ≤ m.val from m.property.1) (by norm_num)).trans m.property.2⟩
  have hc₀ : 0 < c := show (0 : ℝ) < m.val / 2 from half_pos hm
  have hcm : c < m := show m.val / 2 < m.val from half_lt_self hm
  obtain ⟨s, hs₀, hs₁, hs⟩ := range_parameter_pos (lift_cont u hur huc)
    hu' c hc₀ (hcm.trans_le (min_le_left _ _))
  obtain ⟨t, _, _, ht⟩ := range_parameter_pos (lift_cont v hvr hvc)
    hv' c hc₀ (hcm.trans_le (min_le_right _ _))
  exact ⟨s, t, hs₀, hs₁, (lift_val u hur s).symm.trans
    ((congrArg (fun z : unitInterval => (E z).val) (hs.trans ht.symm)).trans (lift_val v hvr t))⟩

variable {A : Type} [TopologicalSpace A] {J : Type} [Finite J]

/-- In a finite rim cover by embedded arcs with disjoint interiors, each
endpoint is shared with exactly one other arc. -/
theorem exists_unique_rim_neighbor (d : A ≃ₜ Disk)
    (m : J → unitInterval → A) (hc : ∀ l, Continuous (m l)) (hi : ∀ l, Injective (m l))
    (hm : ∀ l t, (d (m l t)).val ∈ sphere (0 : Plane) 1)
    (hall : ∀ z : A, (d z).val ∈ sphere (0 : Plane) 1 → ∃ l t, m l t = z)
    (hdisj : ∀ k l : J, l ≠ k → ∀ s t, t ≠ 0 → t ≠ 1 → m l s ≠ m k t)
    (k : J) (w : unitInterval) (hw : w = 0 ∨ w = 1) :
    ∃! l : J, l ≠ k ∧ (m l 0 = m k w ∨ m l 1 = m k w) := by
  let n (l : J) := rimLift d (m l) (hm l)
  let a := rimPath d (m k) (hc k) (hm k)
  have hni (l : J) : Injective (n l) := rimLift_injective d (m l) (hm l) (hi l)
  have hnc (l : J) : Continuous (n l) := (rimPath d (m l) (hc l) (hm l)).continuous
  obtain ⟨r, hr, hcover, hmeet⟩ := exists_complementary_rim_arc a (hni k)
  have hrange := complementary_range d m hc hm hall k (hdisj k) r hr hcover hmeet
  have hrim (l : J) (hl : l ≠ k) : range (n l) ⊆ range r := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨s, hs⟩ := (hrange (m l t)).mpr ⟨l, hl, t, rfl⟩
    refine ⟨s, Subtype.ext ?_⟩
    have he := congrArg (fun z : A => (d z).val) hs
    change (d (d.symm (rimPoint (r s)))).val = (d (m l t)).val at he
    rw [d.apply_symm_apply] at he
    exact he
  have hw' : r w = n k w := by
    rcases hw with rfl | rfl
    · exact r.source
    · exact r.target
  have hwA : markedPoint d r w = m k w := by
    change d.symm (rimPoint (r w)) = _
    rw [hw']
    exact d.symm_apply_apply _
  obtain ⟨l, hl, t, ht⟩ := (hrange (m k w)).mp ⟨w, hwA⟩
  have hend (q : J) (hq : q ≠ k) (s : unitInterval) (hs : m q s = m k w) :
      s = 0 ∨ s = 1 := by
    by_contra hn
    push_neg at hn
    exact (hdisj q k hq.symm w s hn.1 hn.2) hs.symm
  have hlt : m l 0 = m k w ∨ m l 1 = m k w := by
    rcases hend l hl t ht with rfl | rfl
    · exact Or.inl ht
    · exact Or.inr ht
  refine ⟨l, ⟨hl, hlt⟩, ?_⟩
  intro q hq
  by_contra hne
  have hxq : n q 0 = n k w ∨ n q 1 = n k w :=
    hq.2.imp (fun h => Subtype.ext (congrArg (fun z : A => (d z).val) h))
      (fun h => Subtype.ext (congrArg (fun z : A => (d z).val) h))
  have hxl : n l 0 = n k w ∨ n l 1 = n k w :=
    hlt.imp (fun h => Subtype.ext (congrArg (fun z : A => (d z).val) h))
      (fun h => Subtype.ext (congrArg (fun z : A => (d z).val) h))
  have meet : ∃ s t' : unitInterval, s ≠ 0 ∧ s ≠ 1 ∧ n l s = n q t' := by
    rcases hw with rfl | rfl
    · exact overlapping_from_start r hr (n l) (n q) (hnc l) (hnc q)
        (hni l) (hni q) (hrim l hl) (hrim q hq.1) hxl hxq
    · have hsymm : Injective r.symm := hr.comp unitInterval.symm_involutive.injective
      exact overlapping_from_start r.symm hsymm (n l) (n q) (hnc l) (hnc q)
        (hni l) (hni q) (by rw [r.symm_range]; exact hrim l hl)
        (by rw [r.symm_range]; exact hrim q hq.1) hxl hxq
  obtain ⟨s, t', hs₀, hs₁, he⟩ := meet
  have he' : m l s = m q t' :=
    d.injective (Subtype.ext (congrArg (fun z : Rim => z.val) he))
  exact (hdisj l q hne t' s hs₀ hs₁) he'.symm

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRimGerms
