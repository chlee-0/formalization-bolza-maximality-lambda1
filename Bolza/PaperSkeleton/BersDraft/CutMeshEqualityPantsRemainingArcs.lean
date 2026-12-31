/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedDiskAttach
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRemainingArcs

open Set Metric Topology Function
open ThinPartFermi (Plane)
open CutMeshEqualityPantsArcAttachment CutMeshEqualityPantsMarkedTransport
open CutMeshEqualityPantsMarkedDiskAttach

variable {A : Type} [TopologicalSpace A]

def rimLift (d : A ≃ₜ Disk) (a : unitInterval → A)
    (h : ∀ t, (d (a t)).val ∈ sphere (0 : Plane) 1) (t : unitInterval) : Rim :=
  ⟨(d (a t)).val, h t⟩

def rimPath (d : A ≃ₜ Disk) (a : unitInterval → A) (hc : Continuous a)
    (h : ∀ t, (d (a t)).val ∈ sphere (0 : Plane) 1) :
    Path (rimLift d a h 0) (rimLift d a h 1) where
  toFun := rimLift d a h
  continuous_toFun := (continuous_subtypeVal.comp (d.continuous.comp hc)).subtype_mk _
  source' := rfl
  target' := rfl

theorem rimLift_injective (d : A ≃ₜ Disk) (a : unitInterval → A)
    (h : ∀ t, (d (a t)).val ∈ sphere (0 : Plane) 1) (ha : Injective a) :
    Injective (rimLift d a h) :=
  fun _ _ he => ha (d.injective (Subtype.ext (congrArg (fun z : Rim => z.val) he)))

theorem markedPoint_rimPath (d : A ≃ₜ Disk) (a : unitInterval → A)
    (hc : Continuous a) (h : ∀ t, (d (a t)).val ∈ sphere (0 : Plane) 1)
    (t : unitInterval) : markedPoint d (rimPath d a hc h) t = a t := by
  change d.symm (d (a t)) = _
  exact d.symm_apply_apply _

private theorem interval_nonendpoints_dense :
    Dense {t : unitInterval | t ≠ 0 ∧ t ≠ 1} := by
  intro t
  rw [closure_subtype]
  have h : (Subtype.val : unitInterval → ℝ) '' {s : unitInterval | s ≠ 0 ∧ s ≠ 1} =
      Ioo (0 : ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨s, ⟨h₀, h₁⟩, rfl⟩
      exact ⟨lt_of_le_of_ne s.property.1 (fun he => h₀ (Subtype.ext he.symm)),
        lt_of_le_of_ne s.property.2 (fun he => h₁ (Subtype.ext he))⟩
    · intro hx
      exact ⟨⟨x, hx.1.le, hx.2.le⟩,
        ⟨fun he => hx.1.ne (congrArg (fun t : unitInterval => t.val) he).symm,
         fun he => hx.2.ne (congrArg (fun t : unitInterval => t.val) he)⟩, rfl⟩
  rw [h, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  exact t.property

/-- Removing a joining arc from a finite rim cover leaves exactly the
complementary closed arc, including its two endpoints. -/
theorem complementary_range {J : Type} [Finite J] (d : A ≃ₜ Disk)
    (m : J → unitInterval → A) (hc : ∀ l, Continuous (m l))
    (hm : ∀ l t, (d (m l t)).val ∈ sphere (0 : Plane) 1)
    (hall : ∀ z : A, (d z).val ∈ sphere (0 : Plane) 1 → ∃ l t, m l t = z)
    (k : J) (hdisj : ∀ l : J, l ≠ k → ∀ s t, t ≠ 0 → t ≠ 1 → m l s ≠ m k t)
    (r : Path (rimLift d (m k) (hm k) 0) (rimLift d (m k) (hm k) 1)) (hr : Injective r)
    (hcover : range (rimLift d (m k) (hm k)) ∪ range r = univ)
    (hmeet : range (rimLift d (m k) (hm k)) ∩ range r =
      {rimLift d (m k) (hm k) 0, rimLift d (m k) (hm k) 1}) (z : A) :
    z ∈ range (markedPoint d r) ↔ ∃ l : J, l ≠ k ∧ ∃ t, m l t = z := by
  let a := rimLift d (m k) (hm k)
  let S : Set Rim := ⋃ l : {l : J // l ≠ k}, range (rimLift d (m l.val) (hm l.val))
  have hclosed : IsClosed S := by
    apply isClosed_iUnion_of_finite
    intro l
    exact (isCompact_range (rimPath d (m l.val) (hc l.val) (hm l.val)).continuous).isClosed
  have hrsub : ∀ t, r t ∈ S := by
    intro t
    apply closure_minimal (t := r ⁻¹' S) _ (hclosed.preimage r.continuous)
      (interval_nonendpoints_dense t)
    rintro u ⟨hu₀, hu₁⟩
    obtain ⟨l, s, hs⟩ := hall (markedPoint d r u) (by
      change (d (d.symm (rimPoint (r u)))).val ∈ sphere (0 : Plane) 1
      rw [d.apply_symm_apply]
      exact (r u).property)
    have hval : rimLift d (m l) (hm l) s = r u := by
      apply Subtype.ext
      change (d (m l s)).val = _
      rw [hs, markedPoint, d.apply_symm_apply] <;> rfl
    by_cases he : l = k
    · subst l
      have hj : r u ∈ ({a 0, a 1} : Set Rim) := by
        rw [← hmeet]
        exact ⟨⟨s, hval⟩, mem_range_self u⟩
      rcases mem_insert_iff.mp hj with hj | hj
      · exact (hu₀ (hr (hj.trans r.source.symm))).elim
      · exact (hu₁ (hr ((mem_singleton_iff.mp hj).trans r.target.symm))).elim
    · exact mem_iUnion.mpr ⟨⟨l, he⟩, s, hval⟩
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨l, s, hs⟩ := mem_iUnion.mp (hrsub t)
    refine ⟨l.val, l.property, s, d.injective (Subtype.ext ?_)⟩
    rw [markedPoint, d.apply_symm_apply]
    exact congrArg (fun y : Rim => y.val) hs
  · rintro ⟨l, hl, s, rfl⟩
    let v := rimLift d (m l) (hm l) s
    have hv : v ∈ range a ∪ range r := by rw [hcover]; exact mem_univ _
    suffices v ∈ range r by
      obtain ⟨t, ht⟩ := this
      exact ⟨t, d.injective (Subtype.ext (by
        rw [markedPoint, d.apply_symm_apply]
        exact congrArg (fun y : Rim => y.val) ht))⟩
    rcases hv with ⟨t, ht⟩ | h
    · by_cases h₀ : t = 0
      · exact ⟨0, (r.source.trans (congrArg a h₀).symm).trans ht⟩
      · by_cases h₁ : t = 1
        · exact ⟨1, (r.target.trans (congrArg a h₁).symm).trans ht⟩
        · have he : m k t = m l s :=
            d.injective (Subtype.ext (congrArg (fun y : Rim => y.val) ht))
          exact (hdisj l hl s t h₀ h₁ he.symm).elim
    · exact h

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRemainingArcs
