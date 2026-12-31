/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsAttachmentRim
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRemainingArcs

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalDiskAttachmentRim

open Set Metric Function
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment
open PaperSkeleton.BersDraft.CutMeshEqualityPantsAttachmentRim
open PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedTransport
open PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedDiskAttach
open PaperSkeleton.BersDraft.CutMeshEqualityPantsRemainingArcs

variable {A : Type} [TopologicalSpace A]

private theorem complementary_rim_membership (d : A ≃ₜ Disk) (a : unitInterval → A)
    (ha : Injective a) (hc : Continuous a) (h : ∀ t, (d (a t)).val ∈ sphere (0 : Plane) 1)
    (r : Path (rimLift d a h 0) (rimLift d a h 1))
    (hu : range (rimPath d a hc h) ∪ range r = univ)
    (hm : range (rimPath d a hc h) ∩ range r = {rimLift d a h 0, rimLift d a h 1})
    (z : A) :
    z ∈ range (markedPoint d r) ↔ (d z).val ∈ sphere (0 : Plane) 1 ∧
      z ∉ a '' {t | t ≠ 0 ∧ t ≠ 1} := by
  let P := rimPath d a hc h
  have hval (t : unitInterval) : (P t).val = (d (a t)).val := rfl
  constructor
  · rintro ⟨u, rfl⟩
    have hrim : (d (markedPoint d r u)).val = (r u).val := by
      rw [markedPoint, d.apply_symm_apply] <;> rfl
    refine ⟨hrim.symm ▸ (r u).property, ?_⟩
    rintro ⟨t, ht, he⟩
    have hpr : P t = r u :=
      Subtype.ext ((hval t).trans ((congrArg (fun x => (d x).val) he).trans hrim))
    have hends : P t ∈ ({P 0, P 1} : Set Rim) := by
      change P t ∈ ({rimLift d a h 0, rimLift d a h 1} : Set Rim)
      rw [← hm]
      exact ⟨mem_range_self t, ⟨u, hpr.symm⟩⟩
    rcases mem_insert_iff.mp hends with h0 | h1
    · exact ht.1 (rimLift_injective d a h ha h0)
    · exact ht.2 (rimLift_injective d a h ha (mem_singleton_iff.mp h1))
  · rintro ⟨hz, hn⟩
    let w : Rim := ⟨(d z).val, hz⟩
    have hw : w ∈ range P ∪ range r := by
      rw [hu]
      exact mem_univ _
    have hmem : w ∈ range r := by
      rcases hw with ⟨t, ht⟩ | hw
      · have haz : a t = z := d.injective (Subtype.ext (congrArg (fun v : Rim => v.val) ht))
        by_cases h0 : t = 0
        · exact ⟨0, r.source.trans ((congrArg P h0).symm.trans ht)⟩
        by_cases h1 : t = 1
        · exact ⟨1, r.target.trans ((congrArg P h1).symm.trans ht)⟩
        · exact (hn ⟨t, ⟨h0, h1⟩, haz⟩).elim
      · exact hw
    obtain ⟨t, ht⟩ := hmem
    refine ⟨t, d.injective (Subtype.ext ?_)⟩
    rw [markedPoint, d.apply_symm_apply]
    exact congrArg (fun v : Rim => v.val) ht

/-- Attach the next disk along a parameterized rim arc. The resulting rim
keeps the endpoints and removes exactly the open attaching arc on each disk. -/
theorem exists_disk_attachment_remove_open_rim
    {B : Type} [TopologicalSpace B] [CompactSpace A] [CompactSpace B]
    (D : A ≃ₜ Disk) (E : B ≃ₜ Disk) (a : unitInterval → A) (b : unitInterval → B)
    (ha : Continuous a) (hb : Continuous b) (hai : Injective a) (hbi : Injective b)
    (hra : ∀ t, (D (a t)).val ∈ sphere (0 : Plane) 1)
    (hrb : ∀ t, (E (b t)).val ∈ sphere (0 : Plane) 1) :
    ∃ H : ArcAttachment a b ≃ₜ Disk, Injective (leftPoint a b) ∧ Injective (rightPoint a b) ∧
      (∀ x, (H (leftPoint a b x)).val ∈ sphere (0 : Plane) 1 ↔
        (D x).val ∈ sphere (0 : Plane) 1 ∧ x ∉ a '' {t | t ≠ 0 ∧ t ≠ 1}) ∧
      (∀ y, (H (rightPoint a b y)).val ∈ sphere (0 : Plane) 1 ↔
        (E y).val ∈ sphere (0 : Plane) 1 ∧ y ∉ b '' {t | t ≠ 0 ∧ t ≠ 1}) := by
  obtain ⟨H, r, s, _, _, hu, hm, hv, hn, hi, hj, hL, hR⟩ :=
    exists_attachment_exact_rim (Homeomorph.refl unitInterval) D E
      (rimPath D a ha hra) (rimPath E b hb hrb)
      (rimLift_injective D a hra hai) (rimLift_injective E b hrb hbi) a b
      (fun t => (markedPoint_rimPath D a ha hra t).symm)
      (fun t => (markedPoint_rimPath E b hb hrb t).symm)
  exact ⟨H, hi, hj, fun x => (hL x).trans (complementary_rim_membership D a hai ha hra r hu hm x),
    fun y => (hR y).trans (complementary_rim_membership E b hbi hb hrb s hv hn y)⟩

end Bolza.CutMeshPlanarNormalDiskAttachmentRim
