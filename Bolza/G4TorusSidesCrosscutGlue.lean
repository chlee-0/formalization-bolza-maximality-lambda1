/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesCrosscutSector
import Bolza.ThetaFamily.DoubleAtlasClosedSewing

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesCrosscutGlue

open Set Metric Topology TauCeti
open G4TorusSidesCrosscutRim G4TorusSidesCrosscutSector
open ThetaFamily.DoubleAtlasClosedSewing (closed_pair_homeomorph closedEmbedding_into)

variable {x y : ℂ}

private def intoDisk {A : Set ℂ} (hA : A ⊆ Disk) (z : A) : Disk := ⟨z.val, hA z.property⟩

private theorem range_intoDisk {A : Set ℂ} (hA : A ⊆ Disk) :
    range (intoDisk hA) = Subtype.val ⁻¹' A := by
  ext z
  constructor
  · rintro ⟨v, rfl⟩
    exact v.property
  · intro hz
    exact ⟨⟨z.val, hz⟩, Subtype.ext rfl⟩

private theorem intoDisk_closedEmbedding {A : Set ℂ} (hA : A ⊆ Disk) (hc : IsClosed A) :
    IsClosedEmbedding (intoDisk hA) :=
  closedEmbedding_into hc IsEmbedding.subtypeVal (range_intoDisk hA)

private theorem range_cover {A B : Set ℂ} (hA : A ⊆ Disk) (hB : B ⊆ Disk)
    (hU : A ∪ B = Disk) : range (intoDisk hA) ∪ range (intoDisk hB) = univ := by
  rw [range_intoDisk, range_intoDisk, ← preimage_union, hU]
  exact eq_univ_of_forall fun z => z.property

private theorem cross_piece_agreement (p q : Path x y)
    {A B C D : Set ℂ} (hA : A ⊆ Disk) (hB : B ⊆ Disk) (hC : C ⊆ Disk) (hD : D ⊆ Disk)
    (hAB : A ∩ B = range p) (hCD : C ∩ D = range q) (e : A ≃ₜ C) (f : B ≃ₜ D)
    (he : ∀ (t : unitInterval) (ht : p t ∈ A), (e ⟨p t, ht⟩).val = q t)
    (hf : ∀ (t : unitInterval) (ht : p t ∈ B), (f ⟨p t, ht⟩).val = q t)
    (a : A) (b : B) :
    intoDisk hA a = intoDisk hB b ↔ intoDisk hC (e a) = intoDisk hD (f b) := by
  constructor
  · intro h
    have hab : a.val = b.val := congrArg (fun z : Disk => z.val) h
    have hmem : a.val ∈ range p := by rw [← hAB]; exact ⟨a.property, hab.symm ▸ b.property⟩
    obtain ⟨t, ht⟩ := hmem
    have hpa : p t ∈ A := ht.symm ▸ a.property
    have hpb : p t ∈ B := (ht.trans hab).symm ▸ b.property
    have ha : (⟨p t, hpa⟩ : A) = a := Subtype.ext ht
    have hb : (⟨p t, hpb⟩ : B) = b := Subtype.ext (ht.trans hab)
    have hqa : (e a).val = q t := (congrArg (fun z : A => (e z).val) ha).symm.trans (he t hpa)
    have hqb : (f b).val = q t := (congrArg (fun z : B => (f z).val) hb).symm.trans (hf t hpb)
    exact Subtype.ext (hqa.trans hqb.symm)
  · intro h
    have hab : (e a).val = (f b).val := congrArg (fun z : Disk => z.val) h
    have hmem : (e a).val ∈ range q := by
      rw [← hCD]
      exact ⟨(e a).property, hab.symm ▸ (f b).property⟩
    obtain ⟨t, ht⟩ := hmem
    have hcut : p t ∈ A ∩ B := by rw [hAB]; exact mem_range_self t
    have ha : (⟨p t, hcut.1⟩ : A) = a := e.injective (Subtype.ext ((he t hcut.1).trans ht))
    have hb : (⟨p t, hcut.2⟩ : B) = b := f.injective (Subtype.ext ((hf t hcut.2).trans (ht.trans hab)))
    exact Subtype.ext ((congrArg Subtype.val ha).symm.trans (congrArg Subtype.val hb))

private theorem hull_closed {J : Set ℂ} (hJ : IsJordanCurve J) : IsClosed (filledHull J) :=
  hJ.isCompact.isClosed.isClosed_filledHull

/-- A disk crosscut can be replaced by any other crosscut with the same
endpoints by a homeomorphism fixing the rim pointwise. The path parameter
on the replaced crosscut is retained exactly. -/
theorem exists_disk_crosscut_replacement (p q : Path x y)
    (hp : p.IsCrosscut (ball (0 : ℂ) 1)) (hq : q.IsCrosscut (ball (0 : ℂ) 1)) :
    ∃ F : Disk ≃ₜ Disk,
      (∀ t : unitInterval, (F ⟨p t, cut_subset_disk hp (mem_range_self t)⟩).val = q t) ∧
      ∀ z : Disk, z.val ∈ Rim → F z = z := by
  obtain ⟨a, b, hai, hbi, hrim, hends, _, _, _, _⟩ :=
    hp.exists_filledHull_union_filledHull_eq_closedBall
  have ha : range a ⊆ Rim := subset_union_left.trans hrim.subset
  have hb : range b ⊆ Rim := subset_union_right.trans hrim.subset
  let A := filledHull (range p ∪ range a)
  let B := filledHull (range p ∪ range b)
  let C := filledHull (range q ∪ range a)
  let D := filledHull (range q ∪ range b)
  have hU : A ∪ B = Disk := hp.filledHull_union_filledHull_eq_closedBall hai hbi ha hb hends
  have hV : C ∪ D = Disk := hq.filledHull_union_filledHull_eq_closedBall hai hbi ha hb hends
  have hAB : A ∩ B = range p :=
    hp.filledHull_inter_filledHull_eq_range_of_subset_sphere hai hbi ha hb hends
  have hCD : C ∩ D = range q :=
    hq.filledHull_inter_filledHull_eq_range_of_subset_sphere hai hbi ha hb hends
  have hA : A ⊆ Disk := subset_union_left.trans hU.subset
  have hB : B ⊆ Disk := subset_union_right.trans hU.subset
  have hC : C ⊆ Disk := subset_union_left.trans hV.subset
  have hD : D ⊆ Disk := subset_union_right.trans hV.subset
  obtain ⟨e, he, hea⟩ := exists_sector_replacement p q a hp hq hai ha
  obtain ⟨f, hf, hfb⟩ := exists_sector_replacement p q b hp hq hbi hb
  have hce := (intoDisk_closedEmbedding hC
    (hull_closed (hq.isJordanCurve_range_union_range_of_subset_sphere hai ha))).comp e.isClosedEmbedding
  have hcf := (intoDisk_closedEmbedding hD
    (hull_closed (hq.isJordanCurve_range_union_range_of_subset_sphere hbi hb))).comp f.isClosedEmbedding
  have hcov : range (intoDisk hC ∘ e) ∪ range (intoDisk hD ∘ f) = univ := by
    rw [e.surjective.range_comp, f.surjective.range_comp]
    exact range_cover hC hD hV
  obtain ⟨F, hFe, hFf⟩ := closed_pair_homeomorph
    (intoDisk_closedEmbedding hA (hull_closed (hp.isJordanCurve_range_union_range_of_subset_sphere hai ha)))
    (intoDisk_closedEmbedding hB (hull_closed (hp.isJordanCurve_range_union_range_of_subset_sphere hbi hb)))
    hce hcf (range_cover hA hB hU) hcov (cross_piece_agreement p q hA hB hC hD hAB hCD e f he hf)
  refine ⟨F, ?_, ?_⟩
  · intro t
    let z : A := ⟨p t, subset_filledHull (Or.inl (mem_range_self t))⟩
    exact (congrArg Subtype.val (hFe z)).trans (he t z.property)
  · rintro ⟨z, hz⟩ hzR
    have hm : z ∈ range a ∪ range b := hrim.symm.subset hzR
    rcases hm with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · let w : A := ⟨a t, subset_filledHull (Or.inr (mem_range_self t))⟩
      exact Subtype.ext ((congrArg Subtype.val (hFe w)).trans (hea t w.property))
    · let w : B := ⟨b t, subset_filledHull (Or.inr (mem_range_self t))⟩
      exact Subtype.ext ((congrArg Subtype.val (hFf w)).trans (hfb t w.property))

end Bolza.G4TorusSidesCrosscutGlue
