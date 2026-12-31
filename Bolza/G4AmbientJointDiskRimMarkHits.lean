/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakTriple.AnnularCut

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskRimMarkHits

open Set TauCeti
open PeakTriple.AnnularCut (Cut banks)
open PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain (inside)

private theorem mark_intersection {m a b c : ℂ} {K : Set ℂ}
    (hm : m ∈ K) (ha : a ∉ K) (hb : b ∉ K) (hc : c ∉ K) :
    ({m, a, b, c} : Set ℂ) ∩ K = {m} := by
  refine Subset.antisymm ?_ ?_
  · rintro z ⟨hz, hK⟩
    rcases hz with rfl | rfl | rfl | rfl
    · exact mem_singleton _
    · exact (ha hK).elim
    · exact (hb hK).elim
    · exact (hc hK).elim
  · rintro _ rfl
    exact ⟨Or.inl rfl, hm⟩

private theorem bank_mark_off_arm (P : Cut) {x y : ℂ}
    {W J : Set ℂ} (p : Path x y) (hp : p.IsCrosscut (inside J))
    (hJB : Disjoint (inside J) (banks P))
    (hx : x ∈ P.inner) (hy : y ∉ W) {z : ℂ}
    (hB : z ∈ banks P) (hW : z ∈ W) (hI : z ∉ P.inner) : z ∉ range p := by
  intro hz
  have he : z ∉ ({x, y} : Set ℂ) := by
    rintro (rfl | rfl)
    · exact hI hx
    · exact hy hW
  have hm : z ∈ p '' Ioo (0 : unitInterval) 1 := by
    rw [Path.image_Ioo_eq_range_sdiff_endpoints hp.injective]
    exact ⟨hz, he⟩
  obtain ⟨u, hu, rfl⟩ := hm
  exact disjoint_left.mp hJB (hp.mapsTo_interior hu) hB

/-- In the cyclic four-mark set each full outgoing arm contains
exactly its own mark. The original seam marks are interior to the
seams and lie off the inner rim. The other two marks are in the
open sectors. -/
theorem arm_mark_intersections (P : Cut) {W J K : Set ℂ} {x y v w : ℂ}
    (p : Path x y) (q : Path v w) (hp : p.IsCrosscut (inside J))
    (hq : q.IsCrosscut (inside K)) (hdis : Disjoint (range p) (range q))
    (hJB : Disjoint (inside J) (banks P)) (hKB : Disjoint (inside K) (banks P))
    (hx : x ∈ P.inner) (hv : v ∈ P.inner) (hy : y ∉ W) (hw : w ∉ W)
    (s t u e : unitInterval) (h₁W : P.first.path s ∈ W) (h₂W : P.second.path t ∈ W)
    (h₁I : P.first.path s ∉ P.inner) (h₂I : P.second.path t ∉ P.inner)
    (hu : u ∈ Ioo (0 : unitInterval) 1) (he : e ∈ Ioo (0 : unitInterval) 1) :
    let Z : Set ℂ := {P.first.path s, P.second.path t, p u, q e}
    Z ∩ range P.first.path = {P.first.path s} ∧
      Z ∩ range P.second.path = {P.second.path t} ∧
      Z ∩ range p = {p u} ∧ Z ∩ range q = {q e} := by
  let a := P.first.path s
  let b := P.second.path t
  let c := p u
  let d := q e
  have ha : a ∈ range P.first.path := mem_range_self s
  have hb : b ∈ range P.second.path := mem_range_self t
  have hc : c ∈ range p := mem_range_self u
  have hd : d ∈ range q := mem_range_self e
  have hcb : c ∉ banks P := disjoint_left.mp hJB (hp.mapsTo_interior hu)
  have hdb : d ∉ banks P := disjoint_left.mp hKB (hq.mapsTo_interior he)
  have hap := bank_mark_off_arm P p hp hJB hx hy (Or.inl ha) h₁W h₁I
  have hbp := bank_mark_off_arm P p hp hJB hx hy (Or.inr hb) h₂W h₂I
  have haq := bank_mark_off_arm P q hq hKB hv hw (Or.inl ha) h₁W h₁I
  have hbq := bank_mark_off_arm P q hq hKB hv hw (Or.inr hb) h₂W h₂I
  have hperm (a b c d : ℂ) : ({a,b,c,d} : Set ℂ) = {b,a,c,d} := by
    ext z
    simp only [mem_insert_iff, mem_singleton_iff, or_assoc, or_comm, or_left_comm]
  have hflip : ({a,b,c,d} : Set ℂ) = {c,a,b,d} := by
    ext z
    simp only [mem_insert_iff, mem_singleton_iff, or_assoc, or_comm, or_left_comm]
  have hlast : ({a,b,c,d} : Set ℂ) = {d,a,b,c} := by
    ext z
    simp only [mem_insert_iff, mem_singleton_iff, or_assoc, or_comm, or_left_comm]
  refine ⟨mark_intersection ha (fun h => disjoint_left.mp P.disjoint h hb)
    (fun h => hcb (Or.inl h)) (fun h => hdb (Or.inl h)), ?_, ?_, ?_⟩
  · change ({a,b,c,d} : Set ℂ) ∩ range P.second.path = {b}
    rw [hperm a b c d]
    exact mark_intersection hb (disjoint_left.mp P.disjoint ha)
      (fun h => hcb (Or.inr h)) (fun h => hdb (Or.inr h))
  · change ({a,b,c,d} : Set ℂ) ∩ range p = {c}
    rw [hflip]
    exact mark_intersection hc hap hbp (fun h => disjoint_left.mp hdis h hd)
  · change ({a,b,c,d} : Set ℂ) ∩ range q = {d}
    rw [hlast]
    exact mark_intersection hd haq hbq (disjoint_left.mp hdis hc)

end Bolza.G4AmbientJointDiskRimMarkHits
