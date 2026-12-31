/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Straightening.CrosscutSeparation
import all Bolza.ThetaFamily.DoubleAtlasClosedSewing

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesCrosscutRim

open Set Metric Topology TauCeti

abbrev Disk := closedBall (0 : ℂ) 1
abbrev Rim := sphere (0 : ℂ) 1

variable {x y : ℂ}

theorem cut_subset_disk {p : Path x y} (hp : p.IsCrosscut (ball (0 : ℂ) 1)) :
    range p ⊆ Disk := by
  simpa only [closure_ball (0 : ℂ) one_ne_zero] using hp.range_subset_closure

private theorem hits_rim_iff (p a : Path x y) (hp : p.IsCrosscut (ball (0 : ℂ) 1))
    (hai : Function.Injective a) (ha : range a ⊆ Rim) (s t : unitInterval) :
    p s = a t ↔ (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) := by
  constructor
  · intro h
    by_cases hs₀ : s = 0
    · subst s
      exact Or.inl ⟨rfl, hai (h.symm.trans (p.source.trans a.source.symm))⟩
    by_cases hs₁ : s = 1
    · subst s
      exact Or.inr ⟨rfl, hai (h.symm.trans (p.target.trans a.target.symm))⟩
    have hi : s ∈ Ioo (0 : unitInterval) 1 :=
      ⟨lt_of_le_of_ne (show (0 : unitInterval) ≤ s from s.property.1) (fun he => hs₀ he.symm),
        lt_of_le_of_ne (show s ≤ (1 : unitInterval) from s.property.2) hs₁⟩
    have hb : a t ∈ ball (0 : ℂ) 1 := h ▸ hp.mapsTo_interior hi
    have hr : a t ∈ Rim := ha (mem_range_self t)
    have he : dist (a t) (0 : ℂ) = 1 := mem_sphere.mp hr
    have hlt : dist (a t) (0 : ℂ) < 1 := mem_ball.mp hb
    rw [he] at hlt
    exact (lt_irrefl (1 : ℝ) hlt).elim
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact p.source.trans a.source.symm
    · exact p.target.trans a.target.symm

private def rimPoint (p a : Path x y) : unitInterval ⊕ unitInterval → (range p ∪ range a : Set ℂ) :=
  Sum.elim (fun t => ⟨p t, Or.inl (mem_range_self t)⟩)
    (fun t => ⟨a t, Or.inr (mem_range_self t)⟩)

private theorem rimPoint_quotient (p a : Path x y) : IsQuotientMap (rimPoint p a) := by
  apply IsQuotientMap.of_surjective_continuous
  · rintro ⟨z, ⟨t, rfl⟩ | ⟨t, rfl⟩⟩
    · exact ⟨Sum.inl t, rfl⟩
    · exact ⟨Sum.inr t, rfl⟩
  · exact (p.continuous.subtype_mk _).sumElim (a.continuous.subtype_mk _)

private theorem same_rim_fibres (p q a : Path x y)
    (hp : p.IsCrosscut (ball (0 : ℂ) 1)) (hq : q.IsCrosscut (ball (0 : ℂ) 1))
    (hai : Function.Injective a) (ha : range a ⊆ Rim) (s t : unitInterval ⊕ unitInterval) :
    rimPoint p a s = rimPoint p a t ↔ rimPoint q a s = rimPoint q a t := by
  rcases s with s | s <;> rcases t with t | t
  · rw [Subtype.ext_iff, Subtype.ext_iff]
    change p s = p t ↔ q s = q t
    exact hp.injective.eq_iff.trans hq.injective.eq_iff.symm
  · rw [Subtype.ext_iff, Subtype.ext_iff]
    change p s = a t ↔ q s = a t
    exact (hits_rim_iff p a hp hai ha s t).trans (hits_rim_iff q a hq hai ha s t).symm
  · rw [Subtype.ext_iff, Subtype.ext_iff]
    change a s = p t ↔ a s = q t
    exact eq_comm.trans (((hits_rim_iff p a hp hai ha t s).trans
      (hits_rim_iff q a hq hai ha t s).symm).trans eq_comm)
  · constructor
    · intro h
      exact Subtype.ext (congrArg (fun z : (range p ∪ range a : Set ℂ) => z.val) h)
    · intro h
      exact Subtype.ext (congrArg (fun z : (range q ∪ range a : Set ℂ) => z.val) h)

/-- Replace the crosscut parameters while fixing the marked outer arc. -/
theorem exists_rim_replacement (p q a : Path x y)
    (hp : p.IsCrosscut (ball (0 : ℂ) 1)) (hq : q.IsCrosscut (ball (0 : ℂ) 1))
    (hai : Function.Injective a) (ha : range a ⊆ Rim) :
    ∃ F : (range p ∪ range a : Set ℂ) ≃ₜ (range q ∪ range a : Set ℂ),
      (∀ t : unitInterval, (F ⟨p t, Or.inl (mem_range_self t)⟩).val = q t) ∧
      ∀ t : unitInterval, (F ⟨a t, Or.inr (mem_range_self t)⟩).val = a t := by
  obtain ⟨F, hF⟩ := ThetaFamily.DoubleAtlasClosedSewing.compare_maps
    (rimPoint_quotient p a) (rimPoint_quotient q a) (same_rim_fibres p q a hp hq hai ha)
  refine ⟨F, ?_, ?_⟩
  · intro t
    exact congrArg (fun z : (range q ∪ range a : Set ℂ) => z.val) (hF (Sum.inl t))
  · intro t
    exact congrArg (fun z : (range q ∪ range a : Set ℂ) => z.val) (hF (Sum.inr t))

end Bolza.G4TorusSidesCrosscutRim
