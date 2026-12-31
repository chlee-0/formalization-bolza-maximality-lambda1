/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Constructions

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleAtlasClosedSewing

open Set Function Topology

variable {A B X Y Z : Type*}
variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
variable [TopologicalSpace Y] [TopologicalSpace Z]

private theorem pair_quotient {l : A → X} {r : B → X}
    (hl : IsClosedEmbedding l) (hr : IsClosedEmbedding r)
    (hc : range l ∪ range r = univ) : IsQuotientMap (Sum.elim l r) := by
  have hcl : IsClosedMap (Sum.elim l r) := by
    intro s hs
    rw [image_sumElim]
    exact (hl.isClosedMap _ ((isClosed_sum_iff.mp hs).1)).union
      (hr.isClosedMap _ ((isClosed_sum_iff.mp hs).2))
  apply hcl.isQuotientMap (hl.continuous.sumElim hr.continuous)
  intro x
  have hx : x ∈ range l ∪ range r := by rw [hc]; exact mem_univ _
  rcases hx with ⟨p, hp⟩ | ⟨q, hq⟩
  · exact ⟨Sum.inl p, hp⟩
  · exact ⟨Sum.inr q, hq⟩

private theorem compare_maps {p : Z → X} {q : Z → Y}
    (hp : IsQuotientMap p) (hq : IsQuotientMap q)
    (hfibre : ∀ z w, p z = p w ↔ q z = q w) :
    ∃ e : X ≃ₜ Y, ∀ z, e (p z) = q z := by
  let f : X → Y := q ∘ surjInv hp.surjective
  let g : Y → X := p ∘ surjInv hq.surjective
  have hf (z : Z) : f (p z) = q z :=
    (hfibre _ _).mp (rightInverse_surjInv hp.surjective (p z))
  have hg (z : Z) : g (q z) = p z :=
    (hfibre _ _).mpr (rightInverse_surjInv hq.surjective (q z))
  have hfg : LeftInverse g f := by
    rintro x
    obtain ⟨z, rfl⟩ := hp.surjective x
    rw [hf, hg]
  have hgf : RightInverse g f := by
    rintro y
    obtain ⟨z, rfl⟩ := hq.surjective y
    rw [hg, hf]
  have hfc : Continuous f := hp.continuous_iff.mpr (by
    have he : f ∘ p = q := funext hf
    rw [he]
    exact hq.continuous)
  have hgc : Continuous g := hq.continuous_iff.mpr (by
    have he : g ∘ q = p := funext hg
    rw [he]
    exact hp.continuous)
  exact ⟨⟨⟨f, g, hfg, hgf⟩, hfc, hgc⟩, hf⟩

/-- Two closed covers by the same pieces give a homeomorphism when
they identify exactly the same cross-piece pairs. -/
theorem closed_pair_homeomorph {l : A → X} {r : B → X} {l' : A → Y} {r' : B → Y}
    (hl : IsClosedEmbedding l) (hr : IsClosedEmbedding r)
    (hl' : IsClosedEmbedding l') (hr' : IsClosedEmbedding r')
    (hx : range l ∪ range r = univ) (hy : range l' ∪ range r' = univ)
    (hfibre : ∀ a b, l a = r b ↔ l' a = r' b) :
    ∃ e : X ≃ₜ Y, (∀ a, e (l a) = l' a) ∧ ∀ b, e (r b) = r' b := by
  have hker : ∀ z w : A ⊕ B, Sum.elim l r z = Sum.elim l r w ↔
      Sum.elim l' r' z = Sum.elim l' r' w := by
    rintro (a | b) (c | d)
    · exact hl.injective.eq_iff.trans hl'.injective.eq_iff.symm
    · exact hfibre a d
    · exact eq_comm.trans ((hfibre c b).trans eq_comm)
    · exact hr.injective.eq_iff.trans hr'.injective.eq_iff.symm
  obtain ⟨e, he⟩ := compare_maps (pair_quotient hl hr hx) (pair_quotient hl' hr' hy) hker
  exact ⟨e, fun a => he (Sum.inl a), fun b => he (Sum.inr b)⟩

/-- A map into a subtype is a closed embedding if its ambient map is an
embedding and its range is the trace of an ambient closed set. -/
theorem closedEmbedding_into {U C : Set X} {f : A → U} (hC : IsClosed C)
    (hf : IsEmbedding (Subtype.val ∘ f : A → X))
    (hRange : range f = Subtype.val ⁻¹' C) : IsClosedEmbedding f := by
  have hv : IsEmbedding (Subtype.val : U → X) := IsEmbedding.subtypeVal
  refine ⟨(hv.of_comp_iff).mp hf, ?_⟩
  rw [hRange]
  exact hC.preimage continuous_subtypeVal

end Bolza.ThetaFamily.DoubleAtlasClosedSewing
