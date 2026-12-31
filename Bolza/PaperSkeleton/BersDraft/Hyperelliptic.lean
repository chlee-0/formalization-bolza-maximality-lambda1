/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Model
public import Mathlib.Data.Set.Card

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.Hyperelliptic

open Model
open scoped ENNReal NNReal

/-- The native Riemannian edistance used by the sewn charts. -/
abbrev intrinsicEDist (X : Surface) (p q : X.carrier) : ℝ≥0∞ :=
  @edist X.carrier (intrinsicPseudoMetric X).toEDist p q

/-- The data used to form the hyperelliptic cone quotient. The half-turn
condition is written in the native edistance with a finite radius. -/
structure Hyperelliptic (X : GenusTwo) where
  ι : X.val.carrier ≃ X.val.carrier
  ι_isometry : @Isometry X.val.carrier X.val.carrier
    (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric X.val) ι
  ι_invol : ∀ p, ι (ι p) = p
  fixed_card : {p | ι p = p}.ncard = 6
  local_halfTurn : ∀ p, ι p = p → ∃ r : ℝ≥0, 0 < r ∧ ∀ x,
    intrinsicEDist X.val p x < (r : ℝ≥0∞) →
    intrinsicEDist X.val x (ι x) = 2 * intrinsicEDist X.val p x

private theorem fixed_card_conj {X Y : GenusTwo} (e : X.val.carrier ≃ Y.val.carrier)
    (f : X.val.carrier → X.val.carrier) (h : Hyperelliptic Y)
    (hconj : ∀ p, e (f p) = h.ι (e p)) : {p | f p = p}.ncard = 6 := by
  have hset : e '' {p | f p = p} = {q | h.ι q = q} := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      change f p = p at hp
      change h.ι (e p) = e p
      rw [← hconj, hp]
    · intro hq
      change h.ι q = q at hq
      obtain ⟨p, rfl⟩ := e.surjective q
      refine ⟨p, e.injective ?_, rfl⟩
      exact (hconj p).trans hq
  calc
    {p | f p = p}.ncard = (e '' {p | f p = p}).ncard :=
      (Set.ncard_image_of_injective _ e.injective).symm
    _ = 6 := by rw [hset, h.fixed_card]

/-- Conjugation transports the involution, its six fixed points and the
metric half-turn condition through a native isometry. -/
@[no_expose] def Hyperelliptic.ofIsometric {X Y : GenusTwo}
    (hXY : Isometric X.val Y.val) (h : Hyperelliptic Y) : Hyperelliptic X := by
  let f := Classical.choice hXY
  let e := @IsometryEquiv.toEquiv X.val.carrier Y.val.carrier
    (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric Y.val) f
  let g := (e.trans h.ι).trans e.symm
  have hconj (p : X.val.carrier) : e (g p) = h.ι (e p) :=
    e.apply_symm_apply (h.ι (e p))
  have hd (p q : X.val.carrier) :
      intrinsicEDist Y.val (e p) (e q) = intrinsicEDist X.val p q :=
    @IsometryEquiv.edist_eq X.val.carrier Y.val.carrier
      (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric Y.val) f p q
  refine ⟨g, ?_, ?_, fixed_card_conj e g h hconj, ?_⟩
  · intro p q
    change intrinsicEDist X.val (g p) (g q) = intrinsicEDist X.val p q
    calc
      _ = intrinsicEDist Y.val (h.ι (e p)) (h.ι (e q)) := by
        rw [← hconj p, ← hconj q, hd]
      _ = intrinsicEDist Y.val (e p) (e q) := h.ι_isometry (e p) (e q)
      _ = _ := hd p q
  · intro p
    apply e.injective
    rw [hconj, hconj, h.ι_invol]
  · intro p hp
    have hfix : h.ι (e p) = e p := (hconj p).symm.trans (congrArg e hp)
    obtain ⟨r, hr, hlocal⟩ := h.local_halfTurn (e p) hfix
    refine ⟨r, hr, fun x hx => ?_⟩
    rw [← hd x (g x), hconj, ← hd p x]
    exact hlocal (e x) (by rwa [hd])

end Bolza.PaperSkeleton.BersDraft.Hyperelliptic
