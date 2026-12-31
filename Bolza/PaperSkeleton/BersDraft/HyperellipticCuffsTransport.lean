/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.Hyperelliptic
import all Bolza.PaperSkeleton.BersDraft.Hyperelliptic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticCuffsTransport

open Set PaperSkeleton.Model Hyperelliptic

private theorem image_fixed_of_conj {α β : Type*} (e : α ≃ β)
    (f : α → α) (g : β → β) (U : Set α) (V : Set β)
    (hU : e '' U = V) (hconj : ∀ p, e (f p) = g (e p)) :
    e '' {p ∈ U | f p = p} = {q ∈ V | g q = q} := by
  rw [← hU]
  ext q
  constructor
  · rintro ⟨p, ⟨hp, hfp⟩, rfl⟩
    exact ⟨⟨p, hp, rfl⟩, (hconj p).symm.trans (congrArg e hfp)⟩
  · rintro ⟨⟨p, hp, rfl⟩, hgp⟩
    exact ⟨p, ⟨hp, e.injective ((hconj p).trans hgp)⟩, rfl⟩

theorem ncard_fixed_of_conj {α β : Type*} (e : α ≃ β)
    (f : α → α) (g : β → β) (U : Set α) (V : Set β)
    (hU : e '' U = V) (hconj : ∀ p, e (f p) = g (e p)) :
    {p ∈ U | f p = p}.ncard = {q ∈ V | g q = q}.ncard := by
  rw [← image_fixed_of_conj e f g U V hU hconj, ncard_image_of_injective _ e.injective]

theorem image_eq_of_conj {α β : Type*} (e : α ≃ β)
    (f : α → α) (g : β → β) (U : Set α) (V : Set β)
    (hU : e '' U = V) (hconj : ∀ p, e (f p) = g (e p)) (hV : g '' V = V) :
    f '' U = U := by
  have he : e '' (f '' U) = e '' U := by
    rw [image_image]
    calc
      (e ∘ f) '' U = (g ∘ e) '' U := image_congr fun p _ => hconj p
      _ = g '' (e '' U) := (image_image g e U).symm
      _ = e '' U := by rw [hU, hV]
  simpa only [preimage_image_eq _ e.injective] using
    congrArg (fun W : Set β => e ⁻¹' W) he

/-- The conjugation in `Hyperelliptic.ofIsometric` with the isometry
supplied explicitly, so that its action on marked sets can be used. -/
@[no_expose] def ofIsometryEquiv {X Y : GenusTwo}
    (f : @IsometryEquiv X.val.carrier Y.val.carrier
      (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric Y.val))
    (h : Hyperelliptic Y) : Hyperelliptic X := by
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

theorem ofIsometryEquiv_conj {X Y : GenusTwo}
    (f : @IsometryEquiv X.val.carrier Y.val.carrier
      (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric Y.val))
    (h : Hyperelliptic Y) (p : X.val.carrier) :
    let e := @IsometryEquiv.toEquiv X.val.carrier Y.val.carrier
      (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric Y.val) f
    e ((ofIsometryEquiv (X := X) f h).ι p) = h.ι (e p) :=
  (@IsometryEquiv.toEquiv X.val.carrier Y.val.carrier
    (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric Y.val) f).apply_symm_apply _

theorem ofIsometryEquiv_choice_ι {X Y : GenusTwo}
    (hXY : Isometric X.val Y.val) (h : Hyperelliptic Y) :
    (ofIsometryEquiv (X := X) (Classical.choice hXY) h).ι =
      (Hyperelliptic.ofIsometric (X := X) hXY h).ι := by
  apply Equiv.ext
  intro p
  unfold ofIsometryEquiv Hyperelliptic.ofIsometric
  rfl

end Bolza.PaperSkeleton.BersDraft.HyperellipticCuffsTransport
