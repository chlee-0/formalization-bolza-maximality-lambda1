/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Symmetry.RealizeDescentData

@[expose] public section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Symmetry.RealizeDescentBijective

open Set Function
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open ThetaFamily.Double ThetaFamily.Symmetry.RealizeDescentData

variable {H : RightAngledHexagon} {t : Fin 3 → ℝ} {Y : Type*}

private theorem descend_injective (f : Bool → Pants H → Y)
    (hcross : ∀ p q, f false p = f true q ↔ Cross H t p q)
    (hf : ∀ b, Injective (f b)) : Injective (descend f hcross) := by
  intro x y hxy
  obtain ⟨⟨b, p⟩, rfl⟩ := (proj_quotient H t).surjective x
  obtain ⟨⟨c, q⟩, rfl⟩ := (proj_quotient H t).surjective y
  change f b p = f c q at hxy
  change incl H t b p = incl H t c q
  cases b <;> cases c
  · exact congrArg (incl H t false) (hf false hxy)
  · exact (incl_eq_iff H t false true p q).mpr
      (Or.inr ⟨Bool.false_ne_true, (hcross p q).mp hxy⟩)
  · exact ((incl_eq_iff H t false true q p).mpr
      (Or.inr ⟨Bool.false_ne_true, (hcross q p).mp hxy.symm⟩)).symm
  · exact congrArg (incl H t true) (hf true hxy)

private theorem descend_surjective (f : Bool → Pants H → Y)
    (hcross : ∀ p q, f false p = f true q ↔ Cross H t p q)
    (hcover : range (f false) ∪ range (f true) = univ) :
    Surjective (descend f hcross) := by
  intro y
  have hy : y ∈ range (f false) ∪ range (f true) := hcover.symm ▸ mem_univ y
  rcases hy with ⟨p, hp⟩ | ⟨q, hq⟩
  · exact ⟨incl H t false p, (descend_incl f hcross false p).trans hp⟩
  · exact ⟨incl H t true q, (descend_incl f hcross true q).trans hq⟩

/-- Same-piece injectivity and the complete mixed fibre rule identify the quotient fibres. -/
theorem descend_bijective (f : Bool → Pants H → Y)
    (hcross : ∀ p q, f false p = f true q ↔ Cross H t p q)
    (hf : ∀ b, Injective (f b)) (hcover : range (f false) ∪ range (f true) = univ) :
    Bijective (descend f hcross) :=
  ⟨descend_injective f hcross hf, descend_surjective f hcross hcover⟩

end Bolza.ThetaFamily.Symmetry.RealizeDescentBijective
