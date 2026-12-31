/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Symmetry.RealizeDescentData

@[expose] public section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Symmetry.RealizeDescentCuffs

open Set Function
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open ThetaFamily.CuffCircle ThetaFamily.Double

variable {H : RightAngledHexagon} {t : Fin 3 → ℝ} {Y : Type*}

/-- If the intersection consists of the labelled cuff traces, every mixed equality
comes from the prescribed fold. Injectivity on each piece recovers both preimages. -/
theorem mixed_eq_iff_of_cuffs (f : Bool → Pants H → Y) (hf : ∀ b, Injective (f b))
    (C : Fin 3 → Set Y) (hinter : range (f false) ∩ range (f true) = ⋃ i, C i)
    (hlabel : ∀ i, range (fun s => f false (cuffParam H i s)) = C i)
    (hsew : ∀ i s, f false (cuffParam H i s) = f true (paired H t i s))
    (p q : Pants H) : f false p = f true q ↔ Cross H t p q := by
  constructor
  · intro hpq
    have hx : f false p ∈ range (f false) ∩ range (f true) :=
      ⟨mem_range_self p, ⟨q, hpq.symm⟩⟩
    rw [hinter, mem_iUnion] at hx
    obtain ⟨i, hi⟩ := hx
    rw [← hlabel i] at hi
    obtain ⟨s, hs⟩ := hi
    exact ⟨i, s, hf false hs.symm, hf true (hpq.symm.trans (hs.symm.trans (hsew i s)))⟩
  · rintro ⟨i, s, rfl, rfl⟩
    exact hsew i s

end Bolza.ThetaFamily.Symmetry.RealizeDescentCuffs
