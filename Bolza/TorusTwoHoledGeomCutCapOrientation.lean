/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledGeomCutCapSigns

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledGeomCutCapOrientation

open PaperSkeleton.BersDraft.CutMeshBase
open TorusTwoHoledCutCappedParity TorusTwoHoledCutOrientedSlots
open TorusTwoHoledGeomCutCapDarts TorusTwoHoledGeomCutCapSigns

variable {v e f b : ℕ} {M : SurfaceMesh v e f b}

/-- Each cap runs against the direction induced by its triangles. The
orientation is chosen at position zero of the original marked rim. -/
def orientCaps (O : OrientedSlots M) : OrientedSlots M :=
  { O with capPositive := fun q => if bankSign O ⟨q,0⟩ = 1 then false else true }

private theorem orientCaps_triangle (O : OrientedSlots M) {p : Fin e × Bool} {q : Fin f × Fin 3}
    (hp : O.slot p = Sum.inl q) :
    tail (orientCaps O) p = tail O p ∧ head (orientCaps O) p = head O p := by
  have hp' : (orientCaps O).slot p = Sum.inl q := hp
  constructor
  · rw [tail_triangle (orientCaps O) hp', tail_triangle O hp] <;> rfl
  · rw [head_triangle (orientCaps O) hp', head_triangle O hp] <;> rfl

private theorem orientCaps_pair (O : OrientedSlots M)
    (hrev : ∀ p : Fin e × Bool, p.1 ∉ M.boundaryEdges → tail O (edgeReversal e p) = head O p)
    (w : CapSides M) :
    tail (orientCaps O) (rimDart O w) = head (orientCaps O) (bankDart O w) ∧
      head (orientCaps O) (rimDart O w) = tail (orientCaps O) (bankDart O w) := by
  let p := rimDart O w
  let q := bankDart O w
  let x := (M.cycle w.1).vertex w.2
  let y := (M.cycle w.1).vertex (w.2 + 1)
  let Q := orientCaps O
  have hs : Q.capPositive w.1 = if bankSign O w = 1 then false else true := by
    change (if bankSign O ⟨w.1,0⟩ = 1 then false else true) = _
    rw [bankSign_constant O hrev w.1 0 w.2]
  have hcap : Q.slot p = Sum.inr w := rimDart_slot O w
  obtain ⟨u, hu⟩ := bankDart_triangle O w
  obtain ⟨ht, hh⟩ := orientCaps_triangle O hu
  have hb := directed_bank_ends O w
  have hpTail : tail Q p = if Q.capPositive w.1 then x else y := by
    rw [tail_cap Q hcap]
    cases h : Q.capPositive w.1 <;> simp only [h, Bool.false_eq_true, if_false, if_true, x, y]
  have hpHead : head Q p = if Q.capPositive w.1 then y else x := by
    rw [head_cap Q hcap]
    cases h : Q.capPositive w.1 <;> simp only [h, Bool.false_eq_true, if_false, if_true, x, y]
  change tail Q p = head Q q ∧ head Q p = tail Q q
  rw [hpTail, hpHead, ht, hh, hs]
  by_cases h : bankSign O w = 1
  · rw [if_pos h] at hb
    have ht' : tail O q = x := congrArg Prod.fst hb
    have hh' : head O q = y := congrArg Prod.snd hb
    simpa only [if_pos h, Bool.false_eq_true, if_false] using And.intro hh'.symm ht'.symm
  · rw [if_neg h] at hb
    have ht' : tail O q = y := congrArg Prod.fst hb
    have hh' : head O q = x := congrArg Prod.snd hb
    simpa only [if_neg h, if_true] using And.intro hh'.symm ht'.symm

private theorem edge_dart_cases {p q : Fin e × Bool} (h : p.1 = q.1) :
    p = q ∨ p = edgeReversal e q := by
  rcases p with ⟨a,s⟩
  rcases q with ⟨b,t⟩
  change a = b at h
  subst b
  cases s <;> cases t <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- Opposite directions at interior triangle pairs extend to opposite
directions at every edge of the capped mesh. -/
theorem orientCaps_reverseHead (O : OrientedSlots M)
    (hrev : ∀ p : Fin e × Bool, p.1 ∉ M.boundaryEdges → tail O (edgeReversal e p) = head O p)
    (p : Fin e × Bool) : tail (orientCaps O) (edgeReversal e p) = head (orientCaps O) p := by
  by_cases hp : p.1 ∈ M.boundaryEdges
  · obtain ⟨q, i, hi⟩ := (M.boundaryCover p.1).mp hp
    let w : CapSides M := ⟨q,i⟩
    have he : p.1 = (rimDart O w).1 := hi.symm.trans (rimDart_edge O w).symm
    obtain rfl | rfl := edge_dart_cases he
    · exact (orientCaps_pair O hrev w).2.symm
    · rw [edgeReversal_sq_apply]
      exact (orientCaps_pair O hrev w).1
  · have hp' : (edgeReversal e p).1 ∉ M.boundaryEdges := hp
    obtain ⟨a, ha⟩ := interior_dart_triangle O p hp
    obtain ⟨b, hb⟩ := interior_dart_triangle O (edgeReversal e p) hp'
    rw [(orientCaps_triangle O hb).1, (orientCaps_triangle O ha).2]
    exact hrev p hp

end Bolza.TorusTwoHoledGeomCutCapOrientation
