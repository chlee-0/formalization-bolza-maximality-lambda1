/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SphereMarking
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Order

@[expose] public section
noncomputable section

namespace Bolza.NativeEulerBranchCover

open Function GluedCurve GlobalReciprocal HyperellipticQuotient Set SphereMarking Topology

set_option autoImplicit false in
/-- The branch values of the marked sphere projection, as the six signed coordinate axes. -/
def branchValues : Set Sphere :=
  {q | ∃ j : Fin 3, (q : Ambient) = axis j ∨ (q : Ambient) = -axis j}

private def mark (a : Bool × Fin 3) : Sphere :=
  ⟨if a.1 then axis a.2 else -axis a.2, by
    rcases a with ⟨b, j⟩
    change dist (if b then axis j else -axis j) 0 = 1
    rw [dist_zero_right]
    cases b <;> simp [axis]⟩

private theorem mark_injective : Function.Injective mark := by
  rintro ⟨b, i⟩ ⟨c, j⟩ he
  have hij : i = j := by
    by_contra hn
    have h := congrArg (fun q : Sphere => (q : Ambient) i) he
    cases b <;> cases c <;>
      norm_num [mark, axis, PiLp.neg_apply, PiLp.single_apply, Pi.single_apply, hn, Ne.symm hn] at h
  subst j
  have hbc : b = c := by
    have h := congrArg (fun q : Sphere => (q : Ambient) i) he
    cases b <;> cases c
    · rfl
    · norm_num [mark, axis, PiLp.neg_apply, PiLp.single_apply, Pi.single_apply] at h
    · norm_num [mark, axis, PiLp.neg_apply, PiLp.single_apply, Pi.single_apply] at h
    · rfl
  subst c
  rfl

private theorem range_mark : Set.range mark = branchValues := by
  ext q
  constructor
  · rintro ⟨⟨b, j⟩, rfl⟩
    cases b
    · exact ⟨j, Or.inr rfl⟩
    · exact ⟨j, Or.inl rfl⟩
  · rintro ⟨j, h | h⟩
    · exact ⟨(true, j), Subtype.ext h.symm⟩
    · exact ⟨(false, j), Subtype.ext h.symm⟩

set_option autoImplicit false in
theorem branchValues_ncard : branchValues.ncard = 6 := by
  rw [← range_mark, ← Nat.card_coe_set_eq,
    ← Nat.card_congr (Equiv.ofInjective mark mark_injective)]
  simp [Nat.card_eq_fintype_card, Fintype.card_prod]

private theorem surface_eq_iff (p q : Space) :
    surface p = surface q ↔ q = p ∨ q = hyperelliptic p := by
  rw [surface_quotient p, surface_quotient q, quotientHomeomorph.injective.eq_iff, projection_eq]

private theorem surface_involution (p : Space) : surface (hyperelliptic p) = surface p :=
  ((surface_eq_iff p (hyperelliptic p)).2 (Or.inr rfl)).symm

private theorem branch_singleton (p : Space) (hp : surface p ∈ branchValues) :
    surface ⁻¹' {surface p} = {p} :=
  (singleton_axis_values p).2 hp

private theorem not_fixed (p : Space) (hp : surface p ∉ branchValues) :
    p ≠ hyperelliptic p := by
  intro he
  apply hp
  apply (singleton_axis_values p).1
  rw [surface_fiber p, ← he]
  simp

open scoped Classical in
set_option autoImplicit false in
/-- The six axes have one preimage each. Every other value has two preimages. -/
theorem fiber_ncard (q : Sphere) :
    (surface ⁻¹' {q}).ncard = if q ∈ branchValues then 1 else 2 := by
  classical
  obtain ⟨p, rfl⟩ := surface_surjective q
  by_cases hp : surface p ∈ branchValues
  · simp [hp, branch_singleton p hp]
  · rw [if_neg hp, surface_fiber p]
    exact Set.ncard_pair (not_fixed p hp)

set_option autoImplicit false in
/-- There are six points over the octahedral vertices. -/
theorem branchVertices_ncard : (surface ⁻¹' branchValues).ncard = 6 := by
  let f : ↥(surface ⁻¹' branchValues) → ↥branchValues := branchValues.restrictPreimage surface
  have hinj : Function.Injective f := by
    intro p q he
    apply Subtype.ext
    have hf : (q : Space) ∈ surface ⁻¹' {surface (p : Space)} :=
      (congrArg Subtype.val he).symm
    rw [branch_singleton p p.property] at hf
    exact (Set.mem_singleton_iff.mp hf).symm
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨p, hp⟩ := surface_surjective q
    have hm : surface p ∈ branchValues := by rw [hp]; exact q.property
    exact ⟨⟨p, hm⟩, Subtype.ext hp⟩
  rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩),
    Nat.card_coe_set_eq, branchValues_ncard]

set_option autoImplicit false in
set_option maxHeartbeats 1500000 in
/-- The marked projection has an evenly covered neighborhood with two sheets
at each point away from the six branch values. -/
theorem evenlyCovered (q : Sphere) (hq : q ∉ branchValues) :
    IsEvenlyCovered surface q Bool := by
  obtain ⟨p, rfl⟩ := surface_surjective q
  obtain ⟨A, B, hA, hB, hpA, hpB, hAB⟩ := t2_separation (not_fixed p hq)
  let U := A ∩ hyperelliptic ⁻¹' B
  have hU : IsOpen U := hA.inter (hB.preimage hyperelliptic.continuous)
  have hpU : p ∈ U := ⟨hpA, hpB⟩
  have hdisjU : Disjoint U (hyperelliptic ⁻¹' U) := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have hτA : hyperelliptic z ∈ A := hz'.1
    have hτB : hyperelliptic z ∈ B := hz.2
    exact Set.disjoint_left.mp hAB hτA hτB
  have hinjU : Set.InjOn surface U := by
    intro a ha b hb h
    rcases (surface_eq_iff a b).1 h with rfl | rfl
    · rfl
    · exact (Set.disjoint_left.mp hdisjU ha hb).elim
  let sheets : Bool → Set Space := fun
    | false => U
    | true => hyperelliptic ⁻¹' U
  have hopen (i : Bool) : IsOpen (sheets i) := by
    cases i
    · exact hU
    · exact hU.preimage hyperelliptic.continuous
  have hinj (i : Bool) : (sheets i).InjOn surface := by
    cases i
    · exact hinjU
    · intro a ha b hb he
      have h := hinjU ha hb
        ((surface_involution a).trans (he.trans (surface_involution b).symm))
      simpa only [involution] using congrArg hyperelliptic h
  let V := surface '' U
  have hsurj (i : Bool) : (sheets i).SurjOn surface V := by
    rintro y ⟨z, hz, rfl⟩
    cases i
    · exact ⟨z, hz, rfl⟩
    · refine ⟨hyperelliptic z, ?_, surface_involution z⟩
      change hyperelliptic (hyperelliptic z) ∈ U
      rwa [involution]
  have hdisj : Pairwise (Disjoint on sheets) := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact hdisjU
    · exact hdisjU.symm
    · exact (hij rfl).elim
  have hexhaust : surface ⁻¹' V ⊆ ⋃ i, sheets i := by
    rintro z ⟨w, hw, he⟩
    rcases (surface_eq_iff w z).1 he with rfl | rfl
    · exact Set.mem_iUnion.mpr ⟨false, hw⟩
    · refine Set.mem_iUnion.mpr ⟨true, ?_⟩
      change hyperelliptic (hyperelliptic w) ∈ U
      rwa [involution]
  have hopen_iff (i : Bool) {W : Set Sphere} (hW : W ⊆ V) :
      IsOpen W ↔ IsOpen (surface ⁻¹' W ∩ sheets i) := by
    constructor
    · exact fun hw => (hw.preimage surface_continuous).inter (hopen i)
    · intro hw
      have he : surface '' (surface ⁻¹' W ∩ sheets i) = W := by
        apply Set.Subset.antisymm
        · rintro y ⟨z, hz, rfl⟩
          exact hz.1
        · intro y hy
          obtain ⟨z, hz, rfl⟩ := hsurj i (hW hy)
          exact ⟨z, ⟨hy, hz⟩, rfl⟩
      rw [← he]
      exact surface_open _ hw
  letI : Nonempty (Sphere → Space) := ⟨fun _ => p⟩
  let T := IsOpen.trivializationDiscrete sheets V (surface_open U hU) hopen_iff
    hinj hsurj hdisj hexhaust
  exact IsEvenlyCovered.of_trivialization (t := T) ⟨p, hpU, rfl⟩

set_option autoImplicit false in
theorem covering_away_from_branches : IsCoveringMapOn surface branchValuesᶜ :=
  fun q hq => (evenlyCovered q hq).to_isEvenlyCovered_preimage

end Bolza.NativeEulerBranchCover

#print axioms Bolza.NativeEulerBranchCover.branchValues
#print axioms Bolza.NativeEulerBranchCover.branchValues_ncard
#print axioms Bolza.NativeEulerBranchCover.fiber_ncard
#print axioms Bolza.NativeEulerBranchCover.branchVertices_ncard
#print axioms Bolza.NativeEulerBranchCover.evenlyCovered
#print axioms Bolza.NativeEulerBranchCover.covering_away_from_branches
