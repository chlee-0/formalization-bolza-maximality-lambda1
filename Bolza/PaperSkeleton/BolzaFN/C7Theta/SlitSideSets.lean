/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BolzaFN.C7Theta.FixedCuffFamily

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitSideSets

open Set Topology
open GluedCurve (Space)
open GlobalReciprocal (hyperelliptic)
open BranchMarks (quotientMap fixed_iff_marked)
open SlitComplement (uncut branchValues_subset_slits)

def uncutPreimage : Set Space := quotientMap ⁻¹' uncut

abbrev Trivialization := uncutPreimage ≃ₜ (uncut × Bool)

def side (E : Trivialization) (b : Bool) : Set Space :=
  Subtype.val '' ((fun p : uncutPreimage => (E p).2) ⁻¹' {b})

theorem mem_side_iff (E : Trivialization) (b : Bool) {p : Space} :
    p ∈ side E b ↔ ∃ hp : p ∈ uncutPreimage, (E ⟨p, hp⟩).2 = b := by
  constructor
  · rintro ⟨⟨p, hp⟩, he, rfl⟩
    exact ⟨hp, he⟩
  · rintro ⟨hp, he⟩
    exact ⟨⟨p, hp⟩, he, rfl⟩

theorem over_open : IsOpen uncutPreimage := by
  obtain ⟨c, _, _, hc⟩ := FixedCuffFamily.exists_reference_cuffs
  have ho : IsOpen (⋃ i, range (c i).path)ᶜ :=
    (isClosed_iUnion_of_finite fun i => (isCompact_range (c i).path.continuous).isClosed).isOpen_compl
  exact (congrArg (fun s : Set Space => IsOpen s) hc).mp ho

theorem side_open (E : Trivialization) (b : Bool) : IsOpen (side E b) :=
  over_open.isOpenMap_subtypeVal _ ((isOpen_discrete {b}).preimage (continuous_snd.comp E.continuous))

theorem sides_disjoint (E : Trivialization) : Disjoint (side E false) (side E true) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨h₀, hfalse⟩ := (mem_side_iff E false).mp hp
  obtain ⟨_, htrue⟩ := (mem_side_iff E true).mp hq
  exact Bool.false_ne_true (hfalse.symm.trans htrue)

theorem sides_union (E : Trivialization) : side E false ∪ side E true = uncutPreimage := by
  ext p
  constructor
  · rintro (hp | hp)
    · exact ((mem_side_iff E false).mp hp).1
    · exact ((mem_side_iff E true).mp hp).1
  · intro hp
    cases h : (E ⟨p, hp⟩).2
    · exact Or.inl ((mem_side_iff E false).mpr ⟨hp, h⟩)
    · exact Or.inr ((mem_side_iff E true).mpr ⟨hp, h⟩)

private theorem quotient_even (p : Space) : quotientMap (hyperelliptic p) = quotientMap p :=
  congrArg SphereMarking.lineHomeomorph (BranchProjection.branch_even p)

private theorem over_no_fixed {p : Space} (hp : p ∈ uncutPreimage) : hyperelliptic p ≠ p :=
  fun he => hp (branchValues_subset_slits ((fixed_iff_marked p).mp he))

private theorem label_flip {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

/-- The two labels differ on the two points of every unbranched fiber. -/
theorem move_side (E : Trivialization)
    (hE : ∀ p : uncutPreimage, (E p).1.val = quotientMap p.val)
    {b : Bool} {p : Space} (hp : p ∈ side E b) : hyperelliptic p ∈ side E (!b) := by
  obtain ⟨hp', hpLabel⟩ := (mem_side_iff E b).mp hp
  have hq : hyperelliptic p ∈ uncutPreimage := by
    change quotientMap (hyperelliptic p) ∈ uncut
    exact (congrArg (fun q : SphereMarking.Sphere => q ∈ uncut) (quotient_even p)).mpr hp'
  have hb₀ : (E ⟨hyperelliptic p, hq⟩).1 = (E ⟨p, hp'⟩).1 :=
    Subtype.ext ((hE ⟨_, hq⟩).trans ((quotient_even p).trans (hE ⟨p, hp'⟩).symm))
  have hneq : (E ⟨hyperelliptic p, hq⟩).2 ≠ b := by
    intro he
    exact over_no_fixed hp' (congrArg Subtype.val
      (E.injective (Prod.ext hb₀ (he.trans hpLabel.symm))))
  exact (mem_side_iff E (!b)).mpr ⟨hq, label_flip hneq⟩

theorem preimage_true (E : Trivialization)
    (hE : ∀ p : uncutPreimage, (E p).1.val = quotientMap p.val) :
    hyperelliptic ⁻¹' side E true = side E false := by
  ext p
  constructor
  · intro hp
    have h : hyperelliptic p ∈ side E true := hp
    simpa only [HyperellipticQuotient.involution, Bool.not_true] using move_side E hE (b := true) h
  · intro hp
    change hyperelliptic p ∈ side E true
    simpa only [Bool.not_false] using move_side E hE (b := false) hp

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitSideSets
