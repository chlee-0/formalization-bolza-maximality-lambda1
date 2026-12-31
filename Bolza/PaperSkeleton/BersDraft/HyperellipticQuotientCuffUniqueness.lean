/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientTwoPointLift
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffHalfShift
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffTrace

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffUniqueness

open Set Model Geodesics Hyperelliptic HyperellipticQuotientBasic
open HyperellipticQuotientCuffAxis HyperellipticQuotientCuffHalfShift
open HyperellipticQuotientCuffTrace HyperellipticQuotientPositiveLift
open HyperellipticQuotientTwoPointLift ThinPartUniformizingAction
open scoped UpperHalfPlane

variable {X : GenusTwo}

/-- The arclength-circle restriction leaves a fixed point off the cuff.
If a cuff has a fixed point, its reflected restriction has at most two. -/
theorem exists_fixed_off_cuff (h : Hyperelliptic X) (c : SimpleGeodesic X.val) :
    ∃ p ∈ fixedPoints h, p ∉ range c.path := by
  by_contra hn
  have hsub : fixedPoints h ⊆ range c.path := by
    intro p hp
    by_contra hc
    exact hn ⟨p, hp, hc⟩
  obtain ⟨p, hp⟩ := Set.nonempty_of_ncard_ne_zero (s := fixedPoints h) (by rw [fixedPoints_ncard]; omega)
  have hp' := hsub hp
  rw [← range_periodic_cuff c] at hp'
  obtain ⟨o, rfl⟩ := hp'
  have he := cuff_trace_fixed h c o hp
  have hsubset : fixedPoints h ⊆
      {c.periodicExtension o, c.periodicExtension (o + 1 / 2)} :=
    fun x hx => by
      rw [← he]
      exact ⟨hx, hsub hx⟩
  have hle := Set.ncard_le_ncard hsubset ((finite_singleton _).insert _)
  rw [fixedPoints_ncard] at hle
  have hpair := Set.ncard_insert_le (c.periodicExtension o)
    ({c.periodicExtension (o + 1 / 2)} : Set X.val.carrier)
  rw [Set.ncard_singleton] at hpair
  omega

/-- The common fixed-free cuff forces the same half-period shift.
Positive lifts agreeing on the cuff then agree on the whole surface. -/
theorem involutions_eq_of_invariant_fixedFree_cuff (h k : Hyperelliptic X)
    (c : SimpleGeodesic X.val) (hh : h.ι '' range c.path = range c.path)
    (hk : k.ι '' range c.path = range c.path)
    (hf : Disjoint (fixedPoints h) (range c.path))
    (kf : Disjoint (fixedPoints k) (range c.path)) : h.ι = k.ι := by
  obtain ⟨p, hp⟩ := Set.nonempty_of_ncard_ne_zero (s := fixedPoints h) (by rw [fixedPoints_ncard]; omega)
  obtain ⟨q, hq⟩ := Set.nonempty_of_ncard_ne_zero (s := fixedPoints k) (by rw [fixedPoints_ncard]; omega)
  obtain ⟨z, hz⟩ := projection_surjective X.val p
  obtain ⟨w, hw⟩ := projection_surjective X.val q
  obtain ⟨a, _, ha⟩ := exists_positive_fixing_lift h z (by rw [hz]; exact hp)
  obtain ⟨b, _, hb⟩ := exists_positive_fixing_lift k w (by rw [hw]; exact hq)
  obtain ⟨G, hG, htrace⟩ := exists_centered_cuff_axis c 0
  have hline (s : ℝ) : X.val.projection (nativeSL2 a (G s)) =
      X.val.projection (nativeSL2 b (G s)) := by
    have he := htrace (s / c.length)
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ c.positive.ne', zero_add] at he
    calc
      _ = h.ι (X.val.projection (G s)) := ha (G s)
      _ = c.periodicExtension (s / c.length + 1 / 2) := by
        rw [he, invariant_cuff_half_shift h c hh hf]
      _ = k.ι (X.val.projection (G s)) := by
        rw [he, invariant_cuff_half_shift k c hk kf]
      _ = _ := (hb (G s)).symm
  apply Equiv.ext
  intro x
  obtain ⟨y, rfl⟩ := projection_surjective X.val x
  rw [← ha, ← hb]
  exact projected_positive_agree_of_line X.val a b G hG hline y

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffUniqueness
