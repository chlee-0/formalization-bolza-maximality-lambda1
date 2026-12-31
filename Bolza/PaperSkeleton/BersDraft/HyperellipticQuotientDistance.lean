/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBasic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientDistance

open PaperSkeleton.Model Hyperelliptic HyperellipticQuotientBasic
open scoped ENNReal

variable {X : GenusTwo}

private theorem orbitEDist_le_of_rel (h : Hyperelliptic X) (x : X.val.carrier)
    {y z : X.val.carrier} (hz : (orbit h).r y z) :
    orbitEDist h x y ≤ intrinsicEDist X.val x z := by
  change z = y ∨ z = h.ι y at hz
  rcases hz with rfl | rfl
  · exact min_le_left _ _
  · exact min_le_right _ _

/-- The minimum over representatives is attained in the second orbit even
when the chosen representative of the first orbit is held fixed. -/
theorem orbitEDist_realized (h : Hyperelliptic X) (x y : X.val.carrier) :
    ∃ z, (orbit h).r y z ∧ orbitEDist h x y = intrinsicEDist X.val x z := by
  rcases le_total (intrinsicEDist X.val x y) (intrinsicEDist X.val x (h.ι y)) with hle | hle
  · exact ⟨y, Or.inl rfl, min_eq_left hle⟩
  · exact ⟨h.ι y, Or.inr rfl, min_eq_right hle⟩

private theorem orbitEDist_triangle (h : Hyperelliptic X) (x y z : X.val.carrier) :
    orbitEDist h x z ≤ orbitEDist h x y + orbitEDist h y z := by
  obtain ⟨y', hy', hxy⟩ := orbitEDist_realized h x y
  obtain ⟨z', hz', hyz⟩ := orbitEDist_realized h y' z
  have hcongr : orbitEDist h y' z = orbitEDist h y z :=
    orbitEDist_congr h hy' ((orbit h).iseqv.refl z)
  calc
    orbitEDist h x z ≤ intrinsicEDist X.val x z' := orbitEDist_le_of_rel h x hz'
    _ ≤ intrinsicEDist X.val x y' + intrinsicEDist X.val y' z' :=
      (intrinsicPseudoMetric X.val).edist_triangle x y' z'
    _ = orbitEDist h x y + orbitEDist h y z := by rw [← hxy, ← hyz, hcongr]

theorem quotientEDist_triangle (h : Hyperelliptic X) (u v w : Space h) :
    quotientEDist h u w ≤ quotientEDist h u v + quotientEDist h v w := by
  refine Quotient.inductionOn₃ u v w fun x y z => ?_
  exact orbitEDist_triangle h x y z

theorem quotientEDist_comm (h : Hyperelliptic X) (u v : Space h) :
    quotientEDist h u v = quotientEDist h v u := by
  refine Quotient.inductionOn₂ u v fun x y => ?_
  change orbitEDist h x y = orbitEDist h y x
  have hcross : intrinsicEDist X.val x (h.ι y) = intrinsicEDist X.val y (h.ι x) :=
    ((intrinsicPseudoMetric X.val).edist_comm x (h.ι y)).trans
      (by simpa only [h.ι_invol] using h.ι_isometry y (h.ι x))
  have hcomm : intrinsicEDist X.val x y = intrinsicEDist X.val y x :=
    (intrinsicPseudoMetric X.val).edist_comm x y
  unfold orbitEDist
  rw [hcross, hcomm]

theorem quotientEDist_eq_zero (h : Hyperelliptic X) (u v : Space h) :
    quotientEDist h u v = 0 ↔ u = v := by
  refine Quotient.inductionOn₂ u v fun x y => ?_
  change orbitEDist h x y = 0 ↔ project h x = project h y
  constructor
  · intro hz
    obtain ⟨z, hz', he⟩ := orbitEDist_realized h x y
    have hxz : x = z := (intrinsicMetric X.val).eq_of_edist_eq_zero (he.symm.trans hz)
    exact (congrArg (project h) hxz).trans ((project_eq h y z).2 hz').symm
  · intro hxy
    have hy : (orbit h).r x y := (project_eq h x y).1 hxy
    rw [orbitEDist_congr h ((orbit h).iseqv.refl x) hy]
    exact le_antisymm ((min_le_left _ _).trans_eq ((intrinsicPseudoMetric X.val).edist_self x))
      zero_le

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientDistance
