/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.Hyperelliptic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBasic

open PaperSkeleton.Model Hyperelliptic
open scoped ENNReal

variable {X : GenusTwo}

/-- The Weierstrass points of the given involution. -/
def fixedPoints (h : Hyperelliptic X) : Set X.val.carrier := {x | h.ι x = x}

theorem fixedPoints_ncard (h : Hyperelliptic X) : (fixedPoints h).ncard = 6 :=
  h.fixed_card

theorem fixedPoints_finite (h : Hyperelliptic X) : (fixedPoints h).Finite := by
  apply Set.finite_of_ncard_ne_zero
  rw [fixedPoints_ncard]
  exact Nat.succ_ne_zero 5

/-- The two-element orbit relation, with a singleton orbit at a fixed point. -/
def orbit (h : Hyperelliptic X) : Setoid X.val.carrier where
  r x y := y = x ∨ y = h.ι x
  iseqv :=
    ⟨fun _ => Or.inl rfl, by
      intro x y hxy
      rcases hxy with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (h.ι_invol x).symm, by
      intro x y z hxy hyz
      rcases hxy with rfl | rfl
      · exact hyz
      · rcases hyz with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (h.ι_invol x)⟩

abbrev Space (h : Hyperelliptic X) := Quotient (orbit h)

def project (h : Hyperelliptic X) (x : X.val.carrier) : Space h := Quotient.mk (orbit h) x

theorem project_eq (h : Hyperelliptic X) (x y : X.val.carrier) :
    project h x = project h y ↔ y = x ∨ y = h.ι x :=
  Quotient.eq

theorem project_ι (h : Hyperelliptic X) (x : X.val.carrier) :
    project h (h.ι x) = project h x :=
  ((project_eq h x (h.ι x)).2 (Or.inr rfl)).symm

/-- Distance between the two orbits, computed with the native surface metric. -/
def orbitEDist (h : Hyperelliptic X) (x y : X.val.carrier) : ℝ≥0∞ :=
  min (intrinsicEDist X.val x y) (intrinsicEDist X.val x (h.ι y))

theorem orbitEDist_left_ι (h : Hyperelliptic X) (x y : X.val.carrier) :
    orbitEDist h (h.ι x) y = orbitEDist h x y := by
  have hi (a b : X.val.carrier) :
      intrinsicEDist X.val (h.ι a) (h.ι b) = intrinsicEDist X.val a b :=
    h.ι_isometry a b
  have hs : intrinsicEDist X.val (h.ι x) y = intrinsicEDist X.val x (h.ι y) := by
    simpa only [h.ι_invol] using hi x (h.ι y)
  unfold orbitEDist
  rw [hs, hi x y, min_comm]

theorem orbitEDist_right_ι (h : Hyperelliptic X) (x y : X.val.carrier) :
    orbitEDist h x (h.ι y) = orbitEDist h x y := by
  unfold orbitEDist
  rw [h.ι_invol, min_comm]

theorem orbitEDist_congr (h : Hyperelliptic X) {x x' y y' : X.val.carrier}
    (hx : (orbit h).r x x') (hy : (orbit h).r y y') :
    orbitEDist h x' y' = orbitEDist h x y := by
  change x' = x ∨ x' = h.ι x at hx
  change y' = y ∨ y' = h.ι y at hy
  rcases hx with rfl | rfl
  · rcases hy with rfl | rfl
    · rfl
    · apply orbitEDist_right_ι
  · rcases hy with rfl | rfl
    · apply orbitEDist_left_ι
    · rw [orbitEDist_left_ι, orbitEDist_right_ι]

/-- The representative formula descends in both variables. -/
def quotientEDist (h : Hyperelliptic X) : Space h → Space h → ℝ≥0∞ :=
  Quotient.lift
    (fun x => Quotient.lift (orbitEDist h x) fun _ _ hy =>
      (orbitEDist_congr h ((orbit h).iseqv.refl x) hy).symm)
    (fun _ _ hx => funext fun q => Quotient.inductionOn q fun y =>
      (orbitEDist_congr h hx ((orbit h).iseqv.refl y)).symm)

theorem quotientEDist_project (h : Hyperelliptic X) (x y : X.val.carrier) :
    quotientEDist h (project h x) (project h y) =
      min (intrinsicEDist X.val x y) (intrinsicEDist X.val x (h.ι y)) :=
  rfl

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBasic
