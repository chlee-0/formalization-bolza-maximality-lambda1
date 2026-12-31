/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.BolzaTriangleGeometryInvariant
public import Bolza.R2CCyclicCoverIdentification
import Mathlib.Tactic.NormNum

/-!
Each of the 24 ordinary points of the spherical invariant has two distinct
preimages under the actual hyperelliptic branch projection.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.BolzaTriangleGeometryInvariantDegree

open Topology GluedCurve
open Bolza.BranchProjection (branch branch_first branch_even affineX_surjective)
open Bolza.GlobalReciprocal (hyperelliptic)
open Bolza.SpectralTrace.BolzaTriangleGeometryInvariant
open Bolza.SpectralTrace.BolzaTriangleGeometryInvariantRoots
open Bolza.ThinPartOctahedralRamification (D)

theorem sphereInvariant_fiber_iff (t z : ℂ) :
    sphereInvariant (z : OnePoint ℂ) = (t : OnePoint ℂ) ↔ (fiberPolynomial t).IsRoot z := by
  rw [root_iff_face]
  by_cases hD : D z = 0
  · rw [sphereInvariant_at_pole hD]
    simp [hD, OnePoint.infty_ne_coe]
  · rw [sphereInvariant_at_finite hD, OnePoint.coe_eq_coe]
    simp [hD]

/-- A literal fiber of the actual branch map is one hyperelliptic orbit. -/
theorem branch_eq_iff_orbit (p q : Space) :
    branch p = branch q ↔ q = p ∨ q = hyperelliptic p := by
  rw [← HyperellipticQuotient.projection_eq p q]
  change BranchProjection.quotientHomeomorph (HyperellipticQuotient.projection p) =
      BranchProjection.quotientHomeomorph (HyperellipticQuotient.projection q) ↔ _
  exact BranchProjection.quotientHomeomorph.injective.eq_iff

def pointOver (z : ℂ) : Space :=
  inclusion false (Classical.choose (affineX_surjective z))

private theorem branch_pointOver (z : ℂ) : branch (pointOver z) = (z : OnePoint ℂ) :=
  (branch_first _).trans (congrArg (fun w : ℂ => (w : OnePoint ℂ))
    (Classical.choose_spec (affineX_surjective z)))

private theorem hyperelliptic_pointOver_ne {z : ℂ} (hz : z ≠ 0) (h4 : z ^ 4 ≠ 1) :
    hyperelliptic (pointOver z) ≠ pointOver z := by
  intro h
  let a := Classical.choose (affineX_surjective z)
  have ha : a.val.1 = z := Classical.choose_spec (affineX_surjective z)
  have hy := (HyperellipticQuotient.fixed_in_copy false a).mp h
  have hsq := R2CCyclicCoverIdentification.affine_square a
  rw [hy, ha, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hsq
  exact mul_ne_zero hz (sub_ne_zero.mpr h4) hsq.symm

abbrev CurveFiber (t : ℂ) := {p : Space // curveInvariant p = (t : OnePoint ℂ)}

def selectPoint (z : ℂ) (b : Bool) : Space :=
  if b then hyperelliptic (pointOver z) else pointOver z

theorem selectPoint_branch (z : ℂ) (b : Bool) :
    branch (selectPoint z b) = (z : OnePoint ℂ) := by
  cases b <;> simp [selectPoint, branch_pointOver, branch_even]

def selectInFiber (t : ℂ) (p : SphereFiber t × Bool) : CurveFiber t :=
  ⟨selectPoint p.1.val p.2, by
    change sphereInvariant (branch (selectPoint p.1.val p.2)) = _
    rw [selectPoint_branch]
    exact (sphereInvariant_fiber_iff t p.1.val).mpr p.1.property⟩

private theorem selectPoint_injective {z : ℂ} (hz : z ≠ 0) (h4 : z ^ 4 ≠ 1) :
    Function.Injective (selectPoint z) := by
  intro b c he
  have hn := hyperelliptic_pointOver_ne hz h4
  cases b <;> cases c
  · rfl
  · exact (hn he.symm).elim
  · exact (hn he).elim
  · rfl

theorem selectInFiber_injective (t : ℂ) : Function.Injective (selectInFiber t) := by
  rintro ⟨z, b⟩ ⟨w, c⟩ he
  have hval : selectPoint z.val b = selectPoint w.val c := congrArg Subtype.val he
  have hbranch := congrArg branch hval
  rw [selectPoint_branch, selectPoint_branch, OnePoint.coe_eq_coe] at hbranch
  have hw : z = w := Subtype.ext hbranch
  subst w
  obtain ⟨hz, h4⟩ := root_not_branch z.property
  exact Prod.ext rfl (selectPoint_injective hz h4 hval)

theorem selectInFiber_surjective (t : ℂ) : Function.Surjective (selectInFiber t) := by
  rintro ⟨p, hp⟩
  rcases point_cases p with ⟨a, rfl⟩ | rfl
  · have h := (curveInvariant_finite a).symm.trans hp
    let z : SphereFiber t := ⟨a.val.1, (sphereInvariant_fiber_iff t a.val.1).mp h⟩
    have hb : branch (pointOver z.val) = branch (inclusion false a) :=
      (branch_pointOver z.val).trans (branch_first a).symm
    rcases (branch_eq_iff_orbit _ _).mp hb with h | h
    · exact ⟨⟨z, false⟩, Subtype.ext h.symm⟩
    · exact ⟨⟨z, true⟩, Subtype.ext h.symm⟩
  · exact (OnePoint.infty_ne_coe t (curveInvariant_infty.symm.trans hp)).elim

/-- The two sheets above each ordinary spherical preimage are exact. -/
def curveFiberEquiv (t : ℂ) : CurveFiber t ≃ SphereFiber t × Bool :=
  (Equiv.ofBijective (selectInFiber t)
    ⟨selectInFiber_injective t, selectInFiber_surjective t⟩).symm

/-- The actual composed invariant has 48 points over every ordinary value. -/
theorem curveInvariant_ordinary_degree (t : ℂ) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    Nat.card (CurveFiber t) = 48 := by
  rw [Nat.card_congr (curveFiberEquiv t), Nat.card_prod, sphereFiber_card t h0 h1]
  norm_num [Nat.card_eq_fintype_card]

end Bolza.SpectralTrace.BolzaTriangleGeometryInvariantDegree
