/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.Hyperelliptic
public import Bolza.ThetaFamily.Symmetry.ClosedDoubleFamily
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaSwapMetric
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaSwapCount
import Bolza.PaperSkeleton.BersDraft.HyperellipticCuffsTransport
import Bolza.PaperSkeleton.BersDraft.HyperellipticHalfTurn
import Bolza.ThetaFamily.OrbitSurface.DoubleIntrinsic
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaSwapModel

open scoped ENNReal NNReal
open Set Model Theta Hyperelliptic
open ThetaFamily.Double ThetaFamily.DoubleSwap
open ThetaFamily.OrbitSurface.ClosedDouble ThetaFamily.OrbitSurface.ConcreteAtlas
open ThetaFamily.OrbitSurface.DoubleIntrinsic ThetaFamily.Symmetry.ClosedDoubleFamily
open ThetaFamily.AtlasMetric.ChainDistance (chainDist)
open HyperellipticQuotientThetaSwapMetric HyperellipticQuotientThetaSwapCount
open HyperellipticQuotientThetaSwapCuffs
open HyperellipticHalfTurn HyperellipticCuffsTransport

variable (l : Lengths) (t : Triple)

/-- The sewn copy exchange transported to the actual closed surface. -/
@[no_expose] def thetaSwap :
    (closedDoubleSurface l t).carrier ≃ₜ (closedDoubleSurface l t).carrier :=
  (closedDoubleHomeomorph l t).trans
    ((swap (thetaHexagon l) t).trans (closedDoubleHomeomorph l t).symm)

theorem thetaSwap_conj (p : (closedDoubleSurface l t).carrier) :
    closedDoubleHomeomorph l t (thetaSwap l t p) =
      swap (thetaHexagon l) t (closedDoubleHomeomorph l t p) :=
  (closedDoubleHomeomorph l t).apply_symm_apply _

theorem thetaSwap_invol (p : (closedDoubleSurface l t).carrier) :
    thetaSwap l t (thetaSwap l t p) = p := by
  apply (closedDoubleHomeomorph l t).injective
  rw [thetaSwap_conj, thetaSwap_conj, swap_invol]

/-- The metric comparison for the actual closed surface identifies its
isometric copy exchange with the chartwise construction. -/
theorem thetaSwap_isometry :
    @Isometry _ _ (intrinsicPseudoMetric (closedDoubleSurface l t))
      (intrinsicPseudoMetric (closedDoubleSurface l t)) (thetaSwap l t) := by
  intro p q
  rw [closedDouble_intrinsic_eq l t (thetaSwap l t p) (thetaSwap l t q),
    closedDouble_intrinsic_eq l t p q, thetaSwap_conj, thetaSwap_conj, swap_chainDist]

private theorem thetaSwap_fixed_card : {p | thetaSwap l t p = p}.ncard = 6 := by
  let e := (closedDoubleHomeomorph l t).toEquiv
  have he : e '' (univ : Set (closedDoubleSurface l t).carrier) = univ := by
    rw [image_univ, e.surjective.range_eq]
  have hc := ncard_fixed_of_conj e (thetaSwap l t) (swap (thetaHexagon l) t) univ univ he
    (thetaSwap_conj l t)
  simp only [mem_univ, true_and] at hc
  exact hc.trans (swap_fixed_card (thetaHexagon l) t)

private theorem thetaSwap_halfTurn (p : (closedDoubleSurface l t).carrier)
    (hp : thetaSwap l t p = p) : ∃ r : ℝ≥0, 0 < r ∧ ∀ x,
      intrinsicEDist (closedDoubleSurface l t) p x < (r : ℝ≥0∞) →
      intrinsicEDist (closedDoubleSurface l t) x (thetaSwap l t x) =
        2 * intrinsicEDist (closedDoubleSurface l t) p x := by
  let H := thetaHexagon l
  let e := closedDoubleHomeomorph l t
  have hfix : swap H t (e p) = e p :=
    (thetaSwap_conj l t p).symm.trans (congrArg e hp)
  have hfinite : {x | swap H t x = x}.Finite :=
    finite_of_ncard_ne_zero (by rw [swap_fixed_card]; norm_num)
  obtain ⟨r, hr, hlocal⟩ := chain_halfTurn (pieceAtlas H t) (swap_chainDist H t)
    (swap_invol H t) hfinite hfix
  let δ : ℝ≥0 := ⟨r, hr.le⟩
  refine ⟨δ, hr, fun x hx => ?_⟩
  have hδ : (δ : ℝ≥0∞) = ENNReal.ofReal r := by
    change (δ : ℝ≥0∞) = ENNReal.ofReal (δ : ℝ)
    rw [ENNReal.ofReal_coe_nnreal]
  have hd (u v : (closedDoubleSurface l t).carrier) :
      intrinsicEDist (closedDoubleSurface l t) u v =
        ENNReal.ofReal (chainDist (pieceAtlas H t) (e u) (e v)) :=
    closedDouble_intrinsic_eq l t u v
  rw [hd p x, hδ] at hx
  have hlt := (ENNReal.ofReal_lt_ofReal_iff hr).mp hx
  have he : e (thetaSwap l t x) = swap H t (e x) := thetaSwap_conj l t x
  rw [hd x (thetaSwap l t x), hd p x, he, hlocal (e x) hlt,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]

/-- The isometric copy exchange is the hyperelliptic involution of the
checked closed theta model. -/
@[no_expose] def thetaHyperelliptic : Hyperelliptic (closedDoubleFamily l t) :=
  ⟨(thetaSwap l t).toEquiv, thetaSwap_isometry l t, thetaSwap_invol l t,
    thetaSwap_fixed_card l t, thetaSwap_halfTurn l t⟩

theorem thetaHyperelliptic_apply (p : (closedDoubleSurface l t).carrier) :
    (thetaHyperelliptic l t).ι p = thetaSwap l t p := by
  unfold thetaHyperelliptic
  rfl

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaSwapModel
