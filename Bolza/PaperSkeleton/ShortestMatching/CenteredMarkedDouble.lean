/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.ShortestMatching.MarkedFoldCosts
import Bolza.PaperSkeleton.ShortestMatching.MarkedIntegerTwists
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSphereTransport
import Batteries.Tactic.OpenPrivate

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ShortestMatching.CenteredMarkedDouble

open Set Model Theta
open BersDraft.HyperellipticQuotientBasic
open BersDraft.HyperellipticQuotientThetaSwapModel (thetaHyperelliptic)
open ThetaFamily.CuffCircle (period period_eq)
open ThetaFamily.DoubleDecomposition.CuffCurve (closedDoubleCuff)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open ThetaFamily.Symmetry.ClosedDoubleFamily (closedDoubleFamily)
open HyperbolicPants.Gluing (cuffIndex)
open private exists_space_of_conj from Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSphereTransport

/-- Center the real twist while preserving both the labelled native cuffs
and their folded images. Use the same signed half-twists as the seam costs. -/
theorem exists_centered_marked_double (l : Lengths) (t : Triple) :
    ∃ r : Triple,
      (∀ i, ((2 * r i : ℝ) : AddCircle (period (thetaHexagon l) i)) =
        (t i : AddCircle (period (thetaHexagon l) i))) ∧
      (∀ i, |r i| ≤ (thetaHexagon l).length (cuffIndex i) / 2) ∧
      let u : Triple := fun i => 2 * r i
      ∃ (E : @IsometryEquiv (closedDoubleFamily l t).val.carrier
        (closedDoubleFamily l u).val.carrier
        (intrinsicPseudoMetric (closedDoubleFamily l t).val)
        (intrinsicPseudoMetric (closedDoubleFamily l u).val))
        (Q : Space (thetaHyperelliptic l t) ≃ₜ Space (thetaHyperelliptic l u)),
        (∀ x, E ((thetaHyperelliptic l t).ι x) = (thetaHyperelliptic l u).ι (E x)) ∧
        (∀ x, Q (project (thetaHyperelliptic l t) x) = project (thetaHyperelliptic l u) (E x)) ∧
        ∀ i, Q '' (project (thetaHyperelliptic l t) '' range (closedDoubleCuff l t i).path) =
          project (thetaHyperelliptic l u) '' range (closedDoubleCuff l u i).path := by
  obtain ⟨r, hperiod, hcenter⟩ := MarkedFoldCosts.exists_signed_half_twists l t
  refine ⟨r, hperiod, hcenter, ?_⟩
  let u : Triple := fun i => 2 * r i
  have hmul (i : Fin 3) : ∃ n : ℤ, t i - u i = (n : ℝ) * l.val i := by
    have hz : ((t i - u i : ℝ) : AddCircle (l.val i)) = 0 := by
      rw [AddCircle.coe_sub]
      apply sub_eq_zero.mpr
      have he := hperiod i
      have hlength : period (thetaHexagon l) i = l.val i := period_eq l.val l.property i
      rw [hlength] at he
      exact he.symm
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (l.val i)).mp hz
    refine ⟨n, ?_⟩
    rw [zsmul_eq_mul] at hn
    linarith only [hn]
  choose n hn using hmul
  have hu : (fun i => t i - (n i : ℝ) * l.val i) = u := by
    funext i
    linarith only [hn i]
  have hMarked := MarkedIntegerTwists.exists_integer_twist_marked l t n
  dsimp only at hMarked
  rw [hu] at hMarked
  obtain ⟨E, hConj, hCuff⟩ := hMarked
  let e : (closedDoubleFamily l t).val.carrier ≃ₜ (closedDoubleFamily l u).val.carrier :=
    @IsometryEquiv.toHomeomorph _ _
      (intrinsicPseudoMetric (closedDoubleFamily l t).val)
      (intrinsicPseudoMetric (closedDoubleFamily l u).val) E
  obtain ⟨Q, hQ⟩ := exists_space_of_conj (thetaHyperelliptic l t) (thetaHyperelliptic l u) e hConj
  refine ⟨E, Q, hConj, hQ, fun i => ?_⟩
  have hmap : (fun x => Q (project (thetaHyperelliptic l t) x)) =
      (fun x => project (thetaHyperelliptic l u) (e x)) := funext hQ
  change Q '' (project (thetaHyperelliptic l t) '' range (closedDoubleCuff l t i).path) = _
  rw [image_image, hmap, ← image_image]
  exact congrArg (image (project (thetaHyperelliptic l u))) (hCuff i)

end Bolza.PaperSkeleton.ShortestMatching.CenteredMarkedDouble

#print axioms Bolza.PaperSkeleton.ShortestMatching.CenteredMarkedDouble.exists_centered_marked_double
