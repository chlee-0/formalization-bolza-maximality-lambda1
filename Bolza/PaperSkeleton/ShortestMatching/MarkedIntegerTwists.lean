/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaSwapModel
import Bolza.ThetaFamily.DoubleDecomposition.CuffCurve
import Bolza.ThetaFamily.Symmetry.IntegerTwists

/-! The integral period reduction of an ordered marked double preserves
the copy exchange and each labelled physical cuff. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ShortestMatching.MarkedIntegerTwists

open Set Model Theta
open BersDraft.HyperellipticQuotientThetaSwapModel
open ThetaFamily.CuffCircle ThetaFamily.Double ThetaFamily.DoubleSwap
open ThetaFamily.DoubleDecomposition.CuffCurve (closedDoubleCuff closedDoubleCuff_range)
open ThetaFamily.DoubleDecomposition.SewnSides (sewnCuff)
open ThetaFamily.OrbitSurface.ClosedDouble
open ThetaFamily.OrbitSurface.ConcreteAtlas
open ThetaFamily.OrbitSurface.DoubleIntrinsic
open ThetaFamily.Symmetry.ChainTransfer (chainDist_eq)
open ThetaFamily.Symmetry.ClosedDoubleFamily (closedDoubleFamily)
open ThetaFamily.Symmetry.PeriodCharts (locallyChartIsometric_of_incl)
open ThetaFamily.Symmetry.PeriodHomeomorph

theorem exists_integer_twist_marked (l : Lengths) (t : Triple) (n : Fin 3 → ℤ) :
    let u : Triple := fun i => t i - (n i : ℝ) * l.val i
    ∃ E : @IsometryEquiv (closedDoubleFamily l t).val.carrier (closedDoubleFamily l u).val.carrier
      (intrinsicPseudoMetric (closedDoubleFamily l t).val)
      (intrinsicPseudoMetric (closedDoubleFamily l u).val),
      let e := @IsometryEquiv.toEquiv _ _ (intrinsicPseudoMetric (closedDoubleFamily l t).val)
        (intrinsicPseudoMetric (closedDoubleFamily l u).val) E
      (∀ x, e ((thetaHyperelliptic l t).ι x) = (thetaHyperelliptic l u).ι (e x)) ∧
        ∀ i, e '' range (closedDoubleCuff l t i).path = range (closedDoubleCuff l u i).path := by
  let u : Triple := fun i => t i - (n i : ℝ) * l.val i
  let H := thetaHexagon l
  have hp (i : Fin 3) : period H i = l.val i := period_eq l.val l.property i
  have hu : u = fun i => t i - (n i : ℝ) * period H i := by
    funext i
    change t i - (n i : ℝ) * l.val i = t i - (n i : ℝ) * period H i
    rw [hp]
  have h : ∀ i x, paired H t i x = paired H u i x := by
    rw [hu]
    exact paired_sub_period H t n
  let F := pairingHomeomorph h
  have hF := pairingHomeomorph_incl h
  have hmetric := locallyChartIsometric_of_incl F hF
  let A := closedDoubleHomeomorph l t
  let B := closedDoubleHomeomorph l u
  let e := A.trans (F.trans B.symm)
  have hB (x : (closedDoubleSurface l t).carrier) : B (e x) = F (A x) :=
    B.apply_symm_apply _
  let E := @IsometryEquiv.mk _ _ (intrinsicPseudoMetric (closedDoubleSurface l t))
    (intrinsicPseudoMetric (closedDoubleSurface l u)) e.toEquiv (fun x y => by
      change @edist _ (intrinsicPseudoMetric (closedDoubleSurface l u)).toEDist (e x) (e y) =
        @edist _ (intrinsicPseudoMetric (closedDoubleSurface l t)).toEDist x y
      rw [closedDouble_intrinsic_eq l u, closedDouble_intrinsic_eq l t, hB, hB]
      rw [chainDist_eq F hmetric])
  refine ⟨E, ?_, ?_⟩
  · intro x
    change (closedDoubleSurface l t).carrier at x
    change e (thetaSwap l t x) = thetaSwap l u (e x)
    apply B.injective
    have ht : A (thetaSwap l t x) = swap H t (A x) := thetaSwap_conj l t x
    have hTarget : B (thetaSwap l u (e x)) = swap H u (B (e x)) := thetaSwap_conj l u (e x)
    rw [hB (thetaSwap l t x), ht, hTarget, hB x]
    obtain ⟨⟨b, p⟩, hb⟩ := (proj_quotient H t).surjective (A x)
    rw [← hb]
    change F (swap H t (incl H t b p)) = swap H u (F (incl H t b p))
    rw [swap_incl, hF, hF, swap_incl]
  · intro i
    change e '' range (closedDoubleCuff l t i).path = range (closedDoubleCuff l u i).path
    have hsewn : F '' sewnCuff H t i = sewnCuff H u i := by
      rw [sewnCuff, sewnCuff, ← range_comp]
      exact congrArg range (funext fun r => hF false (cuffParam H i r))
    have hmem (x : (closedDoubleSurface l t).carrier) :
        x ∈ range (closedDoubleCuff l t i).path ↔ e x ∈ range (closedDoubleCuff l u i).path := by
      rw [closedDoubleCuff_range, closedDoubleCuff_range]
      change A x ∈ sewnCuff H t i ↔ B (e x) ∈ sewnCuff H u i
      rw [hB, ← hsewn]
      exact F.injective.mem_set_image.symm
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hmem x).mp hx
    · intro hy
      obtain ⟨x, rfl⟩ := e.surjective y
      exact ⟨x, (hmem x).mpr hy, rfl⟩

end Bolza.PaperSkeleton.ShortestMatching.MarkedIntegerTwists

#print axioms Bolza.PaperSkeleton.ShortestMatching.MarkedIntegerTwists.exists_integer_twist_marked
