/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.ShortestMatching.MarkedIntegerTwists
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSphereTransport
import Bolza.ThetaFamily.Symmetry.SignedDouble
import Bolza.ThetaFamily.Symmetry.SignedCharts
import Batteries.Tactic.OpenPrivate

/-! Simultaneous cuff reversal transports the actual labels and both
marking squares. It gives the mirror of the first-hexagon separator. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.PaperSkeleton.ShortestMatching.AC0070PhysicalChordMirror

open Set Model Theta
open scoped UpperHalfPlane
open BersDraft.HyperellipticQuotientBasic
open BersDraft.HyperellipticQuotientThetaSwapModel
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open ThetaFamily.CuffCircle ThetaFamily.Double ThetaFamily.DoubleSwap
open ThetaFamily.DoubleAtlasBall (pieceInclusion)
open ThetaFamily.DoubleDecomposition.CuffCurve (closedDoubleCuff closedDoubleCuff_range)
open ThetaFamily.DoubleDecomposition.SewnSides (sewnCuff)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open ThetaFamily.OrbitSurface.ClosedDouble
open ThetaFamily.OrbitSurface.DoubleIntrinsic
open ThetaFamily.Symmetry.ClosedDoubleFamily (closedDoubleFamily)
open ThetaFamily.Symmetry.DoubleDescent (descend descend_incl)
open ThetaFamily.Symmetry.PantsCongruence (seamReflection seamReflection_incl sheet)
open ThetaFamily.Symmetry.SignedFolds (respects_folds symm_respects_folds)
open ThetaFamily.Symmetry.SignedCharts (locallyChartIsometric_of_pieces)
open ThetaFamily.Symmetry.MarkedArclength (map_cuffParam_coe footOffset cuffSign)
open ThetaFamily.Symmetry.ChainTransfer (chainDist_eq)
open private exists_space_of_conj from Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSphereTransport

/-- Interchanging the two hexagons reverses the oriented arclength
coordinate on each labelled cuff and keeps its origin. -/
theorem reflect_cuffParam (H : RightAngledHexagon) (j : Fin 3)
    (s : AddCircle (period H j)) :
    seamReflection H (cuffParam H j s) = cuffParam H j (-s) := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective s
  have h := map_cuffParam_coe (H := H) (K := H) j j false true
    (IsometryEquiv.refl (Piece H)) (seamReflection H)
    (fun b p => seamReflection_incl H b p) (fun _ => rfl) rfl r
  simpa only [footOffset, cuffSign, Bool.false_eq_true, if_false, zero_add, neg_one_mul,
    AddCircle.coe_neg] using h

private theorem reflected_pants_folds (H : RightAngledHexagon) (t : Triple) :
    let u : Triple := fun i => -t i
    let e := (seamReflection H).toHomeomorph
    (∀ i s, incl H u false (e (cuffParam H i s)) = incl H u true (e (paired H t i s))) ∧
    (∀ i s, incl H t false (e.symm (cuffParam H i s)) = incl H t true (e.symm (paired H u i s))) := by
  let e := (seamReflection H).toHomeomorph
  have hm (j : Fin 3) (r : ℝ) :
      e (cuffParam H ((Equiv.refl (Fin 3)) j) (r : AddCircle (period H ((Equiv.refl (Fin 3)) j)))) =
        cuffParam H j ((0 + (-1 : ℝ) * r : ℝ) : AddCircle (period H j)) := by
    change seamReflection H (cuffParam H j (r : AddCircle (period H j))) = _
    rw [reflect_cuffParam, zero_add, neg_one_mul, AddCircle.coe_neg]
  have ha (j : Fin 3) : (0 : ℝ) = 0 ∨ (0 : ℝ) = period H j / 2 := Or.inl rfl
  have ht : (fun j => (-1 : ℝ) * t ((Equiv.refl (Fin 3)) j)) = fun j => -t j :=
    funext fun j => neg_one_mul (t j)
  have hf := respects_folds e (Equiv.refl (Fin 3)) t (-1) (fun _ => 0) ha hm
  have hg := symm_respects_folds e (Equiv.refl (Fin 3)) t (-1) (fun _ => 0)
    (by norm_num) ha hm
  rw [ht] at hf hg
  exact ⟨hf, hg⟩

/-- Reflect the twist representatives while preserving the outer copy
exchange and the quotient image of each labelled cuff. -/
theorem exists_reflected_marked_double (l : Lengths) (t : Triple) :
    let u : Triple := fun i => -t i
    ∃ (E : @IsometryEquiv (closedDoubleFamily l t).val.carrier
      (closedDoubleFamily l u).val.carrier
      (intrinsicPseudoMetric (closedDoubleFamily l t).val)
      (intrinsicPseudoMetric (closedDoubleFamily l u).val))
      (Q : Space (thetaHyperelliptic l t) ≃ₜ Space (thetaHyperelliptic l u)),
      (∀ x, E ((thetaHyperelliptic l t).ι x) = (thetaHyperelliptic l u).ι (E x)) ∧
      (∀ x, Q (project (thetaHyperelliptic l t) x) = project (thetaHyperelliptic l u) (E x)) ∧
      ∀ i, Q '' (project (thetaHyperelliptic l t) '' range (closedDoubleCuff l t i).path) =
        project (thetaHyperelliptic l u) '' range (closedDoubleCuff l u i).path := by
  let H := thetaHexagon l
  let u : Triple := fun i => -t i
  let R := (seamReflection H).toHomeomorph
  obtain ⟨hf, hg⟩ := reflected_pants_folds H t
  let F : Double H t ≃ₜ Double H u := descend R hf hg
  have hF (b : Bool) (p : Pants H) : F (incl H t b p) = incl H u b (R p) :=
    descend_incl R hf hg b p
  have hpieces (b c : Bool) (p : Piece H) :
      F (incl H t b (pieceInclusion H c p)) =
        incl H u b (pieceInclusion H (sheet true c) ((IsometryEquiv.refl (Piece H)) p)) := by
    rw [hF]
    exact congrArg (incl H u b) (seamReflection_incl H c p)
  have hmetric := locallyChartIsometric_of_pieces F true (IsometryEquiv.refl ℍ)
    (IsometryEquiv.refl (Piece H)) (fun _ => rfl) hpieces
  let A := closedDoubleHomeomorph l t
  let B := closedDoubleHomeomorph l u
  let e := A.trans (F.trans B.symm)
  have hB (x : (closedDoubleSurface l t).carrier) : B (e x) = F (A x) := B.apply_symm_apply _
  let E := @IsometryEquiv.mk _ _ (intrinsicPseudoMetric (closedDoubleSurface l t))
    (intrinsicPseudoMetric (closedDoubleSurface l u)) e.toEquiv (fun x y => by
      change @edist _ (intrinsicPseudoMetric (closedDoubleSurface l u)).toEDist (e x) (e y) =
        @edist _ (intrinsicPseudoMetric (closedDoubleSurface l t)).toEDist x y
      rw [closedDouble_intrinsic_eq l u, closedDouble_intrinsic_eq l t, hB, hB,
        chainDist_eq F hmetric])
  have hConj (x : (closedDoubleFamily l t).val.carrier) :
      e ((thetaHyperelliptic l t).ι x) = (thetaHyperelliptic l u).ι (e x) := by
    change e (thetaSwap l t x) = thetaSwap l u (e x)
    apply B.injective
    rw [hB, thetaSwap_conj l t x, thetaSwap_conj l u (e x), hB x]
    obtain ⟨⟨b, p⟩, hp⟩ := (proj_quotient H t).surjective (A x)
    rw [← hp]
    change F (swap H t (incl H t b p)) = swap H u (F (incl H t b p))
    rw [swap_incl, hF, hF, swap_incl]
  obtain ⟨Q, hQ⟩ := exists_space_of_conj (thetaHyperelliptic l t) (thetaHyperelliptic l u) e hConj
  refine ⟨E, Q, hConj, hQ, fun i => ?_⟩
  have hsewn : F '' sewnCuff H t i = sewnCuff H u i := by
    change F '' range (incl H t false ∘ cuffParam H i) = range (incl H u false ∘ cuffParam H i)
    rw [← range_comp]
    have hr (s : AddCircle (period H i)) :
        (F ∘ incl H t false ∘ cuffParam H i) s = (incl H u false ∘ cuffParam H i) (-s) := by
      change F (incl H t false (cuffParam H i s)) = incl H u false (cuffParam H i (-s))
      rw [hF]
      exact congrArg (incl H u false) (reflect_cuffParam H i s)
    rw [show F ∘ incl H t false ∘ cuffParam H i =
      (incl H u false ∘ cuffParam H i) ∘ Neg.neg from funext hr]
    exact (show Function.Surjective (Neg.neg : AddCircle (period H i) → AddCircle (period H i))
      from fun s => ⟨-s, neg_neg s⟩).range_comp _
  have hcuff : e '' range (closedDoubleCuff l t i).path = range (closedDoubleCuff l u i).path := by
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
  change Q '' (project (thetaHyperelliptic l t) '' range (closedDoubleCuff l t i).path) =
    project (thetaHyperelliptic l u) '' range (closedDoubleCuff l u i).path
  calc
    Q '' (project (thetaHyperelliptic l t) '' range (closedDoubleCuff l t i).path) =
        (Q ∘ project (thetaHyperelliptic l t)) '' range (closedDoubleCuff l t i).path :=
      image_image _ _ _
    _ = (project (thetaHyperelliptic l u) ∘ e) '' range (closedDoubleCuff l t i).path :=
      congrArg (fun f => f '' range (closedDoubleCuff l t i).path) (funext hQ)
    _ = project (thetaHyperelliptic l u) '' (e '' range (closedDoubleCuff l t i).path) :=
      (image_image (project (thetaHyperelliptic l u)) (⇑e) _).symm
    _ = _ := congrArg (image (project (thetaHyperelliptic l u))) hcuff

end Bolza.PaperSkeleton.ShortestMatching.AC0070PhysicalChordMirror
