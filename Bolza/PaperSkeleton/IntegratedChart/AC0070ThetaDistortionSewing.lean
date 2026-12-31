/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionLength
import Bolza.PaperSkeleton.IntegratedChart.ReferenceTwistCalibration
import Bolza.PaperSkeleton.IntegratedChart.TwistHalfBand
import Bolza.PaperSkeleton.IntegratedChart.TwistPantsSewing
import Bolza.ThetaFamily.Dumbbell.DistortionClosedBandExtension
import Bolza.PaperSkeleton.IsometricLift
import Bolza.PaperSkeleton.ThetaChart.MarkingReplacement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The half-collar shears sew with the physical twist arclength
and lift before the length map on the same intermediate cover. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionSewing

open Set
open PaperSkeleton.Theta (Point twist)
open PaperSkeleton.WPLeaf (bolzaLength bolzaRatio)
open HyperbolicPants.Gluing (Pants)
open ThetaFamily.CuffCircle (period cuffParam)
open ThetaFamily.Double (Double incl)
open ThetaFamily.OrbitSurface.ClosedDouble
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open ThetaFamily.Dumbbell.DistortionClosedBandExtension
open PaperSkeleton.IsometricLift (exists_liftHomeomorph)
open ThetaChart.MarkingReplacement (Fibres)
open AC0070ThetaDistortionLength (intermediate)
open ThinPartEdgePrimitive (phase)
open scoped UpperHalfPlane unitInterval

/-- The half-twist in boundary-oriented arclength on each cut pant. -/
def halfTwist (p : Point) (i : Fin 3) : ℝ :=
  bolzaLength * (p.ratios i - bolzaRatio) / 2

theorem twist_add_twice_halfTwist (p : Point) :
    (fun i => twist BolzaFN.point i + 2 * halfTwist p i) = twist (intermediate p) := by
  funext i
  change bolzaLength * bolzaRatio + 2 * (bolzaLength * (p.ratios i - bolzaRatio) / 2) =
    bolzaLength * p.ratios i
  ring

private theorem three_shears_on {X : Type*} [TopologicalSpace X]
    (F : Fin 3 → X ≃ₜ X) (i : Fin 3) (x : X)
    (before : ∀ j, j ≠ i → F j x = x)
    (after : ∀ j, j ≠ i → F j (F i x) = F i x) :
    ((F 0).trans ((F 1).trans (F 2))) x = F i x := by
  simp only [Homeomorph.trans_apply]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide +kernel
  rcases hi with rfl | rfl | rfl
  · rw [after 1 (by decide +kernel), after 2 (by decide +kernel)]
  · rw [before 0 (by decide +kernel), after 2 (by decide +kernel)]
  · rw [before 0 (by decide +kernel), before 1 (by decide +kernel)]

/-- Paste the three closed reference half-band shears in the reference
pants. The embeddings have actual cuff arclength at radius zero and
their relative frontier has radius 9/16. -/
theorem exists_pants_twist (p : Point)
    {C : Fin 3 → Set (Pants (thetaHexagon BolzaFN.lengths))}
    (hC : ∀ i, IsClosed (C i))
    (disj : Pairwise fun i j => Disjoint (C i) (C j))
    (E : ∀ i, (AddCircle (period (thetaHexagon BolzaFN.lengths) i) × unitInterval) ≃ₜ C i)
    (hEdge : ∀ i u, (E i u).val ∈ frontier (C i) → u.2 = 1)
    (hCuff : ∀ i s, (E i (s, 0)).val = cuffParam (thetaHexagon BolzaFN.lengths) i s) :
    ∃ P : Pants (thetaHexagon BolzaFN.lengths) ≃ₜ Pants (thetaHexagon BolzaFN.lengths),
      (∀ i (u : AddCircle (period (thetaHexagon BolzaFN.lengths) i) × unitInterval),
        P (E i u).val = (E i (TwistHalfBand.shear _ (9 / 16) (halfTwist p i) u)).val) ∧
      (∀ x, (∀ i, x ∉ C i) → P x = x) ∧
      (∀ i s, P (cuffParam (thetaHexagon BolzaFN.lengths) i s) =
        cuffParam (thetaHexagon BolzaFN.lengths) i (s + (halfTwist p i : AddCircle (period (thetaHexagon BolzaFN.lengths) i)))) := by
  let V (i : Fin 3) := TwistHalfBand.shear (period (thetaHexagon BolzaFN.lengths) i)
    (9 / 16) (halfTwist p i)
  let W (i : Fin 3) : C i ≃ₜ C i := (E i).symm.trans ((V i).trans (E i))
  have hPhase : phase (9 / 16) ≠ 0 :=
    ((by norm_num : (0 : ℝ) < 0.5348).trans ReferenceTwistCalibration.phase_lower).ne'
  have hFix (i : Fin 3) (x : C i) (hx : x.val ∈ frontier (C i)) : W i x = x := by
    let u := (E i).symm x
    have hu : E i u = x := (E i).apply_symm_apply x
    have huEdge : u.2 = 1 := hEdge i u (by rwa [hu])
    have he : u = (u.1, 1) := Prod.ext rfl huEdge
    have hv : V i u = u := by
      rw [he]
      exact TwistHalfBand.shear_boundary _ _ _ hPhase _
    change E i (V i u) = x
    rw [hv, hu]
  let F (i : Fin 3) := extendByIdentity (hC i) (W i) (hFix i)
  have hOn (i : Fin 3) (u : AddCircle (period (thetaHexagon BolzaFN.lengths) i) × unitInterval) :
      F i (E i u).val = (E i (V i u)).val := by
    dsimp only [F]
    rw [extendByIdentity_mem _ _ _ (E i u).property]
    change (E i (V i ((E i).symm (E i u)))).val = _
    rw [(E i).symm_apply_apply]
  have hOff (i : Fin 3) (x : Pants (thetaHexagon BolzaFN.lengths)) (hx : x ∉ C i) :
      F i x = x := extendByIdentity_notMem _ _ _ hx
  let P := (F 0).trans ((F 1).trans (F 2))
  have hOne (i : Fin 3) (u : AddCircle (period (thetaHexagon BolzaFN.lengths) i) × unitInterval) :
      P (E i u).val = (E i (V i u)).val := by
    change ((F 0).trans ((F 1).trans (F 2))) (E i u).val = _
    rw [three_shears_on F i (E i u).val]
    · exact hOn i u
    · intro j hj
      exact hOff j _ (fun hz => Set.disjoint_left.mp (disj hj) hz (E i u).property)
    · intro j hj
      rw [hOn i u]
      exact hOff j _ (fun hz => Set.disjoint_left.mp (disj hj) hz (E i (V i u)).property)
  refine ⟨P, hOne, ?_, ?_⟩
  · intro x hx
    change F 2 (F 1 (F 0 x)) = x
    rw [hOff 0 x (hx 0), hOff 1 x (hx 1), hOff 2 x (hx 2)]
  · intro i s
    calc
      _ = P (E i (s, 0)).val := congrArg P (hCuff i s).symm
      _ = (E i (V i (s, 0))).val := hOne i (s, 0)
      _ = _ := by
        dsimp only [V]
        rw [TwistHalfBand.shear_cuff, hCuff]

/-- Sew the two copies with the same boundary-oriented shear and choose
its upper-half-plane lift over the intermediate closed double. -/
theorem exists_sewn_twist_lift (p : Point) (P : Pants (thetaHexagon BolzaFN.lengths) ≃ₜ
    Pants (thetaHexagon BolzaFN.lengths))
    (hCuff : ∀ i (s : AddCircle (period (thetaHexagon BolzaFN.lengths) i)),
      P (cuffParam (thetaHexagon BolzaFN.lengths) i s) =
        cuffParam (thetaHexagon BolzaFN.lengths) i (s + (halfTwist p i : AddCircle (period (thetaHexagon BolzaFN.lengths) i)))) :
    let K := thetaHexagon BolzaFN.lengths
    let t := twist BolzaFN.point
    let u := twist (intermediate p)
    let X := closedDoubleSurface BolzaFN.lengths t
    let Y := closedDoubleSurface BolzaFN.lengths u
    ∃ (F : Double K t ≃ₜ Double K u) (T : ℍ ≃ₜ ℍ),
      (∀ b x, F (incl K t b x) = incl K u b (P x)) ∧
      ∀ z, Y.projection (T z) =
        (closedDoubleHomeomorph BolzaFN.lengths u).symm
          (F (closedDoubleHomeomorph BolzaFN.lengths t (X.projection z))) := by
  dsimp only
  have h := TwistPants.exists_sewn_twist P (twist BolzaFN.point) (halfTwist p) hCuff
  dsimp only at h
  rw [twist_add_twice_halfTwist p] at h
  obtain ⟨F, hF⟩ := h
  let t := twist BolzaFN.point
  let u := twist (intermediate p)
  let X := closedDoubleSurface BolzaFN.lengths t
  let Y := closedDoubleSurface BolzaFN.lengths u
  let M := ((closedDoubleHomeomorph BolzaFN.lengths t).trans F).trans
    (closedDoubleHomeomorph BolzaFN.lengths u).symm
  obtain ⟨a, ha⟩ := PaperSkeleton.Model.projection_surjective Y (M (X.projection UpperHalfPlane.I))
  obtain ⟨T, _, hT, _⟩ := exists_liftHomeomorph X Y M UpperHalfPlane.I a ha.symm
  exact ⟨F, T, hF, hT⟩

/-- Use exactly the same intermediate projection for both lift
equalities. This yields the fibers of their composite lift. -/
theorem composition_fibres {X Y Z : PaperSkeleton.Model.Surface}
    {T L : ℍ ≃ₜ ℍ} (F : X.carrier ≃ₜ Y.carrier) (G : Y.carrier ≃ₜ Z.carrier)
    (hT : ∀ z, Y.projection (T z) = F (X.projection z))
    (hL : ∀ z, Z.projection (L z) = G (Y.projection z)) :
    Fibres X Z (T.trans L) := by
  intro z w
  change Z.projection (L (T z)) = Z.projection (L (T w)) ↔ X.projection z = X.projection w
  simp only [hL, hT, G.injective.eq_iff, F.injective.eq_iff]

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionSewing
