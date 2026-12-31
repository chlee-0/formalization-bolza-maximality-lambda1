/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070TwistBankWalls
import Bolza.PaperSkeleton.IntegratedChart.AC0070TwistSheetMetric
import Bolza.PaperSkeleton.IntegratedChart.TwistWalls

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070TwistWallRegularity

open Set Filter Model Theta
open HyperbolicPants.Gluing (Pants Piece)
open MetricPants.ActualCutInputs (CutInputs)
open ThetaFamily.CuffCircle (period)
open ThetaFamily.Double (Double incl proj_quotient)
open ThetaFamily.Dumbbell.RealizeCutPants (CutPants)
open ThetaFamily.OrbitSurface.ClosedDouble (closedDoubleSurface closedDoubleHomeomorph)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon pieceCover)
open ThetaFamily.OrbitSurface.DoublePieces (pieceMap)
open WPNativeQuadraticPullback (upperExpression)
open ThinPartEdgePrimitive (phase)
open LengthTileDomain (motion)
open AC0070ThetaDistortionFixedCut (BankWidth)
open AC0070ThetaDistortionLength (intermediate)
open AC0070ThetaDistortionPantsBandCoordinates (openPantsBand)
open AC0070ThetaDistortionReferenceBands (band)
open AC0070ThetaDistortionSewing (halfTwist)
open AC0070TwistBankWalls (frame slope exists_projected_wall)
open AC0070TwistSheetMetric (local_dist_of_sheet)
open TwistWalls (locally_lipschitz_of_projected_walls)
open scoped UpperHalfPlane MatrixGroups Topology NNReal BigOperators

local notation "K" => thetaHexagon BolzaFN.lengths
local notation "w" => (9 / 16 : ℝ)
local notation "M" => closedDoubleSurface BolzaFN.lengths
local notation "e" => closedDoubleHomeomorph BolzaFN.lengths

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {b : Bool} {cut : CutInputs D b}

/-- The chosen twist lift satisfies the local Lipschitz clause of the
chart criterion at every point of the actual source cover. -/
theorem locally_lipschitz_of_sewn_twist (P : CutPants cut)
    (hL : ∀ j, l.val j = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (hw : ∀ i, BankWidth cut i) (p : Point) (a c : Bool × Bool → SL(2, ℝ)) :
    let t := twist BolzaFN.point
    let u := twist (intermediate p)
    let E (i : Fin 3) := band P hL m hm i (hw i)
    (∀ k (v : Piece K), (pieceCover K t).pr (motion a k v.val) = pieceMap K t k v) →
    (∀ k (v : Piece K), (pieceCover K u).pr (motion c k v.val) = pieceMap K u k v) →
    ∀ (Q : Pants K ≃ₜ Pants K) (F : Double K t ≃ₜ Double K u) (T : ℍ ≃ₜ ℍ),
      (∀ i v, Q (E i v) = E i (TwistHalfBand.shear (period K i) w (halfTwist p i) v)) →
      (∀ y, (∀ i, y ∉ range (E i)) → Q y = y) →
      (∀ j v, F (incl K t j v) = incl K u j (Q v)) →
      (∀ v, (M u).projection (T v) = (e u).symm (F (e t ((M t).projection v)))) →
      ∀ z : ℍ, ∃ C, ∃ s ∈ 𝓝 (z : ℂ), LipschitzOnWith C (upperExpression T) s := by
  classical
  dsimp only
  intro ha hc Q F T hQ hOff hF hT z
  let t := twist BolzaFN.point
  let E (i : Fin 3) := band P hL m hm i (hw i)
  let bound (i : Fin 3) := 1 + Real.cosh w * (|halfTwist p i| / phase w)
  let C : ℝ≥0 :=
    ⟨1 + ∑ i : Fin 3, |bound i|, by positivity⟩
  have hOne : (1 : ℝ) ≤ C :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hBound (i : Fin 3) : bound i ≤ C := by
    have hSum : |bound i| ≤ ∑ k : Fin 3, |bound k| :=
      Finset.single_le_sum (fun k _ => abs_nonneg (bound k)) (Finset.mem_univ i)
    exact (le_abs_self _).trans (hSum.trans (le_add_of_nonneg_left zero_le_one))
  let A (k : Fin 3 × Bool × Bool) := frame P m k.1 k.2.1 a
  let σ (k : Fin 3 × Bool × Bool) := slope cut k.1 k.2.2
  refine locally_lipschitz_of_projected_walls (M t) A σ T.continuous (C := C) ?_ z
  intro x hAvoid
  obtain ⟨⟨j, y⟩, hy⟩ := (proj_quotient K t).surjective (e t ((M t).projection x))
  change incl K t j y = e t ((M t).projection x) at hy
  have hSheet := local_dist_of_sheet P hL m hm hw p a c ha hc Q F T
    hQ hOff hF hT j y x hy.symm
  by_cases hOpen : ∃ i, y ∈ openPantsBand (E i)
  · obtain ⟨i, hi⟩ := hOpen
    obtain ⟨s, hs, hDist⟩ := hSheet.2 i hi
    exact ⟨s, hs, fun v hv =>
      (hDist v hv x (mem_of_mem_nhds hs)).trans
        (mul_le_mul_of_nonneg_right (hBound i) dist_nonneg)⟩
  have hOutside (i : Fin 3) : y ∉ range (E i) := by
    intro hi
    obtain ⟨outer, v, hproj, hwall⟩ :=
      exists_projected_wall P hL m hm i (hw i) t j a ha hi (fun he => hOpen ⟨i, he⟩)
    have hx : (M t).projection (A (i, j, outer) v) = (M t).projection x := by
      change (M t).projection (frame P m i j a v) = (M t).projection x
      rw [hproj, hy, Homeomorph.symm_apply_apply]
    exact hAvoid (i, j, outer) v hx hwall
  obtain ⟨G, hG⟩ := hSheet.1 hOutside
  refine ⟨{v | T v = G v}, hG, fun v hv => ?_⟩
  change T v = G v at hv
  rw [hv, hG.self_of_nhds, G.dist_eq]
  exact le_mul_of_one_le_left dist_nonneg hOne

#print axioms locally_lipschitz_of_sewn_twist

end Bolza.PaperSkeleton.IntegratedChart.AC0070TwistWallRegularity
