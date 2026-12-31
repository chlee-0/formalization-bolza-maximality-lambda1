/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.ChartKinetic
import Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.Pullback
import Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.ReferenceValueDeriv
import Batteries.Tactic.OpenPrivate

/-! The length-transported trial on an open ruled square has the
hyperbolic covector norm encoded by the kinetic integrand. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.RuledTrialGerm

open HyperbolicPolygons.Hexagon (RightAngledHexagon)
open HyperbolicPants.Gluing
open ThetaFamily.DoubleAtlasBall (pieceInclusion)
open LengthMap (HalfLengths bolza closedSq openSq op_open op_sq param ω_pos toC height2)
open LengthMap.Program (om)
open SurfaceTheta.DoubleTrial.KleinDensity (differential)
open PaperSkeleton.Theta (Triple)
open KYFiniteReplay.Basic (Trial)
open KYFiniteReplay.Analytic (trialColumn)
open SquareValue (value atSquare)
open TrialSquare.Base (sheetJet kinetic)
open scoped Topology UpperHalfPlane

open private scalarColumns_apply
  from Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.ReferenceJet

/-- Extend the value on the native hexagon to the plane for differentiation
on its interior. -/
def ambientValue {K : RightAngledHexagon} (F : Piece K → ℝ) (w : ℂ) : ℝ := by
  classical
  exact if h : ∃ p : Piece K, ((p.val : ℍ) : ℂ) = w then F h.choose else 0

theorem ambientValue_piece {K : RightAngledHexagon} (F : Piece K → ℝ) (p : Piece K) :
    ambientValue F ((p.val : ℍ) : ℂ) = F p := by
  classical
  have hp : ∃ q : Piece K, ((q.val : ℍ) : ℂ) = ((p.val : ℍ) : ℂ) := ⟨p, rfl⟩
  unfold ambientValue
  rw [dif_pos hp]
  exact congrArg F (Subtype.ext (UpperHalfPlane.coe_injective hp.choose_spec))

/-- The stored scalar trial is the pullback of the target sheet value by
the ruled parametrization of the length hexagon. -/
theorem read_square {K : RightAngledHexagon} (J : HalfLengths) (e : Piece J.native ≃ᵢ Piece K)
    (hside : ∀ i p, (e p).val ∈ K.side i ↔ p.val ∈ J.native.side i)
    {u : Triple} {z : Trial} {f : Pants bolza.native → ℝ}
    (hf : Pullback.Reference u z f) (b : Bool) (s : TrialRows.Piece)
    {x : TrialRows.Plane} (hx : x ∈ closedSq) :
    ambientValue (fun p => Pullback.target J e hside f (pieceInclusion K b (e p)))
      (J.Φ s x) = value u z b s x := by
  let q : {y : TrialRows.Plane // y ∈ closedSq} := ⟨x, hx⟩
  rw [← J.pointOf_param s q, ambientValue_piece, Pullback.target_square J e hside hf]
  cases s <;> rfl

/-- On an open square the derivative of the transported trial, in the
upper half-plane coordinates of the length hexagon, gives the kinetic
polynomial after multiplication by the unweighted chart density. -/
theorem pointwise_kinetic {K : RightAngledHexagon} (J : HalfLengths)
    (e : Piece J.native ≃ᵢ Piece K)
    (hside : ∀ i p, (e p).val ∈ K.side i ↔ p.val ∈ J.native.side i)
    {u : Triple} {z : Trial} {f : Pants bolza.native → ℝ}
    (hf : Pullback.Reference u z f) (b : Bool) (s : TrialRows.Piece)
    {x : TrialRows.Plane} (hx : x ∈ openSq) :
    ∃ D : ℂ →L[ℝ] ℝ,
      HasFDerivAt
        (ambientValue (fun p => Pullback.target J e hside f (pieceInclusion K b (e p))))
        D (J.Φ s x) ∧
      kinetic J.len s x (sheetJet b (trialColumn u z) s x) (sheetJet b (trialColumn u z) s x) =
        J.J s x * (height2 (J.Z s x) * (D 1 ^ 2 + D Complex.I ^ 2)) := by
  let W := ambientValue (fun p => Pullback.target J e hside f (pieceInclusion K b (e p)))
  have hEq : ∀ᶠ y in 𝓝 x, W (J.Φ s y) = value u z b s y := by
    filter_upwards [op_open.mem_nhds hx] with y hy
    exact read_square J e hside hf b s (op_sq hy)
  obtain ⟨D, hD, hcols⟩ :=
    ChartKinetic.ambient_deriv J s hx (ReferenceValueDeriv.value_deriv u z b s x) hEq
  refine ⟨D, hD, ChartKinetic.kinetic_covector J s (op_sq hx) D _ ?_ ?_⟩
  · have hX := hcols (1, 0)
    rw [(J.Φ'_one s x).1, scalarColumns_apply] at hX
    change _ = _ * (1 : ℝ) + _ * (0 : ℝ) at hX
    simpa only [mul_one, mul_zero, add_zero] using hX
  · have hY := hcols (0, 1)
    have hω : om s x = HalfLengths.ω s x := by cases s <;> rfl
    rw [(J.Φ'_one s x).2, scalarColumns_apply, hω] at hY
    change _ = _ * (0 : ℝ) + _ * (1 : ℝ) at hY
    simp only [map_smul, smul_eq_mul, mul_zero, mul_one, zero_add] at hY
    exact mul_left_cancel₀ (ω_pos s hx).ne' hY

end Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.RuledTrialGerm

#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.RuledTrialGerm.ambientValue_piece
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.RuledTrialGerm.read_square
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.RuledTrialGerm.pointwise_kinetic
