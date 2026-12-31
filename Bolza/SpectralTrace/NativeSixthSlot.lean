/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.Q1BDeckActionInstances.Proper
import Bolza.R2TriangleMap.TauCetiR2
import Bolza.SpectralTrace.NativeFundamentalDomain
import Bolza.SpectralTrace.NativeSurfaceCountModes
import Bolza.SpectralTrace.SurfaceBallCount
import Bolza.SystoleTrace
import Lean.Elab.Tactic.Omega

/-! Exclude the constant and six low positive slots of the same native
weak Laplacian by the degree-one test at scale `3/4`. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.SpectralTrace.NativeSixthSlot

open MeasureTheory
open scoped UpperHalfPlane
open Ac0060SpectralMultiplicityProof.Native (resolvent)
open EigenRegularityNative (nativeVolume)
open ThinPartAmbientCharts (action)
open ThinPartNativeDirichlet (cell)
open WPNativeBolzaEvaluation (Geometry S_B systole systole_pos)

/-- The ordered family has at most five positive slots at or below
`96 / 25`, using the actual area and displacement of the same geometry. -/
theorem sixth_slot_gt_of_systole (G : Geometry)
    (A : ThinPartAmbientL2.Cover G.group G.disjoint) (hS : S_B)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (nativeVolume G))) (e : ℕ → ℝ)
    (hm : Monotone e) (hzero : e 0 = 0)
    (hb : ∀ n, resolvent G A (b n) = (e n + 1)⁻¹ • b n) : 96 / 25 < e 6 := by
  letI := action G.group
  letI : IsIsometricSMul G.group ℍ := ⟨fun g => (g : ℍ ≃ᵢ ℍ).isometry⟩
  letI := Q1BDeckActionInstances.Proper.properlyDiscontinuousSMul G
  letI := NativeDeckVolume.invariant G.group G.disjoint G.analytic
  letI := NativeFundamentalDomain.bolza_countable G
  let o := UpperHalfPlane.I
  let F := cell G.group o
  let χ : G.group →* Matrix.unitaryGroup (Fin 1) ℂ := 1
  obtain ⟨hF, hfund, radius, _, hbounded⟩ := NativeFundamentalDomain.bolza G o
  obtain ⟨v, u, hv, hDeck, hSmooth, hEigen, hRepr⟩ :=
    NativeSurfaceCountModes.counted_seven_on_cell G A o b e hm hzero hb
  by_contra! hlow
  have hLow (i : Fin 6) : e (i.val + 1) ≤ 96 / 25 :=
    (hm (by omega : i.val + 1 ≤ 6)).trans hlow
  refine SurfaceBallCount.no_seven_modes χ F hF o radius hbounded hfund
    (NativeSurfaceCellArea.cell_area G o) (s := systole) systole_pos.le SystoleTrace.cosh_systole
    (hS G) (by simp) (fun j => e (j.elim 0 fun k => k.val + 1)) hzero hLow
    v u hv ?_ hSmooth hEigen hRepr
  intro j γ z
  rw [show (χ γ).val = (1 : Matrix (Fin 1) (Fin 1) ℂ) from rfl, Matrix.one_mulVec]
  exact hDeck j γ z

/-- The displacement hypothesis for the native slot bound is furnished
by the checked arithmetic realization. -/
theorem sixth_slot_gt (G : Geometry)
    (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (nativeVolume G))) (e : ℕ → ℝ)
    (hm : Monotone e) (hzero : e 0 = 0)
    (hb : ∀ n, resolvent G A (b n) = (e n + 1)⁻¹ • b n) : 96 / 25 < e 6 :=
  sixth_slot_gt_of_systole G A R2TriangleMap.TauCetiR2.s_B_proved b e hm hzero hb

#print axioms sixth_slot_gt_of_systole
#print axioms sixth_slot_gt

end Bolza.SpectralTrace.NativeSixthSlot
