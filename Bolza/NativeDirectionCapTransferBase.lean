/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.GeneratorTransport
public import Bolza.NativeMemberBridge
import Mathlib.Algebra.Order.Ring.Abs

/-! The three selected basis coefficients and the squared norm of a unit-phase pullback. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeDirectionCapTransferBase

open GluedCurve
open scoped ComplexConjugate

/-- The squared norm of the selected coefficient in the real direction `(e k, 0)`. -/
def directionSq (G : WPNativeBolzaEvaluation.Geometry) (k : Fin 3) (p : Space) : ℝ :=
  ‖NativeDirectionalEnergy.selectedLinear G (NativeMemberBridge.nuC (TraceQuadSlot.e k, 0)) p‖ ^ 2

theorem nuC_basis (k : Fin 3) :
    NativeMemberBridge.nuC (TraceQuadSlot.e k, 0) = Pi.single k (1 : ℂ) := by
  funext i
  by_cases hi : i = k
  · subst i
    simp [NativeMemberBridge.nuC_pair, TraceQuadSlot.e]
  · simp [NativeMemberBridge.nuC_pair, TraceQuadSlot.e, Pi.single_apply, hi]

set_option backward.isDefEq.respectTransparency false in
/-- The member direction and the generator laws use the same selected basis field. -/
theorem directionSq_eq_source (G : WPNativeBolzaEvaluation.Geometry) (k : Fin 3) (p : Space) :
    directionSq G k p =
      ‖GeneratorTransport.sourceSelected MeasurableFrame.canonicalCover G.rho k p‖ ^ 2 := by
  have h : T3QuadraticDictionary.quadraticCoordinates (Pi.single k (1 : ℂ)) = Pi.single k 1 := by
    funext i
    by_cases hi : i = k
    · subst i
      simp [T3QuadraticDictionary.quadraticCoordinates]
    · simp [T3QuadraticDictionary.quadraticCoordinates, Pi.single_apply, hi]
  rw [directionSq, nuC_basis]
  change ‖QuadraticGram.selectedMap MeasurableFrame.canonicalCover G.rho
    (T3QuadraticDictionary.quadraticCoordinates (Pi.single k (1 : ℂ))) p‖ ^ 2 = _
  rw [h, GeneratorTransport.sourceSelected_single]

/-- A unit phase and a real sign preserve the squared norm of a coefficient. -/
theorem sq_of_phase {x y phase : ℂ} {s : ℝ} (hPhase : Complex.normSq phase = 1)
    (hSign : s ^ 2 = 1) (h : x * conj phase ^ 2 = (s : ℂ) * y) :
    ‖x‖ ^ 2 = ‖y‖ ^ 2 := by
  calc
    ‖x‖ ^ 2 = Complex.normSq (x * conj phase ^ 2) := by
      rw [map_mul, map_pow, Complex.normSq_conj, hPhase, one_pow, mul_one,
        Complex.normSq_eq_norm_sq]
    _ = ‖y‖ ^ 2 := by
      rw [h, Complex.normSq_eq_norm_sq, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, hSign, one_mul]

end Bolza.NativeDirectionCapTransferBase
