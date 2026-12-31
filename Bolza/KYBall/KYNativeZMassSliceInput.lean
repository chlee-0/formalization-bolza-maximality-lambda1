/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZMassComplex
import Bolza.KYBall.KYNativeZEllipseInputs

/-! Join the complex mass extension to the real tensor quadrature. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZMassSliceInput

open Set
open ThinPartEllipseDomain (ellipse)
open KYNativeZMassComplex (massC mass_real)
open KYNativeZMassSum (massIntegrand)
open KYNativeZQuadrature (Slice)

def q_slice {c t M : ℝ} (hc : 3 ≤ c) (ht : t ∈ Icc (0 : ℝ) 1)
    (hAnalytic : AnalyticOnNhd ℂ (fun q => massC c q t) (ellipse 0 1 2))
    (hFrontier : ∀ q ∈ frontier (ellipse 0 1 2), ‖massC c q t‖ ≤ M) :
    Slice (fun q => massIntegrand c (q, t)) 2 M :=
  KYNativeZEllipseInputs.slice_of_ellipse _ _ (by norm_num)
    (fun q hq => by rw [mass_real hc hq ht, Complex.ofReal_re]) hAnalytic hFrontier

def t_slice {c q M : ℝ} (hc : 3 ≤ c) (hq : q ∈ Icc (0 : ℝ) 1)
    (hAnalytic : AnalyticOnNhd ℂ (fun t => massC c q t) (ellipse 0 1 3))
    (hFrontier : ∀ t ∈ frontier (ellipse 0 1 3), ‖massC c q t‖ ≤ M) :
    Slice (fun t => massIntegrand c (q, t)) 3 M :=
  KYNativeZEllipseInputs.slice_of_ellipse _ _ (by norm_num)
    (fun t ht => by rw [mass_real hc hq ht, Complex.ofReal_re]) hAnalytic hFrontier

end Bolza.KYBall.KYNativeZMassSliceInput

#print axioms Bolza.KYBall.KYNativeZMassSliceInput.q_slice
#print axioms Bolza.KYBall.KYNativeZMassSliceInput.t_slice
