/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.ThetaChart.QCNormalizedPlanarAgreement
import Bolza.PaperSkeleton.ThetaChart.QCProjectiveAgreement

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ThetaChart.QCPlanarSchwarzianReadout

open Set
open KYBall.KYRatioSchwarzian (schwarzian)
open KYBall.KYSchwarzianMobius (mobius)
open scoped UpperHalfPlane

/-- The lower-half-plane Schwarzian determines the restriction of a
normalized plane homeomorphism conformal there. -/
theorem eqOn_lower_of_same_schwarzian (f g : ℂ ≃ₜ ℂ)
    (hf₀ : f 0 = 0) (hf₁ : f 1 = 1) (hg₀ : g 0 = 0) (hg₁ : g 1 = 1)
    (hf : AnalyticOnNhd ℂ f {w : ℂ | w.im < 0})
    (hg : AnalyticOnNhd ℂ g {w : ℂ | w.im < 0})
    (hdf : deriv f (-Complex.I) ≠ 0) (hdg : deriv g (-Complex.I) ≠ 0)
    (hs : EqOn (schwarzian f) (schwarzian g) {w : ℂ | w.im < 0}) :
    EqOn f g {w : ℂ | w.im < 0} := by
  have hOpen : IsOpen {w : ℂ | w.im < 0} := isOpen_lt Complex.continuous_im continuous_const
  have hConn : IsPreconnected {w : ℂ | w.im < 0} :=
    ((convex_Iio (0 : ℝ)).linear_preimage Complex.imCLM.toLinearMap).isPreconnected
  have hPoint : -Complex.I ∈ {w : ℂ | w.im < 0} := by
    show (-Complex.I).im < 0
    norm_num
  obtain ⟨a, b, c, d, hDet, hDen, hEq⟩ :=
    QCProjectiveAgreement.eqOn_mobius_of_same_schwarzian hOpen hConn hPoint hf hg hdf hdg hs
  apply QCNormalizedPlanarAgreement.eqOn_lower_of_projective f g hf₀ hf₁ hg₀ hg₁ hDet
  intro w hw
  exact (eq_div_iff (hDen w hw)).mp (@hEq w hw)

/-- The upper image domain depends only on the lower Schwarzian among
normalized plane homeomorphisms conformal on the lower half-plane. -/
theorem upper_image_eq_of_same_schwarzian (f g : ℂ ≃ₜ ℂ)
    (hf₀ : f 0 = 0) (hf₁ : f 1 = 1) (hg₀ : g 0 = 0) (hg₁ : g 1 = 1)
    (hf : AnalyticOnNhd ℂ f {w : ℂ | w.im < 0})
    (hg : AnalyticOnNhd ℂ g {w : ℂ | w.im < 0})
    (hdf : deriv f (-Complex.I) ≠ 0) (hdg : deriv g (-Complex.I) ≠ 0)
    (hs : EqOn (schwarzian f) (schwarzian g) {w : ℂ | w.im < 0}) :
    f '' range (fun z : ℍ => (z : ℂ)) = g '' range (fun z : ℍ => (z : ℂ)) :=
  QCPlanarDomains.upper_image_eq_of_eqOn_lower f g
    (eqOn_lower_of_same_schwarzian f g hf₀ hf₁ hg₀ hg₁ hf hg hdf hdg hs)

set_option pp.fullNames true in
#print axioms eqOn_lower_of_same_schwarzian
set_option pp.fullNames true in
#print axioms upper_image_eq_of_same_schwarzian

end Bolza.PaperSkeleton.ThetaChart.QCPlanarSchwarzianReadout
