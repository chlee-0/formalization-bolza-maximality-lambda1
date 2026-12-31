/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.AreaResponseMemberOperator
import Bolza.KYBall.AreaResponseParity
import Bolza.KYBall.AreaResponseVarianceCovariance
import Bolza.KYBall.AreaResponseVarianceMember
import Bolza.KYBall.AreaResponseDirections

noncomputable section

namespace Bolza.KYBall.AreaResponse

open GluedCurve MeasureTheory WPNativeBolzaEvaluation NativeRegionTwoFamily
open AreaResponseVariancePointwise
open scoped BigOperators

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}
variable {x y : Fin 3 → ℝ} {hS : S_B} {hs : T3NativeAnalyticInputsBoundEq.bound x y < 1}
variable {m : MemberCover G x y hS hs}

/-- The KY area response on the supplied member. K2 supplies the Gram identity for the
selected frame and the two area hypotheses give the Gauss–Bonnet normalizations. -/
theorem area_response (forms : Surface.Forms A m) (P : Inputs.Frame G A)
    (inp : Inputs.Bounds P) {t : ℝ} (ht : 0 < t) (htop : t ≤ 0.30)
    (hradial : (∑ i : Fin 3, (x i ^ 2 + y i ^ 2)) = t ^ 2)
    (hbase : Reference.ReferenceArea G) (harea : Surface.MemberArea m) :
    Budgets.AreaResponse m A t := by
  have hGram := ae_of_all (BolzaSpectralInput.nativeVolume G) (AreaResponseDirections.gram G)
  have hν (x' y' : Fin 3 → ℝ) : ∀ᵐ p ∂BolzaSpectralInput.nativeVolume G,
      T3NativeFullEnergy.nativeMu G x' y' p =
        combine (fun i => Inputs.mu G i p) x' + Complex.I * combine (fun i => Inputs.mu G i p) y' :=
    ae_of_all _ (AreaResponseDirections.native_expansion G x' y')
  have hkap := AreaResponseAperture.aperture_of_upstream inp ht.le hradial hGram (hν x y)
  have hk : Statement.k G x y ≤ 0.161 := by linarith only [hkap, htop]
  have hop := AreaResponseMemberOperator.estimates forms t hbase harea hradial hk
  have hparts := AreaResponseVarianceParts.parts_of_upstream G hS x y hGram hν
    (AreaResponseParity.mixed_zero_of_upstream G A x y hν)
  have hradial' : TraceQuadSlot.sq x + TraceQuadSlot.sq y = t ^ 2 := by
    simpa only [Finset.sum_add_distrib, TraceQuadSlot.sq] using hradial
  have hvar := AreaResponseVarianceMember.variance_of_upstream P inp hS hs ht hradial' hbase
    (AreaResponseVarianceCovariance.moments P inp) hparts
  exact ⟨hop.1, hvar, hop.2⟩

end Bolza.KYBall.AreaResponse
