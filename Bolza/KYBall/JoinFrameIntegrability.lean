/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Inputs

namespace Bolza.KYBall.JoinFrameIntegrability

open GluedCurve MeasureTheory WPNativeBolzaEvaluation

/-- The mixed frame product is integrable on the exact measure of the lifted frame. -/
theorem phi_mul_integrable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}
    (P : Inputs.Frame G A) (i j : Fin 3) :
    Integrable (fun p => P.phi i p * P.phi j p) (BolzaSpectralInput.nativeVolume G) := by
  let u := Reference.value G A (Reference.lift G A (P.phi i) (P.smooth i))
  let v := Reference.value G A (Reference.lift G A (P.phi j) (P.smooth j))
  refine ((Lp.memLp u).integrable_mul (Lp.memLp v)).congr ?_
  filter_upwards [T3AxialBaseline.liftSmooth_ae G A (P.phi i) (P.smooth i),
    T3AxialBaseline.liftSmooth_ae G A (P.phi j) (P.smooth j)] with p hp hq
  change u p = P.phi i p at hp
  change v p = P.phi j p at hq
  change u p * v p = P.phi i p * P.phi j p
  rw [hp, hq]

end Bolza.KYBall.JoinFrameIntegrability
