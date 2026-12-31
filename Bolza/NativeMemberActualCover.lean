/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.NativeMemberActualScale
import Bolza.NativeMemberMetricTransport

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Bolza.NativeMemberActualCover

open NativeMemberCoverBersChart WPNativeBolzaEvaluation
open scoped ContDiff Manifold

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
/-- Construct the marked native cover of the small member from the selected solution. -/
def selected_cover (G : Geometry) (x y : Fin 3 → ℝ) (hSB : S_B)
    (hsmall : T3NativeAnalyticInputsBoundEq.bound x y < 1) :
    NativeRegionTwoFamily.MemberCover G x y hSB hsmall := by
  let U := memberReparametrize G x y hSB hsmall
  let hScale := NativeMemberActualScale.selected_metric_scale G x y hSB hsmall
  let phi := Classical.choose hScale
  have hGerms := NativeMemberActualRegularity.selected_reparametrization_germs G x y hSB hsmall
  let D := NativeMemberImageChartTransport.upperDiffeomorph U
    (fun z => (hGerms z).1) (fun z => (hGerms z).2.1)
  refine ofMRMTCover G x y hSB hsmall phi
    (NativeMemberActualRegularity.selected_projection_localDiffeomorph G x y hSB hsmall) ?_
  exact NativeMemberMetricTransport.transported_metric_pullback G x y hSB hsmall U phi
    ((D.contMDiff_toFun.mdifferentiable (by simp)))
    ((D.contMDiff_invFun.mdifferentiable (by simp)))
    (fun z => (hGerms z).1.differentiableAt)
    (fun z => (hGerms z).2.2) (Classical.choose_spec hScale)

end Bolza.NativeMemberActualCover
