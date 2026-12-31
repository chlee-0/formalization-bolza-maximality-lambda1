/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityChartFields
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityAlternatingFrame
open Topology Set Bundle
open scoped Manifold ContDiff
open LocalMaximalityChartFields
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
local notation "C" => 𝓘(ℝ,ℂ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold C ω M]
/-- An already bilinear diagonal-zero tensor is determined by the actual chart frame.
No tensoriality or spanning premise is supplied. Actual field_span provides the basis expansion. -/
theorem frame_evaluation (c : OpenPartialHomeomorph M ℂ) (hc : c ∈ atlas ℂ M)
    (p : M) (hp : p∈c.source) :
    letI := ThinPartRealModel.chartedSpace M
    ∀ (K : TangentSpace P p →L[ℝ] TangentSpace P p →L[ℝ] TangentSpace P p),
      (∀ v,K v v=0) → ∀ (V W : TangentSpace P p),
        let zV : ℂ := mfderiv P C c p V
        let zW : ℂ := mfderiv P C c p W
        K V W=(zV.re*zW.im-zV.im*zW.re) • K (field c 1 p) (field c Complex.I p) := by
  letI := ThinPartRealModel.chartedSpace M
  dsimp only
  intro K hdiag V W
  have hskew (v w : TangentSpace P p) : K w v= -K v w := by
    have H := hdiag (v+w)
    simp only [map_add,IsAddApply.add_apply,hdiag,zero_add,add_zero] at H
    exact eq_neg_of_add_eq_zero_left H
  have hV := field_span c hc p hp V
  have hW := field_span c hc p hp W
  conv_lhs => rw [hV,hW]
  simp only [map_add,map_smul,IsAddApply.add_apply,IsSMulApply.smul_apply,hdiag,
    smul_zero,zero_add,add_zero,hskew (field c 1 p) (field c Complex.I p)]
  module
end Bolza.LocalMaximalityAlternatingFrame
run_cmd do
  let n := ``Bolza.LocalMaximalityAlternatingFrame.frame_evaluation
  let i ← Lean.getConstInfo n
  if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
  if let some e := i.value? then
    if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
