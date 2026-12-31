/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.ThinPartCurvatureLocality
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityTensorDerivative
open Topology Bundle
open scoped Manifold ContDiff
open ThinPartFermi ThinPartConnectionTransport
local notation "P" => 𝓘(ℝ,Plane)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [RiemannianBundle (fun q : M => TangentSpace P q)]
    [IsContMDiffRiemannianBundle P 1 Plane (fun q : M => TangentSpace P q)]

/-- The corrected covariant derivative of the actual supplied fiber endomorphism.
Its direction argument is already continuous real-linear. -/
def derivative (B : (q : M) → TangentSpace P q →L[ℝ] TangentSpace P q)
    (Y : (q : M) → TangentSpace P q) (p : M) : TangentSpace P p →L[ℝ] TangentSpace P p :=
  connection M (fun q => B q (Y q)) p - (B p).comp (connection M Y p)

/-- Cancellation of the scalar derivative makes the corrected operation tensorial.
The input admission is preservation of differentiable total-section germs. -/
theorem tensorial (B : (q : M) → TangentSpace P q →L[ℝ] TangentSpace P q) (p : M)
    (hB : ∀ Y : (q : M) → TangentSpace P q,
      MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P M)) p →
      MDifferentiableAt P (P).tangent (fun q => (⟨q,B q (Y q)⟩ : TangentBundle P M)) p) :
    TensorialAt P Plane (fun Y => derivative B Y p) p := by
  let cov := (connection M).isCovariantDerivativeOnUniv
  constructor
  · intro f Y hf hY
    have he : (fun q => B q ((f • Y) q)) = f • (fun q => B q (Y q)) := by
      funext q
      exact (B q).map_smul (f q) (Y q)
    unfold derivative
    rw [he,cov.leibniz (hB Y hY) hf,cov.leibniz hY hf]
    ext v
    simp only [IsSubApply.sub_apply,IsAddApply.add_apply,
      IsSMulApply.smul_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply,map_add,map_smul,smul_sub]
    abel
  · intro Y Z hY hZ
    have he : (fun q => B q ((Y + Z) q)) = (fun q => B q (Y q)) + (fun q => B q (Z q)) := by
      funext q
      exact (B q).map_add (Y q) (Z q)
    unfold derivative
    rw [he,cov.add (hB Y hY) (hB Z hZ),cov.add hY hZ]
    ext v
    simp only [IsSubApply.sub_apply,IsAddApply.add_apply,
      ContinuousLinearMap.comp_apply,map_add]
    abel

/-- The corrected derivative descends to a continuous bilinear map on actual tangent fibers. -/
def fiber (B : (q : M) → TangentSpace P q →L[ℝ] TangentSpace P q) (p : M)
    (hB : ∀ Y : (q : M) → TangentSpace P q,
      MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P M)) p →
      MDifferentiableAt P (P).tangent (fun q => (⟨q,B q (Y q)⟩ : TangentBundle P M)) p) :
    TangentSpace P p →L[ℝ] TangentSpace P p →L[ℝ] TangentSpace P p :=
  TensorialAt.mkHom (fun Y => derivative B Y p) p (tensorial B p hB)

/-- Fiber descent agrees with the original corrected derivative for every differentiable germ. -/
theorem fiber_apply (B : (q : M) → TangentSpace P q →L[ℝ] TangentSpace P q) (p : M)
    (hB : ∀ Y : (q : M) → TangentSpace P q,
      MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P M)) p →
      MDifferentiableAt P (P).tangent (fun q => (⟨q,B q (Y q)⟩ : TangentBundle P M)) p)
    (Y : (q : M) → TangentSpace P q)
    (hY : MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P M)) p) :
    fiber B p hB (Y p) = derivative B Y p :=
  (tensorial B p hB).mkHom_apply hY

/-- The alternating fiber derivative has the corrected field evaluation, not the bare curl. -/
theorem alternating_apply (B : (q : M) → TangentSpace P q →L[ℝ] TangentSpace P q) (p : M)
    (hB : ∀ Y : (q : M) → TangentSpace P q,
      MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P M)) p →
      MDifferentiableAt P (P).tangent (fun q => (⟨q,B q (Y q)⟩ : TangentBundle P M)) p)
    (X Y : (q : M) → TangentSpace P q)
    (hX : MDifferentiableAt P (P).tangent (fun q => (⟨q,X q⟩ : TangentBundle P M)) p)
    (hY : MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P M)) p) :
    ((fiber B p hB).flip-fiber B p hB) (X p) (Y p) =
      connection M (fun q => B q (Y q)) p (X p) -
      connection M (fun q => B q (X q)) p (Y p) -
      B p (connection M Y p (X p)-connection M X p (Y p)) := by
  simp only [IsSubApply.sub_apply,ContinuousLinearMap.flip_apply,
    fiber_apply B p hB Y hY,fiber_apply B p hB X hX,derivative,
    ContinuousLinearMap.comp_apply,map_sub]
  abel
/-- The bare curl contains the actual Lie-bracket correction for arbitrary admitted fields. -/
theorem curl_eq_alternating (B : (q : M) → TangentSpace P q →L[ℝ] TangentSpace P q) (p : M)
    (hB : ∀ Y : (q : M) → TangentSpace P q,
      MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P M)) p →
      MDifferentiableAt P (P).tangent (fun q => (⟨q,B q (Y q)⟩ : TangentBundle P M)) p)
    (X Y : (q : M) → TangentSpace P q)
    (hX : MDifferentiableAt P (P).tangent (fun q => (⟨q,X q⟩ : TangentBundle P M)) p)
    (hY : MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P M)) p) :
    connection M (fun q => B q (Y q)) p (X p) -
      connection M (fun q => B q (X q)) p (Y p) =
      ((fiber B p hB).flip-fiber B p hB) (X p) (Y p) +
        B p (VectorField.mlieBracket P X Y p) := by
  have ht := (connection M).torsion_apply hX hY
  rw [(connection_leviCivita M).torsion] at ht
  have he : connection M Y p (X p)-connection M X p (Y p)=
      VectorField.mlieBracket P X Y p := by
    simpa only [Pi.zero_apply,IsZeroApply.zero_apply,sub_eq_zero] using ht.symm
  rw [alternating_apply B p hB X Y hX hY,he]
  abel

end Bolza.LocalMaximalityTensorDerivative
run_cmd do
  for n in [``Bolza.LocalMaximalityTensorDerivative.derivative,
      ``Bolza.LocalMaximalityTensorDerivative.tensorial,
      ``Bolza.LocalMaximalityTensorDerivative.fiber,
      ``Bolza.LocalMaximalityTensorDerivative.fiber_apply,
      ``Bolza.LocalMaximalityTensorDerivative.alternating_apply,
      ``Bolza.LocalMaximalityTensorDerivative.curl_eq_alternating] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
