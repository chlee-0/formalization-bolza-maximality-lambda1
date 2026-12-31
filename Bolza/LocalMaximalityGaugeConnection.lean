/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityTensorDerivative
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityGaugeConnection
open Topology Bundle
open scoped Manifold ContDiff
open ThinPartFermi ThinPartConnectionTransport LocalMaximalityTensorDerivative
local notation "P" => 𝓘(ℝ,Plane)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [RiemannianBundle (fun q : M => TangentSpace P q)]
    [IsContMDiffRiemannianBundle P 1 Plane (fun q : M => TangentSpace P q)]
variable (B : (q : M) → TangentSpace P q →L[ℝ] TangentSpace P q)
    (A : (q : M) → TangentSpace P q ≃L[ℝ] TangentSpace P q)
    (hB : ∀ (p : M) (Y : (q : M) → TangentSpace P q),
      MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P M)) p →
      MDifferentiableAt P (P).tangent (fun q => (⟨q,B q (Y q)⟩ : TangentBundle P M)) p)

/-- The actual corrected derivative, composed with the actual inverse distortion.
The section argument comes first and the direction argument second. -/
def correction (p : M) : TangentSpace P p →L[ℝ] TangentSpace P p →L[ℝ] TangentSpace P p :=
  (ContinuousLinearMap.compL ℝ _ _ _ (A p).symm.toContinuousLinearMap).comp
    (fiber B p (hB p))

/-- The existing one-form constructor gives a genuine covariant derivative. -/
def gauge : CovariantDerivative P Plane (TangentSpace P : M → Type _) :=
  (connection M).addOneForm (correction B A hB)

/-- The constructed connection has the actual gauge formula on each differentiable germ. -/
theorem gauge_apply (hA : ∀ p v,A p v=v+B p v)
    (Y : (q : M) → TangentSpace P q) (p : M)
    (hY : MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P M)) p) :
    gauge B A hB Y p = (A p).symm.toContinuousLinearMap.comp
      (connection M (fun q => A q (Y q)) p) := by
  have he : (fun q => A q (Y q))=Y+(fun q => B q (Y q)) := by
    funext q; exact hA q (Y q)
  rw [he,(connection M).isCovariantDerivativeOnUniv.add hY (hB p Y hY)]
  change connection M Y p+(A p).symm.toContinuousLinearMap.comp (fiber B p (hB p) (Y p))=_
  rw [fiber_apply B p (hB p) Y hY]
  ext V
  change connection M Y p V+(A p).symm (connection M (fun q => B q (Y q)) p V-
    B p (connection M Y p V))=(A p).symm (connection M Y p V+connection M (fun q => B q (Y q)) p V)
  apply (A p).injective
  rw [map_add,ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply,hA]
  abel

/-- The torsion is the inverse distortion applied to the SAME alternating derivative.
The old bare-curl Lie-bracket correction is not dropped. -/
theorem torsion_apply (X Y : (q : M) → TangentSpace P q) (p : M)
    (hX : MDifferentiableAt P (P).tangent (fun q => (⟨q,X q⟩ : TangentBundle P M)) p)
    (hY : MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P M)) p) :
    (gauge B A hB).torsion p (X p) (Y p)=
      (A p).symm (((fiber B p (hB p)).flip-fiber B p (hB p)) (X p) (Y p)) := by
  have ht := (connection M).torsion_apply hX hY
  rw [(connection_leviCivita M).torsion] at ht
  have he : connection M Y p (X p)-connection M X p (Y p)=VectorField.mlieBracket P X Y p := by
    simpa only [Pi.zero_apply,IsZeroApply.zero_apply,sub_eq_zero] using ht.symm
  rw [CovariantDerivative.torsion_apply _ hX hY]
  change (connection M Y p (X p)+(A p).symm (fiber B p (hB p) (Y p) (X p)))-
    (connection M X p (Y p)+(A p).symm (fiber B p (hB p) (X p) (Y p)))-
    VectorField.mlieBracket P X Y p=_
  rw [←he]
  calc
    _ = (A p).symm (fiber B p (hB p) (Y p) (X p))-
        (A p).symm (fiber B p (hB p) (X p) (Y p)) := by abel
    _ = _ := by rw [←map_sub]; rfl

/-- A derived corrected Codazzi identity removes the constructed torsion.
This generic criterion is supplied by literal holomorphic data in the curve consumer. -/
theorem torsion_zero
    (hcod : ∀ (p : M) (X Y : (q : M) → TangentSpace P q),
      MDifferentiableAt P (P).tangent (fun q => (⟨q,X q⟩ : TangentBundle P M)) p →
      MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P M)) p →
      connection M (fun q => B q (Y q)) p (X p)-B p (connection M Y p (X p))=
      connection M (fun q => B q (X q)) p (Y p)-B p (connection M X p (Y p))) :
    (gauge B A hB).torsion=0 := by
  apply (gauge B A hB).torsion_eq_zero_iff.mpr
  intro X Y p hX hY
  have hK := alternating_apply B p (hB p) X Y hX hY
  have hc := hcod p X Y hX hY
  have hz : ((fiber B p (hB p)).flip-fiber B p (hB p)) (X p) (Y p)=0 := by
    rw [hK,map_sub]
    calc
      _ = (connection M (fun q => B q (Y q)) p (X p)-B p (connection M Y p (X p)))-
          (connection M (fun q => B q (X q)) p (Y p)-B p (connection M X p (Y p))) := by abel
      _ = 0 := sub_eq_zero.mpr hc
  have ht := (gauge B A hB).torsion_apply hX hY
  rw [torsion_apply B A hB X Y p hX hY,hz,map_zero] at ht
  exact sub_eq_zero.mp ht.symm
end Bolza.LocalMaximalityGaugeConnection
run_cmd do
  for n in [``Bolza.LocalMaximalityGaugeConnection.correction,
      ``Bolza.LocalMaximalityGaugeConnection.gauge,
      ``Bolza.LocalMaximalityGaugeConnection.gauge_apply,
      ``Bolza.LocalMaximalityGaugeConnection.torsion_apply,
      ``Bolza.LocalMaximalityGaugeConnection.torsion_zero] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
