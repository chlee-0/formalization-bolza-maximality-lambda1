/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityGaugeConnection
public import Bolza.ThinPartCurvatureLocality
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityGaugeCurvature
open Topology Bundle Filter
open scoped Manifold ContDiff
open ThinPartFermi ThinPartConnectionTransport LocalMaximalityGaugeConnection
local notation "P" => 𝓘(ℝ,Plane)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
  [RiemannianBundle (fun q : M => TangentSpace P q)]
  [IsContMDiffRiemannianBundle P 1 Plane (fun q : M => TangentSpace P q)]
variable (B : (q : M) → TangentSpace P q →L[ℝ] TangentSpace P q)
  (A : (q : M) → TangentSpace P q ≃L[ℝ] TangentSpace P q)
  (hB : ∀ (p : M) (Y : (q : M) → TangentSpace P q),
    MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P M)) p →
    MDifferentiableAt P (P).tangent (fun q => (⟨q,B q (Y q)⟩ : TangentBundle P M)) p)
  (hA : ∀ p v,A p v=v+B p v)
include hA in
/-- Generic raw iterated gauge identity, on its explicit actual derivative domain. -/
theorem conjugacy (X Y Z : (q : M) → TangentSpace P q) (p : M)
    (hZ : ∀ᶠ q in 𝓝 p,MDifferentiableAt P (P).tangent
      (fun r => (⟨r,Z r⟩ : TangentBundle P M)) q)
    (hWY : MDifferentiableAt P (P).tangent (fun q => (⟨q,
      connection M (fun r => A r (Z r)) q (Y q)⟩ : TangentBundle P M)) p)
    (hWX : MDifferentiableAt P (P).tangent (fun q => (⟨q,
      connection M (fun r => A r (Z r)) q (X q)⟩ : TangentBundle P M)) p)
    (hHY : MDifferentiableAt P (P).tangent (fun q => (⟨q,
      gauge B A hB Z q (Y q)⟩ : TangentBundle P M)) p)
    (hHX : MDifferentiableAt P (P).tangent (fun q => (⟨q,
      gauge B A hB Z q (X q)⟩ : TangentBundle P M)) p) :
    let cov := gauge B A hB
    cov (fun q => cov Z q (Y q)) p (X p)-cov (fun q => cov Z q (X q)) p (Y p)-
      cov Z p (VectorField.mlieBracket P X Y p)=
        (A p).symm (curvature M X Y (fun q => A q (Z q)) p) := by
  dsimp only
  have he (V : (q : M) → TangentSpace P q) : ∀ᶠ q in 𝓝 p,
      A q (gauge B A hB Z q (V q))=connection M (fun r => A r (Z r)) q (V q) := by
    filter_upwards [hZ] with q hq
    have H := congrArg (fun L => L (V q)) (gauge_apply B A hB hA Z q hq)
    change gauge B A hB Z q (V q)=(A q).symm _ at H
    rw [H,(A q).apply_symm_apply]
    rfl
  have gy := ThinPartCurvatureLocality.connection_germ hWY ((he Y).mono (fun q hq => hq.symm))
  have gx := ThinPartCurvatureLocality.connection_germ hWX ((he X).mono (fun q hq => hq.symm))
  have cy := congrArg (fun L => L (X p))
    (gauge_apply B A hB hA (fun q => gauge B A hB Z q (Y q)) p hHY)
  have cx := congrArg (fun L => L (Y p))
    (gauge_apply B A hB hA (fun q => gauge B A hB Z q (X q)) p hHX)
  have cz := congrArg (fun L => L (VectorField.mlieBracket P X Y p))
    (gauge_apply B A hB hA Z p hZ.self_of_nhds)
  change gauge B A hB (fun q => gauge B A hB Z q (Y q)) p (X p)=
    (A p).symm (connection M (fun q => A q (gauge B A hB Z q (Y q))) p (X p)) at cy
  change gauge B A hB (fun q => gauge B A hB Z q (X q)) p (Y p)=
    (A p).symm (connection M (fun q => A q (gauge B A hB Z q (X q))) p (Y p)) at cx
  change gauge B A hB Z p (VectorField.mlieBracket P X Y p)=
    (A p).symm (connection M (fun q => A q (Z q)) p (VectorField.mlieBracket P X Y p)) at cz
  rw [←gy] at cy
  rw [←gx] at cx
  rw [cy,cx,cz]
  simp only [curvature,map_sub]
/-- Tested Levi-Civita uniqueness identifies the actual iterated operator on its admitted germ domain. -/
theorem installed_curvature
    (cov : CovariantDerivative P Plane (TangentSpace P : M → Type _))
    (hl : cov.IsLeviCivitaConnection)
    (X Y Z : (q : M) → TangentSpace P q) (p : M)
    (hZ : ∀ᶠ q in 𝓝 p,MDifferentiableAt P (P).tangent
      (fun r => (⟨r,Z r⟩ : TangentBundle P M)) q)
    (hHY : MDifferentiableAt P (P).tangent (fun q => (⟨q,
      cov Z q (Y q)⟩ : TangentBundle P M)) p)
    (hHX : MDifferentiableAt P (P).tangent (fun q => (⟨q,
      cov Z q (X q)⟩ : TangentBundle P M)) p) :
    curvature M X Y Z p=
      cov (fun q => cov Z q (Y q)) p (X p)-cov (fun q => cov Z q (X q)) p (Y p)-
        cov Z p (VectorField.mlieBracket P X Y p) := by
  have he (U : (q : M) → TangentSpace P q) (q : M)
      (hU : MDifferentiableAt P (P).tangent (fun r => (⟨r,U r⟩ : TangentBundle P M)) q) :
      cov U q=connection M U q := by
    ext V
    exact hl.uniqueness P (connection_leviCivita M) hU V
  have hn (V : (q : M) → TangentSpace P q) :
      ∀ᶠ q in 𝓝 p,cov Z q (V q)=connection M Z q (V q) := by
    filter_upwards [hZ] with q hq
    exact congrArg (fun L => L (V q)) (he Z q hq)
  have gy := ThinPartCurvatureLocality.connection_germ hHY (hn Y)
  have gx := ThinPartCurvatureLocality.connection_germ hHX (hn X)
  unfold curvature
  rw [←gy,←gx,←he (fun q => cov Z q (Y q)) p hHY,
    ←he (fun q => cov Z q (X q)) p hHX,←he Z p hZ.self_of_nhds]

end Bolza.LocalMaximalityGaugeCurvature
run_cmd do
  for n in [``Bolza.LocalMaximalityGaugeCurvature.conjugacy,
      ``Bolza.LocalMaximalityGaugeCurvature.installed_curvature] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
