/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityConformalOutput
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityConformalCurvature
open Topology Bundle Module
open LocalMaximalityConformalCorrection
open scoped Manifold ContDiff
open ThinPartFermi ThinPartConnectionTransport
local notation "P" => 𝓘(ℝ,Plane)
local notation "IR" => 𝓘(ℝ,ℝ)
section Algebra
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem trace_gram (b : Basis (Fin 2) ℝ E) (L : E →ₗ[ℝ] E) :
    inner ℝ (b 1) (b 1)*inner ℝ (L (b 0)) (b 0)+
      inner ℝ (b 0) (b 0)*inner ℝ (L (b 1)) (b 1)-
      inner ℝ (b 0) (b 1)*(inner ℝ (L (b 0)) (b 1)+inner ℝ (L (b 1)) (b 0))=
    (inner ℝ (b 0) (b 0)*inner ℝ (b 1) (b 1)-(inner ℝ (b 0) (b 1))^2)*
      LinearMap.trace ℝ E L := by
  have h0 : L (b 0)=b.repr (L (b 0)) 0 • b 0+b.repr (L (b 0)) 1 • b 1 := by
    simpa only [Fin.sum_univ_two] using (b.sum_repr (L (b 0))).symm
  have h1 : L (b 1)=b.repr (L (b 1)) 0 • b 0+b.repr (L (b 1)) 1 • b 1 := by
    simpa only [Fin.sum_univ_two] using (b.sum_repr (L (b 1))).symm
  have ht : LinearMap.trace ℝ E L=b.repr (L (b 0)) 0+b.repr (L (b 1)) 1 := by
    simpa only [Matrix.trace,Matrix.diag,Fin.sum_univ_two,LinearMap.toMatrix_apply] using
      LinearMap.trace_eq_matrix_trace ℝ b L
  rw [ht]
  conv_lhs => rw [h0,h1]
  have h10 : inner ℝ (b 1) (b 0)=inner ℝ (b 0) (b 1) := (real_inner_comm (b 1) (b 0)).symm
  simp only [inner_add_left,real_inner_smul_left,h10]
  ring
theorem quadratic_pair_zero (ell : E →L[ℝ] ℝ) (G X Y : E)
    (hG : ∀ U,inner ℝ G U=ell U) (a b : ℝ) (hspan : G=a • X+b • Y) :
    inner ℝ (correction ell G (correction ell G Y Y) X-
      correction ell G (correction ell G Y X) Y) X=0 := by
  have hEll (U : E) : ell U=inner ℝ G U := (hG U).symm
  simp only [correction_apply,hEll]
  rw [hspan]
  have hYX : inner ℝ Y X=inner ℝ X Y := (real_inner_comm Y X).symm
  simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,hYX]
  ring

end Algebra
section Differential
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [g : RiemannianBundle (fun p : M => TangentSpace P p)]
    [hg : IsContMDiffRiemannianBundle P 1 Plane (fun p : M => TangentSpace P p)]
theorem correction_derivative (ell : (p : M) → TangentSpace P p →L[ℝ] ℝ)
    (G : (p : M) → TangentSpace P p)
    (hGP : ∀ p U,g.g.inner p (G p) U=ell p U)
    (X Y Z : (p : M) → TangentSpace P p) (p : M)
    (hG : MDifferentiableAt P (P).tangent (fun q => (⟨q,G q⟩ : TangentBundle P M)) p)
    (hY : MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P M)) p)
    (hZ : MDifferentiableAt P (P).tangent (fun q => (⟨q,Z q⟩ : TangentBundle P M)) p) :
    connection M (fun q => LocalMaximalityConformalCorrection.correction (ell q) (G q) (Z q) (Y q)) p (X p)=
      LocalMaximalityConformalCorrection.correction (ell p) (G p) (connection M Z p (X p)) (Y p)+
      LocalMaximalityConformalCorrection.correction (ell p) (G p) (Z p) (connection M Y p (X p))+
      g.g.inner p (connection M G p (X p)) (Y p) • Z p+
      g.g.inner p (connection M G p (X p)) (Z p) • Y p-
      g.g.inner p (Z p) (Y p) • connection M G p (X p) := by
  let f0 := fun q => g.g.inner q (G q) (Y q)
  let f1 := fun q => g.g.inner q (G q) (Z q)
  let f2 := fun q => -g.g.inner q (Z q) (Y q)
  have d0 : MDifferentiableAt P IR f0 p := hG.inner_bundle hY
  have d1 : MDifferentiableAt P IR f1 p := hG.inner_bundle hZ
  have d2 : MDifferentiableAt P IR f2 p := (hZ.inner_bundle hY).neg
  have e : (fun q => LocalMaximalityConformalCorrection.correction (ell q) (G q) (Z q) (Y q))=
      f0 • Z+f1 • Y+f2 • G := by
    funext q
    rw [LocalMaximalityConformalCorrection.correction_apply]
    change ell q (Y q) • Z q+ell q (Z q) • Y q-g.g.inner q (Z q) (Y q) • G q=
      f0 q • Z q+f1 q • Y q+f2 q • G q
    rw [← hGP,← hGP]
    simp only [f0,f1,f2,Pi.add_apply,Pi.smul_apply,neg_smul,sub_eq_add_neg]
  let cov := (connection M).isCovariantDerivativeOnUniv
  have D0 := (connection_leviCivita M).isMetricCompatible.mvfderiv_inner_eq X hG hY
  have D1 := (connection_leviCivita M).isMetricCompatible.mvfderiv_inner_eq X hG hZ
  have D2 := (connection_leviCivita M).isMetricCompatible.mvfderiv_inner_eq X hZ hY
  change mvfderiv P (fun q => g.g.inner q (G q) (Y q)) p (X p)=
    g.g.inner p (connection M G p (X p)) (Y p)+
      g.g.inner p (G p) (connection M Y p (X p)) at D0
  change mvfderiv P (fun q => g.g.inner q (G q) (Z q)) p (X p)=
    g.g.inner p (connection M G p (X p)) (Z p)+
      g.g.inner p (G p) (connection M Z p (X p)) at D1
  change mvfderiv P (fun q => g.g.inner q (Z q) (Y q)) p (X p)=
    g.g.inner p (connection M Z p (X p)) (Y p)+
      g.g.inner p (Z p) (connection M Y p (X p)) at D2
  rw [e,cov.add (mdifferentiableAt_add_section (d0.smul_section hZ) (d1.smul_section hY))
    (d2.smul_section hG),cov.add (d0.smul_section hZ) (d1.smul_section hY),
    cov.leibniz hZ d0,cov.leibniz hY d1,cov.leibniz hG d2]
  simp only [IsAddApply.add_apply,IsSMulApply.smul_apply,
    ContinuousLinearMap.smulRight_apply,f0,f1,f2,mvfderiv_fun_neg,IsNegApply.neg_apply]
  rw [D0,D1,D2]
  simp only [LocalMaximalityConformalCorrection.correction_apply,← hGP]
  change _= _
  module

/-- The literal constructed connection has the qualified raw curvature difference.
All baseline inner-output domains are explicit generic inputs, to be derived by the actual consumer. -/
theorem curvature_difference (ell : (p : M) → TangentSpace P p →L[ℝ] ℝ)
    (G : (p : M) → TangentSpace P p)
    (hGP : ∀ p U,g.g.inner p (G p) U=ell p U)
    (X Y Z : (p : M) → TangentSpace P p) (p : M)
    (hG : MDifferentiableAt P (P).tangent (fun q => (⟨q,G q⟩ : TangentBundle P M)) p)
    (hX : MDifferentiableAt P (P).tangent (fun q => (⟨q,X q⟩ : TangentBundle P M)) p)
    (hY : MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P M)) p)
    (hZ : MDifferentiableAt P (P).tangent (fun q => (⟨q,Z q⟩ : TangentBundle P M)) p)
    (hWY : MDifferentiableAt P (P).tangent
      (fun q => (⟨q,connection M Z q (Y q)⟩ : TangentBundle P M)) p)
    (hWX : MDifferentiableAt P (P).tangent
      (fun q => (⟨q,connection M Z q (X q)⟩ : TangentBundle P M)) p) :
    let C := fun p => LocalMaximalityConformalCorrection.correction (ell p) (G p)
    let cov := LocalMaximalityConformalConnection.conformal ell G
    cov (fun q => cov Z q (Y q)) p (X p)-cov (fun q => cov Z q (X q)) p (Y p)-
      cov Z p (VectorField.mlieBracket P X Y p)=
    curvature M X Y Z p+
      (g.g.inner p (connection M G p (X p)) (Y p)-g.g.inner p (connection M G p (Y p)) (X p)) • Z p+
      g.g.inner p (connection M G p (X p)) (Z p) • Y p-
      g.g.inner p (connection M G p (Y p)) (Z p) • X p-
      g.g.inner p (Z p) (Y p) • connection M G p (X p)+
      g.g.inner p (Z p) (X p) • connection M G p (Y p)+
      C p (C p (Z p) (Y p)) (X p)-C p (C p (Z p) (X p)) (Y p) := by
  dsimp only
  let C := fun p => LocalMaximalityConformalCorrection.correction (ell p) (G p)
  let cov := LocalMaximalityConformalConnection.conformal ell G
  have he (U W : (q : M) → TangentSpace P q) :
      (fun q => cov U q (W q))=(fun q => connection M U q (W q))+(fun q => C q (U q) (W q)) := by
    rfl
  have hc (U : (q : M) → TangentSpace P q) (v : TangentSpace P p) :
      cov U p v=connection M U p v+C p (U p) v := by rfl
  have hCY := LocalMaximalityConformalOutput.correction_regular ell G hGP Y Z p hG hY hZ
  have hCX := LocalMaximalityConformalOutput.correction_regular ell G hGP X Z p hG hX hZ
  have uy := congrArg (fun L => L (X p)) ((connection M).isCovariantDerivativeOnUniv.add hWY hCY)
  have ux := congrArg (fun L => L (Y p)) ((connection M).isCovariantDerivativeOnUniv.add hWX hCX)
  have dy := correction_derivative ell G hGP X Y Z p hG hY hZ
  have dx := correction_derivative ell G hGP Y X Z p hG hX hZ
  have ht := (connection M).torsion_apply hX hY
  rw [(connection_leviCivita M).torsion] at ht
  have hz : connection M Y p (X p)-connection M X p (Y p)=VectorField.mlieBracket P X Y p := by
    simpa only [Pi.zero_apply,IsZeroApply.zero_apply,sub_eq_zero] using ht.symm
  change cov (fun q => cov Z q (Y q)) p (X p)-cov (fun q => cov Z q (X q)) p (Y p)-
    cov Z p (VectorField.mlieBracket P X Y p)=_
  rw [he Z Y,he Z X,hc,hc,hc,uy,ux]
  change connection M (fun q => connection M Z q (Y q)) p (X p)+
      connection M (fun q => C q (Z q) (Y q)) p (X p)+
      C p (connection M Z p (Y p)+C p (Z p) (Y p)) (X p)-
    (connection M (fun q => connection M Z q (X q)) p (Y p)+
      connection M (fun q => C q (Z q) (X q)) p (Y p)+
      C p (connection M Z p (X p)+C p (Z p) (X p)) (Y p))-
    (connection M Z p (VectorField.mlieBracket P X Y p)+C p (Z p) (VectorField.mlieBracket P X Y p))=_
  rw [dy,dx]
  unfold curvature
  rw [← hz]
  simp only [C,map_add,map_sub,IsAddApply.add_apply,IsSubApply.sub_apply,curvature]
  module

/-- The scalar constructed-connection numerator difference in an actual rank-two basis. -/
theorem numerator_difference (ell : (p : M) → TangentSpace P p →L[ℝ] ℝ)
    (G : (p : M) → TangentSpace P p)
    (hGP : ∀ p U,g.g.inner p (G p) U=ell p U)
    (X Y : (p : M) → TangentSpace P p) (p : M)
    (hG : MDifferentiableAt P (P).tangent (fun q => (⟨q,G q⟩ : TangentBundle P M)) p)
    (hX : MDifferentiableAt P (P).tangent (fun q => (⟨q,X q⟩ : TangentBundle P M)) p)
    (hY : MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P M)) p)
    (hWY : MDifferentiableAt P (P).tangent
      (fun q => (⟨q,connection M Y q (Y q)⟩ : TangentBundle P M)) p)
    (hWX : MDifferentiableAt P (P).tangent
      (fun q => (⟨q,connection M Y q (X q)⟩ : TangentBundle P M)) p)
    (b : Basis (Fin 2) ℝ (TangentSpace P p)) (hb0 : b 0=X p) (hb1 : b 1=Y p)
    (hSym : g.g.inner p (connection M G p (X p)) (Y p)=
      g.g.inner p (connection M G p (Y p)) (X p)) :
    let cov := LocalMaximalityConformalConnection.conformal ell G
    g.g.inner p (cov (fun q => cov Y q (Y q)) p (X p)-
      cov (fun q => cov Y q (X q)) p (Y p)-cov Y p (VectorField.mlieBracket P X Y p)) (X p)=
      g.g.inner p (curvature M X Y Y p) (X p)-
      (g.g.inner p (X p) (X p)*g.g.inner p (Y p) (Y p)-(g.g.inner p (X p) (Y p))^2)*
        LinearMap.trace ℝ (TangentSpace P p) (connection M G p).toLinearMap := by
  dsimp only
  have hd := curvature_difference ell G hGP X Y Y p hG hX hY hY hWY hWX
  have he := congrArg (fun U : TangentSpace P p => inner ℝ U (X p)) hd
  have hs : G p=b.repr (G p) 0 • X p+b.repr (G p) 1 • Y p := by
    simpa only [Fin.sum_univ_two,hb0,hb1] using (b.sum_repr (G p)).symm
  have hq := quadratic_pair_zero (ell p) (G p) (X p) (Y p) (hGP p) _ _ hs
  have ht := trace_gram b (connection M G p).toLinearMap
  rw [hb0,hb1] at ht
  have hi (U V : TangentSpace P p) : g.g.inner p U V=inner ℝ U V := by rfl
  have hyx : inner ℝ (Y p) (X p)=inner ℝ (X p) (Y p) := (real_inner_comm (Y p) (X p)).symm
  simp only [hi] at hSym ⊢
  simp only [hi,inner_add_left,inner_sub_left,real_inner_smul_left,hyx,
    ContinuousLinearMap.coe_coe] at he hq ht
  rw [hSym] at he ht
  simp only [inner_sub_left]
  linear_combination he-ht+hq
end Differential
end Bolza.LocalMaximalityConformalCurvature

run_cmd do
  for n in [``Bolza.LocalMaximalityConformalCurvature.trace_gram,
      ``Bolza.LocalMaximalityConformalCurvature.quadratic_pair_zero,
      ``Bolza.LocalMaximalityConformalCurvature.correction_derivative,
      ``Bolza.LocalMaximalityConformalCurvature.curvature_difference,
      ``Bolza.LocalMaximalityConformalCurvature.numerator_difference] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
