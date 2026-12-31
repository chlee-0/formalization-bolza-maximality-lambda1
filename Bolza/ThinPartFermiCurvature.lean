/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartProjectiveThin
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartFermiCurvature
open Topology Bundle
open scoped ContDiff Manifold Bundle
open ThinPartFermi
local notation "P" => 𝓘(ℝ, Plane)

/-- The actual native metric written in the global period-one Fermi coordinates. -/
def metric (p u v : Plane) : ℝ := ThinPartCollarCylinder.metric 1 p.1 u v

theorem metric_native (p u v : Plane) :
    metric p u v = upperMetric (lift 1 p) (fderiv ℝ (coordinates 1) p u)
      (fderiv ℝ (coordinates 1) p v) := (pullback_metric 1 p u v).symm

/-- Coordinate metric with the actual tangent-space identification made explicit. -/
def metricMap (p : Plane) : TangentSpace P p →L[ℝ] TangentSpace P p →L[ℝ] ℝ :=
  (ThinPartFermiRiemannian.modelForm 1 p.1).bilinearComp
    (NormedSpace.fromTangentSpace p).toContinuousLinearMap
    (NormedSpace.fromTangentSpace p).toContinuousLinearMap

theorem metricMap_apply (p : Plane) (u v : TangentSpace P p) : metricMap p u v = metric p u v := by
  change ThinPartFermiRiemannian.modelForm 1 p.1 u v = metric p u v
  exact ThinPartFermiRiemannian.modelForm_apply 1 p.1 u v

/-- An analytic metric on the original coordinate-plane tangent bundle. -/
def smoothMetric : ContMDiffRiemannianMetric P ω Plane (fun p : Plane => TangentSpace P p) where
  inner := metricMap
  symm p u v := by
    rw [metricMap_apply,metricMap_apply]
    dsimp [metric,ThinPartCollarCylinder.metric]; ring
  pos p v hv := by
    rw [metricMap_apply]
    exact ThinPartCollarCylinder.metric_positive 1 p.1 (by norm_num) v hv
  isVonNBounded p := by
    have h := ThinPartFermiRiemannian.metric_unit_bounded 1
      (ThinPartFermiTangent.parameter 1 p)
    simp_rw [metricMap_apply]
    change Bornology.IsVonNBounded ℝ {v : Plane | metric p v v < 1}
    simp_rw [ThinPartFermiRiemannian.metricMap_apply] at h
    change Bornology.IsVonNBounded ℝ {v : Plane |
      ThinPartFermiTangent.fiberMetric 1 (ThinPartFermiTangent.parameter 1 p) v v < 1} at h
    simpa only [ThinPartFermiTangent.fiberMetric,ThinPartFermiRiemannian.globalCoordinates_apply,
      ThinPartFermiTangent.parameter,ThinPartFermiQuotient.cylinderHomeomorph_mk,
      ThinPartFermiQuotient.project_lift 1 (by norm_num),ThinPartFermiVolume.projection,metric] using h
  contMDiff := by
    intro p
    rw [contMDiffAt_section_iff]
    have h := ((ThinPartFermiRiemannian.modelForm_analytic 1).comp contDiff_fst).contMDiff p
    convert h using 1
    funext q
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    simp [hom_trivializationAt_apply,ContinuousLinearMap.inCoordinates,metricMap,
      ThinPartFermiRiemannian.modelForm_apply,ThinPartCollarCylinder.metric]
    rfl

def bundle : RiemannianBundle (fun p : Plane => TangentSpace P p) :=
  ⟨smoothMetric.toRiemannianMetric⟩

local instance planeBundle : RiemannianBundle (fun p : Plane => TangentSpace P p) := bundle
local instance : IsContMDiffRiemannianBundle P ω Plane (fun p : Plane => TangentSpace P p) := by
  exact ⟨metricMap,smoothMetric.contMDiff,fun _ _ _ => rfl⟩

theorem installed_inner (p : Plane) (u v : TangentSpace P p) : inner ℝ u v = metric p u v := by
  change metricMap p u v = metric p u v
  exact metricMap_apply p u v

local instance planeMetricC1 : IsContMDiffRiemannianBundle P 1 Plane
    (fun p : Plane => TangentSpace P p) :=
  IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)

set_option maxHeartbeats 1000000 in
/-- The pinned library Levi-Civita connection of this literal hyperbolic metric. -/
def connection : CovariantDerivative P Plane (TangentSpace P : Plane → Type) :=
  CovariantDerivative.leviCivitaConnection P Plane

theorem connection_leviCivita : connection.IsLeviCivitaConnection :=
  CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection P

theorem constant_regular (v : Plane) :
    ContMDiff P (P).tangent ω (fun p : Plane => (⟨p,v⟩ : TangentBundle P Plane)) := by
  exact contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const

theorem constant_bracket (u v : Plane) :
    VectorField.mlieBracket P (fun _ : Plane => u) (fun _ : Plane => v) = 0 := by
  rw [← VectorField.mlieBracketWithin_univ,VectorField.mlieBracketWithin_eq_lieBracketWithin]
  funext p
  change VectorField.lieBracketWithin ℝ (fun _ : Plane => u) (fun _ : Plane => v) Set.univ p = (0 : Plane)
  simp [VectorField.lieBracketWithin]

/-- The derivative is proved for the actual metric coefficients, rather than postulated. -/
theorem metric_derivative (p u v w : Plane) :
    fderiv ℝ (fun q => metric q v w) p u =
      2*Real.cosh p.1*Real.sinh p.1*u.1*v.2*w.2 := by
  have h := (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).cosh).pow 2).mul_const (v.2*w.2)
  have h' := h.const_add (v.1*w.1)
  have he : (fun q => metric q v w) = (fun q : Plane => v.1*w.1+(Real.cosh q.1)^2*(v.2*w.2)) := by
    funext q; simp [metric,ThinPartCollarCylinder.metric]; ring
  rw [he,h'.fderiv]
  simp
  ring

/-- The Koszul formula identifies the actual connection on every pair of coordinate vectors. -/
theorem connection_constant (p u v : Plane) :
    connection (fun _ : Plane => v) p u =
      (-Real.cosh p.1*Real.sinh p.1*u.2*v.2,
        Real.tanh p.1*(u.1*v.2+u.2*v.1)) := by
  have hk (w : Plane) := connection_leviCivita.apply_eq P
    ((constant_regular u).mdifferentiable (by simp) p)
    ((constant_regular v).mdifferentiable (by simp) p)
    ((constant_regular w).mdifferentiable (by simp) p)
  have he (w : Plane) : metric p (connection (fun _ : Plane => v) p u) w =
      (2*Real.cosh p.1*Real.sinh p.1*u.1*v.2*w.2+
        2*Real.cosh p.1*Real.sinh p.1*v.1*w.2*u.2-
        2*Real.cosh p.1*Real.sinh p.1*w.1*u.2*v.2)/2 := by
    have hd (a b c : Plane) : mvfderiv P (fun q => metric q b c) p a =
        2*Real.cosh p.1*Real.sinh p.1*a.1*b.2*c.2 := by
      rw [mvfderiv_eq_fderiv]
      change fderiv ℝ (fun q => metric q b c) p a = _
      exact metric_derivative p a b c
    have hkw := hk w
    simp only [installed_inner,constant_bracket,Pi.zero_apply] at hkw
    simp only [hd] at hkw
    simpa [metric,ThinPartCollarCylinder.metric] using hkw
  apply Prod.ext
  · have h := he (1,0)
    dsimp [metric,ThinPartCollarCylinder.metric] at h ⊢
    nlinarith
  · have h := he (0,1)
    dsimp [metric,ThinPartCollarCylinder.metric] at h ⊢
    rw [Real.tanh_eq_sinh_div_cosh]
    have hc := Real.cosh_pos p.1
    field_simp
    nlinarith

/-- The actual connection evaluated in the canonical coordinate tangent identification. -/
def nabla (V : Plane → Plane) (p u : Plane) : Plane :=
  connection (fun q : Plane => (V q : TangentSpace P q)) p u

/-- Every differentiable coordinate field has the actual derivative plus the derived connection term. -/
theorem connection_field (V : Plane → Plane) (p u : Plane)
    (hV : DifferentiableAt ℝ V p) :
    nabla V p u = fderiv ℝ V p u +
      (-Real.cosh p.1*Real.sinh p.1*u.2*(V p).2,
        Real.tanh p.1*(u.1*(V p).2+u.2*(V p).1)) := by
  let e₁ : (q : Plane) → TangentSpace P q := fun _ => (1,0)
  let e₂ : (q : Plane) → TangentSpace P q := fun _ => (0,1)
  let a : Plane → ℝ := fun q => (V q).1
  let b : Plane → ℝ := fun q => (V q).2
  have ha : MDifferentiableAt P 𝓘(ℝ,ℝ) a p := hV.fst.mdifferentiableAt
  have hb : MDifferentiableAt P 𝓘(ℝ,ℝ) b p := hV.snd.mdifferentiableAt
  have h₁ := (constant_regular (1,0)).mdifferentiable (by simp) p
  have h₂ := (constant_regular (0,1)).mdifferentiable (by simp) p
  let σ : (q : Plane) → TangentSpace P q := fun q => V q
  have he : σ = a • e₁ + b • e₂ := by
    funext q
    change (V q : Plane) = (a q • (1,0) + b q • (0,1) : Plane)
    apply Prod.ext <;> simp [a,b]
  have hc := connection.isCovariantDerivativeOnUniv
  unfold nabla
  change connection σ p u = _
  nth_rw 1 [he]
  erw [hc.add (ha.fun_smul_section h₁) (hb.fun_smul_section h₂),
    hc.leibniz h₁ ha,hc.leibniz h₂ hb]
  have hf := hV.hasFDerivAt.fst.fderiv
  have hs := hV.hasFDerivAt.snd.fderiv
  simp only [Pi.add_apply,IsAddApply.add_apply,Pi.smul_apply,
    IsSMulApply.smul_apply,ContinuousLinearMap.smulRight_apply,
    mvfderiv_eq_fderiv,ContinuousLinearMap.comp_apply]
  change a p • connection e₁ p u + fderiv ℝ a p u • e₁ p +
    (b p • connection e₂ p u + fderiv ℝ b p u • e₂ p) = _
  dsimp [e₁,e₂,a,b] at hf hs ⊢
  rw [connection_constant,connection_constant,hf,hs]
  have halg : (((V p).1 • ((-Real.cosh p.1*Real.sinh p.1*u.2*0,
      Real.tanh p.1*(u.1*0+u.2*1)) : Plane) + ((fderiv ℝ V p u).1) • ((1,0) : Plane) +
    ((V p).2 • ((-Real.cosh p.1*Real.sinh p.1*u.2*1,
      Real.tanh p.1*(u.1*1+u.2*0)) : Plane) + ((fderiv ℝ V p u).2) • ((0,1) : Plane))) : Plane) =
      fderiv ℝ V p u + (-Real.cosh p.1*Real.sinh p.1*u.2*(V p).2,
        Real.tanh p.1*(u.1*(V p).2+u.2*(V p).1)) := by
    apply Prod.ext <;> simp <;> ring
  exact halg

/-- Literal curvature expression of the actual connection, including the actual Lie bracket. -/
def curvature (X Y Z : Plane → Plane) (p : Plane) : Plane :=
  nabla (fun q => nabla Z q (Y q)) p (X p) -
    nabla (fun q => nabla Z q (X q)) p (Y p) -
      nabla Z p (VectorField.mlieBracket P (fun q => X q) (fun q => Y q) p)

/-- Actual curvature on every coordinate tangent triple, derived by iterating the same connection. -/
theorem curvature_constant (p u v w : Plane) :
    curvature (fun _ => u) (fun _ => v) (fun _ => w) p =
      metric p u w • v - metric p v w • u := by
  let G (a b : Plane) (q : Plane) : Plane :=
    (-Real.cosh q.1*Real.sinh q.1*a.2*b.2,
      Real.tanh q.1*(a.1*b.2+a.2*b.1))
  have he (a b : Plane) : (fun q : Plane => nabla (fun _ : Plane => b) q a) = G a b := by
    funext q; exact connection_constant q a b
  have hc := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).cosh
  have hs := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).sinh
  have ht := (ThinPartCollarIntegrals.tanh_derivative p.1).hasFDerivAt.comp p
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
  have hd (a b : Plane) :=
    (((hc.neg.mul hs).mul_const a.2).mul_const b.2).prodMk
      (ht.mul_const (a.1*b.2+a.2*b.1))
  have hd' (a b : Plane) : HasFDerivAt (G a b)
      (((-(Real.cosh p.1 ^ 2 + Real.sinh p.1 ^ 2)*a.2*b.2) •
        ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (((1/Real.cosh p.1 ^ 2)*(a.1*b.2+a.2*b.1)) •
        ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
    convert hd a b using 1 <;> ext z <;> simp [G] <;> ring
  unfold curvature
  rw [he v w,he u w,constant_bracket]
  have hz : nabla (fun _ : Plane => w) p 0 = 0 := by
    unfold nabla; exact map_zero _
  simp only [Pi.zero_apply,hz,sub_zero]
  rw [connection_field (G v w) p u (hd' v w).differentiableAt,
    connection_field (G u w) p v (hd' u w).differentiableAt,
    (hd' v w).fderiv,(hd' u w).fderiv]
  ext <;> simp [G,metric,ThinPartCollarCylinder.metric,Real.tanh_eq_sinh_div_cosh]
  · field_simp [ne_of_gt (Real.cosh_pos p.1)]
    <;> ring
  · field_simp [ne_of_gt (Real.cosh_pos p.1)]
    linear_combination -(u.1*v.2-u.2*v.1)*w.1*(Real.cosh_sq_sub_sinh_sq p.1)

/-- The actual Gram determinant of every pair of coordinate tangent vectors. -/
theorem metric_gram (p u v : Plane) :
    metric p u u*metric p v v-(metric p u v)^2 =
      (Real.cosh p.1)^2*(u.1*v.2-u.2*v.1)^2 := by
  dsimp [metric,ThinPartCollarCylinder.metric]
  ring

/-- Sectional curvature equals -1 for every genuine two-dimensional coordinate tangent basis. -/
theorem sectional_all (p u v : Plane) (h : u.1*v.2-u.2*v.1 ≠ 0) :
    metric p (curvature (fun _ => u) (fun _ => v) (fun _ => v) p) u /
      (metric p u u*metric p v v-(metric p u v)^2) = -1 := by
  rw [curvature_constant]
  have hd : metric p u u*metric p v v-(metric p u v)^2 ≠ 0 := by
    rw [metric_gram]
    exact mul_ne_zero (pow_ne_zero 2 (ne_of_gt (Real.cosh_pos p.1))) (pow_ne_zero 2 h)
  apply (div_eq_iff hd).mpr
  dsimp [metric,ThinPartCollarCylinder.metric]
  simp
  ring

/-- Nonzero coordinate curvature comes from the actual full curvature law. -/
theorem curvature_coordinate (p : Plane) :
    curvature (fun _ => (1,0)) (fun _ => (0,1)) (fun _ => (0,1)) p =
      (-(Real.cosh p.1)^2,0) := by
  rw [curvature_constant]
  change (metric p (1,0) (0,1) • (0,1) - metric p (0,1) (0,1) • (1,0) : Plane) = _
  ext <;> simp [metric,ThinPartCollarCylinder.metric]

/-- Sectional curvature in the full two-dimensional coordinate plane, using its actual Gram denominator. -/
def gaussianCurvature (p : Plane) : ℝ :=
  metric p (curvature (fun _ => (1,0)) (fun _ => (0,1)) (fun _ => (0,1)) p) (1,0) /
    (metric p (1,0) (1,0)*metric p (0,1) (0,1)-(metric p (1,0) (0,1))^2)

theorem gaussianCurvature_eq (p : Plane) : gaussianCurvature p = -1 := by
  rw [gaussianCurvature,curvature_coordinate]
  simp [metric,ThinPartCollarCylinder.metric,ne_of_gt (Real.cosh_pos p.1)]

/-- The curvature density uses the already derived actual Fermi Gram measure coefficient. -/
theorem curvature_density (p : Plane) :
    gaussianCurvature p * ThinPartFermiMetricVolume.density 1 p = -Real.cosh p.1 := by
  rw [gaussianCurvature_eq,ThinPartFermiMetricVolume.density_eq 1 (by norm_num)]
  ring

end Bolza.ThinPartFermiCurvature
