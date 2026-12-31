/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartCurvatureDirections

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartCurvatureThird
open Topology Bundle Filter
open scoped ContDiff Manifold Bundle UpperHalfPlane
open ThinPartFermi ThinPartConnectionTransport ThinPartCurvatureLocality ThinPartCurvatureDirections
local notation "P" => 𝓘(ℝ, Plane)
local instance : RiemannianBundle (fun p : Plane => TangentSpace P p) := ThinPartFermiCurvature.bundle
local instance : IsContMDiffRiemannianBundle P 1 Plane (fun p : Plane => TangentSpace P p) :=
  ⟨ThinPartFermiCurvature.metricMap,ThinPartFermiCurvature.smoothMetric.contMDiff.of_le (by simp),
    fun _ _ _ => rfl⟩

/-- Coordinate differentiability reconstructs the actual tangent-bundle section. -/
theorem section_differentiable (Z : Plane → Plane) (p : Plane)
    (hZ : DifferentiableAt ℝ Z p) :
    MDifferentiableAt P (P).tangent (fun q => (⟨q,Z q⟩ : TangentBundle P Plane)) p := by
  apply (mdifferentiableAt_totalSpace P _).mpr
  refine ⟨mdifferentiableAt_id,?_⟩
  convert! hZ.mdifferentiableAt with q
  simp

/-- C2 coordinates prove the actual inner connection-output admission for any differentiable direction. -/
theorem output_regular (Z X : Plane → Plane) (p : Plane)
    (hZ : ContDiffAt ℝ 2 Z p) (hX : DifferentiableAt ℝ X p) :
    DifferentiableAt ℝ (fun q => connection Plane Z q (X q)) p := by
  have hz := (hZ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he : (fun q => connection Plane Z q (X q)) =ᶠ[𝓝 p]
      (fun q : Plane => fderiv ℝ Z q (X q) +
        (-Real.cosh q.1*Real.sinh q.1*(X q).2*(Z q).2,
          Real.tanh q.1*((X q).1*(Z q).2+(X q).2*(Z q).1))) := by
    filter_upwards [hZ.eventually (by norm_num)] with q hq
    exact ThinPartFermiCurvature.connection_field Z q (X q) (hq.differentiableAt (by norm_num))
  have hd := hZ.differentiableAt (by norm_num)
  have ht := (ThinPartCollarIntegrals.tanh_derivative p.1).differentiableAt.comp p differentiableAt_fst
  apply DifferentiableAt.congr_of_eventuallyEq _ he
  exact (hz.clm_apply hX).add
    (((((differentiableAt_fst.cosh.neg.mul differentiableAt_fst.sinh).mul hX.snd).mul hd.snd)).prodMk
      (ht.mul ((hX.fst.mul hd.snd).add (hX.snd.mul hd.fst))))

/-- Additivity in the third slot on its proved C2 iterated domain. -/
theorem add_third (X Y Z W : Plane → Plane) (p : Plane)
    (hX : DifferentiableAt ℝ X p) (hY : DifferentiableAt ℝ Y p)
    (hZ : ContDiffAt ℝ 2 Z p) (hW : ContDiffAt ℝ 2 W p) :
    curvature Plane X Y (Z + W) p = curvature Plane X Y Z p + curvature Plane X Y W p := by
  have he (V : Plane → Plane) :
      (fun q => connection Plane (Z + W) q (V q)) =ᶠ[𝓝 p]
        ((fun q => connection Plane Z q (V q)) + (fun q => connection Plane W q (V q))) := by
    filter_upwards [hZ.eventually (by norm_num),hW.eventually (by norm_num)] with q hz hw
    exact congrArg (fun L => L (V q)) ((connection Plane).isCovariantDerivativeOnUniv.add
      (section_differentiable Z q (hz.differentiableAt (by norm_num)))
      (section_differentiable W q (hw.differentiableAt (by norm_num))))
  have hz (V : Plane → Plane) (hv : DifferentiableAt ℝ V p) :=
    section_differentiable _ p (output_regular Z V p hZ hv)
  have hw (V : Plane → Plane) (hv : DifferentiableAt ℝ V p) :=
    section_differentiable _ p (output_regular W V p hW hv)
  have hc := (connection Plane).isCovariantDerivativeOnUniv
  have hy := connection_germ (mdifferentiableAt_add_section (hz Y hY) (hw Y hY)) (he Y).symm
  have hx := connection_germ (mdifferentiableAt_add_section (hz X hX) (hw X hX)) (he X).symm
  unfold curvature
  erw [← hy,← hx,hc.add (hz Y hY) (hw Y hY),hc.add (hz X hX) (hw X hX),
    hc.add (section_differentiable Z p (hZ.differentiableAt (by norm_num)))
      (section_differentiable W p (hW.differentiableAt (by norm_num)))]
  simp only [add_apply]
  abel

/-- Scalar Hessian cancellation is applied to the actual manifold bracket in this atlas. -/
theorem scalar_bracket (a : Plane → ℝ) (X Y : Plane → Plane) (p : Plane)
    (ha : ContDiffAt ℝ 2 a p) (hX : DifferentiableAt ℝ X p) (hY : DifferentiableAt ℝ Y p) :
    fderiv ℝ a p (VectorField.mlieBracket P X Y p) =
      fderiv ℝ (fun q => fderiv ℝ a q (Y q)) p (X p) -
        fderiv ℝ (fun q => fderiv ℝ a q (X q)) p (Y p) := by
  rw [← VectorField.mlieBracketWithin_univ,VectorField.mlieBracketWithin_eq_lieBracketWithin]
  simpa only [VectorField.lieBracketWithin_univ] using
    VectorField.fderiv_apply_lieBracket ha (by norm_num) hX hY

/-- A C2 scalar times a constant third field has no scalar-derivative curvature contribution. -/
theorem smul_constant_third (a : Plane → ℝ) (X Y : Plane → Plane) (p w : Plane)
    (ha : ContDiffAt ℝ 2 a p) (hX : DifferentiableAt ℝ X p) (hY : DifferentiableAt ℝ Y p) :
    curvature Plane X Y (fun q => a q • w) p = a p • curvature Plane X Y (fun _ => w) p := by
  let Z : (q : Plane) → TangentSpace P q := fun _ => w
  let L (V : Plane → Plane) : (q : Plane) → TangentSpace P q := fun q => connection Plane Z q (V q)
  let d (V : Plane → Plane) : Plane → ℝ := fun q => fderiv ℝ a q (V q)
  have hz := (ThinPartFermiCurvature.constant_regular w).mdifferentiable (by simp)
  have hd (V : Plane → Plane) (hv : DifferentiableAt ℝ V p) : DifferentiableAt ℝ (d V) p :=
    ((ha.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply hv
  have hL (V : Plane → Plane) (hv : DifferentiableAt ℝ V p) :=
    fermi_output_regular w V p (section_differentiable V p hv)
  have hc := (connection Plane).isCovariantDerivativeOnUniv
  have he (V : Plane → Plane) :
      (fun q => connection Plane (fun r => a r • w) q (V q)) =ᶠ[𝓝 p]
        (a • L V + d V • Z) := by
    filter_upwards [ha.eventually (by norm_num)] with q hq
    have hl := congrArg (fun T => T (V q)) (hc.leibniz (hz q)
      (hq.differentiableAt (by norm_num)).mdifferentiableAt)
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply,mvfderiv_eq_fderiv,ContinuousLinearMap.comp_apply] at hl
    let c : Plane := connection Plane Z q (V q)
    change @Eq Plane (connection Plane (fun r => a r • w) q (V q))
      (a q • c + fderiv ℝ a q (V q) • w) at hl
    exact hl
  have ho (V : Plane → Plane) (hv : DifferentiableAt ℝ V p) :
      connection Plane (fun q => connection Plane (fun r => a r • w) q (V q)) p =
        connection Plane (a • L V + d V • Z) p := by
    exact (connection_germ
      (mdifferentiableAt_add_section
        ((ha.differentiableAt (by norm_num)).mdifferentiableAt.fun_smul_section (hL V hv))
        ((hd V hv).mdifferentiableAt.fun_smul_section (hz p))) (he V).symm).symm
  unfold curvature
  erw [ho Y hY,ho X hX,
    hc.add ((ha.differentiableAt (by norm_num)).mdifferentiableAt.fun_smul_section (hL Y hY))
      ((hd Y hY).mdifferentiableAt.fun_smul_section (hz p)),
    hc.add ((ha.differentiableAt (by norm_num)).mdifferentiableAt.fun_smul_section (hL X hX))
      ((hd X hX).mdifferentiableAt.fun_smul_section (hz p)),
    hc.leibniz (hL Y hY) (ha.differentiableAt (by norm_num)).mdifferentiableAt,
    hc.leibniz (hz p) (hd Y hY).mdifferentiableAt,
    hc.leibniz (hL X hX) (ha.differentiableAt (by norm_num)).mdifferentiableAt,
    hc.leibniz (hz p) (hd X hX).mdifferentiableAt]
  have hlast := (he (VectorField.mlieBracket P X Y)).self_of_nhds
  dsimp only [Pi.add_apply,Pi.smul_apply] at hlast
  erw [hlast]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, mvfderiv_eq_fderiv]
  let U : Plane := connection Plane (L Y) p (X p)
  let V : Plane := connection Plane (L X) p (Y p)
  let A : Plane := L X p
  let B : Plane := L Y p
  let C : Plane := connection Plane Z p (VectorField.mlieBracket P X Y p)
  change a p • U + d X p • B +
    (d Y p • A + fderiv ℝ (d Y) p (X p) • w) -
    (a p • V + d Y p • A + (d X p • B + fderiv ℝ (d X) p (Y p) • w)) -
    (a p • C + d (VectorField.mlieBracket P X Y) p • w) = a p • (U - V - C)
  have hb := scalar_bracket a X Y p ha hX hY
  change d (VectorField.mlieBracket P X Y) p = _ at hb
  rw [hb]
  module

/-- The actual curvature for every C2 third extension and differentiable first/second fields. -/
theorem fermi_all_fields (X Y Z : Plane → Plane) (p : Plane)
    (hX : DifferentiableAt ℝ X p) (hY : DifferentiableAt ℝ Y p)
    (hZ : ContDiffAt ℝ 2 Z p) :
    curvature Plane X Y Z p = ThinPartFermiCurvature.metric p (X p) (Z p) • Y p -
      ThinPartFermiCurvature.metric p (Y p) (Z p) • X p := by
  let a : Plane → ℝ := fun q => (Z q).1
  let b : Plane → ℝ := fun q => (Z q).2
  have ha : ContDiffAt ℝ 2 a p := hZ.fst
  have hb : ContDiffAt ℝ 2 b p := hZ.snd
  have he : Z = (fun q => a q • ((1,0) : Plane)) + (fun q => b q • ((0,1) : Plane)) := by
    funext q
    apply Prod.ext <;> simp [a,b]
  erw [he,add_third X Y _ _ p hX hY (ha.smul contDiffAt_const) (hb.smul contDiffAt_const),
    smul_constant_third a X Y p (1,0) ha hX hY,smul_constant_third b X Y p (0,1) hb hX hY]
  erw [fermi_curvature,fermi_curvature,
    fermi_arbitrary_directions X Y p (1,0) (section_differentiable X p hX) (section_differentiable Y p hY),
    fermi_arbitrary_directions X Y p (0,1) (section_differentiable X p hX) (section_differentiable Y p hY)]
  have halg (u v z : Plane) (c : ℝ) :
      z.1 • (u.1 • v - v.1 • u) + z.2 • ((c^2*u.2) • v - (c^2*v.2) • u) =
        (u.1*z.1+c^2*u.2*z.2) • v - (v.1*z.1+c^2*v.2*z.2) • u := by
    apply Prod.ext <;> simp <;> ring
  convert! halg (X p) (Y p) (Z p) (Real.cosh p.1) using 1 <;>
    first | rfl | (simp [a,b,ThinPartFermiCurvature.metric,ThinPartCollarCylinder.metric] <;> ring)

/-- C2 third extensions with the same point value give exactly the same actual iterated curvature. -/
theorem third_pointwise (X Y Z W : Plane → Plane) (p : Plane)
    (hX : DifferentiableAt ℝ X p) (hY : DifferentiableAt ℝ Y p)
    (hZ : ContDiffAt ℝ 2 Z p) (hW : ContDiffAt ℝ 2 W p) (he : Z p = W p) :
    curvature Plane X Y Z p = curvature Plane X Y W p := by
  rw [fermi_all_fields X Y Z p hX hY hZ,fermi_all_fields X Y W p hX hY hW,he]

section Target
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [RiemannianBundle (fun q : M => TangentSpace P q)]
    [IsContMDiffRiemannianBundle P 1 Plane (fun q : M => TangentSpace P q)]
variable (f : Plane → M) (sm : IsLocalDiffeomorph P P ω f)
    (hg : ∀ (p : Plane) (u v : TangentSpace P p),
      inner ℝ (mfderiv P P f p u) (mfderiv P P f p v) = inner ℝ u v)
include sm hg

/-- Actual C2 pullback coordinates prove every target inner-output admission by inverse descent. -/
theorem target_output_regular (p : Plane) (Z X : (q : M) → TangentSpace P q)
    (hZ : ∀ᶠ q in 𝓝 (f p), MDifferentiableAt P (P).tangent
      (fun r => (⟨r,Z r⟩ : TangentBundle P M)) q)
    (hZ2 : ContDiffAt ℝ 2 (VectorField.mpullback P P f Z) p)
    (hX : MDifferentiableAt P (P).tangent
      (fun q => (⟨q,X q⟩ : TangentBundle P M)) (f p)) :
    MDifferentiableAt P (P).tangent
      (fun q => (⟨q,connection M Z q (X q)⟩ : TangentBundle P M)) (f p) := by
  have he : VectorField.mpullback P P f (fun q => connection M Z q (X q)) =ᶠ[𝓝 p]
      (fun q => connection Plane (VectorField.mpullback P P f Z) q
        (VectorField.mpullback P P f X q)) := by
    filter_upwards [((sm.mdifferentiable (by simp) p).continuousAt).eventually hZ] with q hz
    exact connection_direction f sm hg Z q (X (f q)) hz
  have hpX := hX.mpullback_vectorField (sm.contMDiff p)
    (sm.isInvertible_mfderiv (by simp) p) (by simp)
  apply pullback_regular_descend f sm p (fun q => connection M Z q (X q))
  apply (section_differentiable _ p (output_regular _ _ p hZ2
    (coordinate_field_differentiable _ p hpX))).congr_of_eventuallyEq
  exact he.mono (fun q hq => by dsimp only; rw [hq])

/-- Arbitrary admitted local third extensions have the intrinsic constant-curvature formula.
The C2 condition is on literal covering coordinates, and both output derivatives are proved. -/
theorem target_all_fields (p : Plane) (X Y Z : (q : M) → TangentSpace P q)
    (hX : MDifferentiableAt P (P).tangent (fun q => (⟨q,X q⟩ : TangentBundle P M)) (f p))
    (hY : MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P M)) (f p))
    (hZ : ∀ᶠ q in 𝓝 (f p), MDifferentiableAt P (P).tangent
      (fun r => (⟨r,Z r⟩ : TangentBundle P M)) q)
    (hZ2 : ContDiffAt ℝ 2 (VectorField.mpullback P P f Z) p) :
    curvature M X Y Z (f p) =
      inner ℝ (X (f p)) (Z (f p)) • Y (f p) -
        inner ℝ (Y (f p)) (Z (f p)) • X (f p) := by
  let u : Plane := (mfderiv P P f p).inverse (X (f p))
  let v : Plane := (mfderiv P P f p).inverse (Y (f p))
  let A := localFrame f sm p u
  let B := localFrame f sm p v
  have hA := (localFrame_regular f sm p u).mdifferentiableAt (by simp)
  have hB := (localFrame_regular f sm p v).mdifferentiableAt (by simp)
  have ea : A (f p) = X (f p) := (localFrame_value f sm p u).trans
    ((sm.isInvertible_mfderiv (by simp) p).self_apply_inverse _)
  have eb : B (f p) = Y (f p) := (localFrame_value f sm p v).trans
    ((sm.isInvertible_mfderiv (by simp) p).self_apply_inverse _)
  rw [directions_pointwise X Y A B Z (f p)
    (fun V hV => target_output_regular f sm hg p Z V hZ hZ2 hV) hX hY hA hB ea.symm eb.symm]
  have hn := curvature_natural_local f sm hg A B Z p
    ((localFrame_regular_near f sm p u).mono (fun _ h => h.mdifferentiableAt (by simp)))
    ((localFrame_regular_near f sm p v).mono (fun _ h => h.mdifferentiableAt (by simp))) hZ
    (target_output_regular f sm hg p Z B hZ hZ2 hB)
    (target_output_regular f sm hg p Z A hZ hZ2 hA)
  have hpA := hA.mpullback_vectorField (sm.contMDiff p)
    (sm.isInvertible_mfderiv (by simp) p) (by simp)
  have hpB := hB.mpullback_vectorField (sm.contMDiff p)
    (sm.isInvertible_mfderiv (by simp) p) (by simp)
  have he := pullback_forward f sm (curvature M A B Z) p
  rw [hn,fermi_all_fields _ _ _ p (coordinate_field_differentiable _ p hpA)
    (coordinate_field_differentiable _ p hpB) hZ2,map_sub,map_smul,map_smul,
    ← ThinPartFermiCurvature.installed_inner,
    ← ThinPartFermiCurvature.installed_inner,
    pullback_inner f sm hg,pullback_inner f sm hg,pullback_forward f sm,pullback_forward f sm] at he
  dsimp only [A] at ea
  dsimp only [B] at eb
  rw [← he,ea,eb]

omit hg in
/-- An actual C2 target tangent section has C2 coordinates under the analytic differential map. -/
theorem pullback_C2 (p : Plane) (Z : (q : M) → TangentSpace P q)
    (hZ : ContMDiffAt P (P).tangent 2
      (fun q => (⟨q,Z q⟩ : TangentBundle P M)) (f p)) :
    ContDiffAt ℝ 2 (VectorField.mpullback P P f Z) p := by
  exact contMDiffAt_vectorSpace_iff_contDiffAt.mp
    (hZ.mpullback_vectorField_preimage (sm.contMDiff p)
      (sm.isInvertible_mfderiv (by simp) p) (by simp))

omit sm hg in
/-- Finite C2 regularity supplies actual neighborhood differentiability of the entire section. -/
theorem C2_regular_near (p : Plane) (Z : (q : M) → TangentSpace P q)
    (hZ : ContMDiffAt P (P).tangent 2
      (fun q => (⟨q,Z q⟩ : TangentBundle P M)) (f p)) :
    ∀ᶠ q in 𝓝 (f p), MDifferentiableAt P (P).tangent
      (fun r => (⟨r,Z r⟩ : TangentBundle P M)) q := by
  exact ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hZ).mono
    (fun _ h => h.mdifferentiableAt (by norm_num))

/-- Intrinsic curvature for arbitrary C2 third sections, with all neighborhood/output admission derived. -/
theorem target_C2_fields (p : Plane) (X Y Z : (q : M) → TangentSpace P q)
    (hX : MDifferentiableAt P (P).tangent (fun q => (⟨q,X q⟩ : TangentBundle P M)) (f p))
    (hY : MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P M)) (f p))
    (hZ : ContMDiffAt P (P).tangent 2 (fun q => (⟨q,Z q⟩ : TangentBundle P M)) (f p)) :
    curvature M X Y Z (f p) =
      inner ℝ (X (f p)) (Z (f p)) • Y (f p) -
        inner ℝ (Y (f p)) (Z (f p)) • X (f p) :=
  target_all_fields f sm hg p X Y Z hX hY (C2_regular_near f p Z hZ)
    (pullback_C2 f sm p Z hZ)

/-- Third-slot independence for arbitrary C2 target sections, preserving the full iterated operator. -/
theorem target_third_pointwise (p : Plane) (X Y Z W : (q : M) → TangentSpace P q)
    (hX : MDifferentiableAt P (P).tangent (fun q => (⟨q,X q⟩ : TangentBundle P M)) (f p))
    (hY : MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P M)) (f p))
    (hZ2 : ContMDiffAt P (P).tangent 2 (fun q => (⟨q,Z q⟩ : TangentBundle P M)) (f p))
    (hW2 : ContMDiffAt P (P).tangent 2 (fun q => (⟨q,W q⟩ : TangentBundle P M)) (f p))
    (he : Z (f p) = W (f p)) : curvature M X Y Z (f p) = curvature M X Y W (f p) := by
  rw [target_C2_fields f sm hg p X Y Z hX hY hZ2,
    target_C2_fields f sm hg p X Y W hX hY hW2,he]

/-- Sectional value minus one for arbitrary admitted local C2 extensions and actual tangent Gram denominator. -/
theorem target_sectional_C2 (p : Plane) (X Y : (q : M) → TangentSpace P q)
    (hX : MDifferentiableAt P (P).tangent (fun q => (⟨q,X q⟩ : TangentBundle P M)) (f p))
    (hY : ContMDiffAt P (P).tangent 2 (fun q => (⟨q,Y q⟩ : TangentBundle P M)) (f p))
    (hgram : inner ℝ (X (f p)) (X (f p)) * inner ℝ (Y (f p)) (Y (f p)) -
      (inner ℝ (X (f p)) (Y (f p)))^2 ≠ 0) :
    inner ℝ (curvature M X Y Y (f p)) (X (f p)) /
      (inner ℝ (X (f p)) (X (f p)) * inner ℝ (Y (f p)) (Y (f p)) -
        (inner ℝ (X (f p)) (Y (f p)))^2) = -1 := by
  rw [target_C2_fields f sm hg p X Y Y hX (hY.mdifferentiableAt (by norm_num)) hY]
  simp only [inner_sub_left,real_inner_smul_left]
  have hxy : inner ℝ (Y (f p)) (X (f p)) = inner ℝ (X (f p)) (Y (f p)) := real_inner_comm _ _
  rw [hxy]
  apply (div_eq_iff hgram).mpr
  ring

end Target

/-- A nonconstant C2 third field gives nonzero actual iterated curvature. -/
theorem nonconstant_instance :
    curvature Plane (fun _ => (1,0)) (fun _ => (0,1)) (fun q => q) (1,0) = (0,1) ∧
      (fun q : Plane => q) (0,0) ≠ (fun q : Plane => q) (1,0) := by
  constructor
  · erw [fermi_all_fields (fun _ => (1,0)) (fun _ => (0,1)) (fun q => q) (1,0)
      (differentiableAt_const _) (differentiableAt_const _) contDiffAt_id]
    simp [ThinPartFermiCurvature.metric,ThinPartCollarCylinder.metric]
  · norm_num

section Native
open ThinPartEmbeddedCollar ThinPartAmbientCharts
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)

/-- Entire installed native quotients have the intrinsic formula for arbitrary admitted C2 third sections. -/
theorem native_all_fields :
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
    ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun q : Ambient Γ => TangentSpace P q) :=
    letI := ThinPartAmbientMetric.analytic_bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  ∀ (p : Plane) (X Y Z : (q : Ambient Γ) → TangentSpace P q),
    MDifferentiableAt P (P).tangent (fun q => (⟨q,X q⟩ : TangentBundle P (Ambient Γ))) (projection Γ p) →
    MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P (Ambient Γ))) (projection Γ p) →
    ContMDiffAt P (P).tangent 2
      (fun q => (⟨q,Z q⟩ : TangentBundle P (Ambient Γ))) (projection Γ p) →
    curvature (Ambient Γ) X Y Z (projection Γ p) =
      inner ℝ (X (projection Γ p)) (Z (projection Γ p)) • Y (projection Γ p) -
        inner ℝ (Y (projection Γ p)) (Z (projection Γ p)) • X (projection Γ p) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
    ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun q : Ambient Γ => TangentSpace P q) :=
    letI := ThinPartAmbientMetric.analytic_bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  intro p X Y Z hX hY hZ2
  exact target_C2_fields (projection Γ) (projection_localDiffeomorph Γ h)
    (fun p u v => (projection_metric Γ h p u v).trans
      (ThinPartFermiCurvature.installed_inner p u v).symm) p X Y Z hX hY hZ2

end Native
section Original
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [RiemannianBundle (fun q : M => TangentSpace P q)]
    [IsContMDiffRiemannianBundle P 1 Plane (fun q : M => TangentSpace P q)]
variable (pr : ℍ → M) (sm : IsLocalDiffeomorph 𝓘(ℝ,ℂ) P ω pr)
    (hg : ∀ (z : ℍ) (u v : TangentSpace 𝓘(ℝ,ℂ) z),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) P pr z u) (mfderiv 𝓘(ℝ,ℂ) P pr z v) =
        upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v))
include sm hg
/-- The literal original covering atlas has the same full admitted C2 curvature formula. -/
theorem source_all_fields (p : Plane) (X Y Z : (q : M) → TangentSpace P q)
    (hX : MDifferentiableAt P (P).tangent (fun q => (⟨q,X q⟩ : TangentBundle P M)) (pr (lift 1 p)))
    (hY : MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P M)) (pr (lift 1 p)))
    (hZ2 : ContMDiffAt P (P).tangent 2
      (fun q => (⟨q,Z q⟩ : TangentBundle P M)) (pr (lift 1 p))) :
    curvature M X Y Z (pr (lift 1 p)) =
      inner ℝ (X (pr (lift 1 p))) (Z (pr (lift 1 p))) • Y (pr (lift 1 p)) -
        inner ℝ (Y (pr (lift 1 p))) (Z (pr (lift 1 p))) • X (pr (lift 1 p)) := by
  exact target_C2_fields (pr ∘ lift 1) (sourceProjection_local pr sm)
    (fun p u v => (sourceProjection_metric pr sm hg p u v).trans
      (ThinPartFermiCurvature.installed_inner p u v).symm) p X Y Z hX hY hZ2

end Original

end Bolza.ThinPartCurvatureThird
