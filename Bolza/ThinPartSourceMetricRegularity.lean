/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartCurvatureThird

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartSourceMetricRegularity
open Topology Bundle Filter
open scoped ContDiff Manifold Bundle UpperHalfPlane
open ThinPartFermi
local notation "P" => 𝓘(ℝ, Plane)
local notation "B" => Plane →L[ℝ] Plane →L[ℝ] ℝ

section CoordinateMaps
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold P ω M]

/-- Smooth coordinate forms remain smooth after precomposition with both actual differentials. -/
theorem bilinear_composition_regular (G : M → B) (L : M → Plane →L[ℝ] Plane) (q : M)
    (hG : ContMDiffAt P 𝓘(ℝ,B) ω G q)
    (hL : ContMDiffAt P 𝓘(ℝ,Plane →L[ℝ] Plane) ω L q) :
    ContMDiffAt P 𝓘(ℝ,B) ω (fun y => (G y).bilinearComp (L y) (L y)) q := by
  have hF : ContDiff ℝ ω (fun b : B => b.flip) := by
    apply IsBoundedLinearMap.contDiff
    refine { map_add := ContinuousLinearMap.flip_add
             map_smul := ContinuousLinearMap.flip_smul
             bound := ⟨1,by norm_num,?_⟩ }
    intro b
    simpa only [ContinuousLinearMap.opNorm_flip,one_mul] using (le_rfl : ‖b‖ ≤ ‖b‖)
  have hflip {H : M → B} (hH : ContMDiffAt P 𝓘(ℝ,B) ω H q) :
      ContMDiffAt P 𝓘(ℝ,B) ω (fun y => (H y).flip) q := by
    exact (hF.contMDiff _).comp q hH
  exact hflip ((hflip (hG.clm_comp hL)).clm_comp hL)

end CoordinateMaps

section OriginalMetric
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [RiemannianBundle (fun q : M => TangentSpace P q)]

/-- The installed original inner product, evaluated in the literal model fiber. -/
def pairing (q : M) (u v : Plane) : ℝ := @inner ℝ (TangentSpace P q) _ u v

/-- The installed original metric as an actual bilinear section, before proving regularity. -/
def form (q : M) : TangentSpace P q →L[ℝ] TangentSpace P q →L[ℝ] ℝ := innerSL ℝ

theorem form_apply (q : M) (u v : TangentSpace P q) : form q u v = inner ℝ u v := rfl

/-- The actual inner Hom-bundle inverse trivialization acts by precomposition. -/
theorem dual_trivialization (q0 q : M) (hq : q ∈ (chartAt Plane q0).source)
    (L : Plane →L[ℝ] ℝ) (v : Plane) :
    ((trivializationAt (Plane →L[ℝ] ℝ) (fun q : M => TangentSpace P q →L[ℝ] ℝ) q0).continuousLinearMapAt ℝ q L) v =
      L ((trivializationAt Plane (TangentSpace P : M → Type _) q0).symmL ℝ q v) := by
  have hb : q ∈ (trivializationAt (Plane →L[ℝ] ℝ)
      (fun q : M => TangentSpace P q →L[ℝ] ℝ) q0).baseSet := ⟨hq,Set.mem_univ q⟩
  rw [Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hb]
  simp [hom_trivializationAt_apply,ContinuousLinearMap.inCoordinates]
  rfl

/-- Both actual Hom-bundle coordinates evaluate the installed original inner product. -/
theorem form_coordinates_apply (q0 q : M) (hq : q ∈ (chartAt Plane q0).source) (u v : Plane) :
    (trivializationAt B
      (fun q : M => TangentSpace P q →L[ℝ] TangentSpace P q →L[ℝ] ℝ) q0
        ⟨q,form q⟩).2 u v =
      pairing q ((trivializationAt Plane (TangentSpace P : M → Type _) q0).symmL ℝ q u)
        ((trivializationAt Plane (TangentSpace P : M → Type _) q0).symmL ℝ q v) := by
  simp only [hom_trivializationAt_apply,ContinuousLinearMap.inCoordinates,ContinuousLinearMap.comp_apply]
  rw [dual_trivialization q0 q hq]
  rfl


variable (f : Plane → M) (sm : IsLocalDiffeomorph P P ω f)
    (hm : ∀ (p u v : Plane), pairing (f p) (mfderiv P P f p u) (mfderiv P P f p v) =
      ThinPartFermiCurvature.metric p u v)
include sm hm

/-- Differentiated original inverse identities derive the inverse metric law on an actual neighborhood. -/
theorem inverse_pairing (p : Plane) :
    let g := (sm p).localInverse
    ∀ᶠ q in 𝓝 (f p), ∀ u v : Plane,
      pairing q u v = ThinPartFermiCurvature.metric (g q)
        (mfderiv P P g q u) (mfderiv P P g q v) := by
  let g := (sm p).localInverse
  have hr : f ∘ g =ᶠ[𝓝 (f p)] id := (sm p).localInverse_eventuallyEq_right
  filter_upwards [hr.eventuallyEq_nhds,
    (sm p).localInverse.open_source.mem_nhds (sm p).localInverse_mem_source] with q he hq
  have hgd := (sm p).localInverse.isLocalDiffeomorphAt P P ω hq
  have hd := he.mfderiv_eq (I := P) (I' := P)
  rw [mfderiv_comp q (sm.mdifferentiable (by simp) (g q))
    (hgd.mdifferentiableAt (by simp)),mfderiv_id] at hd
  have hi (u : Plane) : mfderiv P P f (g q) (mfderiv P P g q u) = u := by
    exact congrArg (fun L : Plane →L[ℝ] Plane => L u) hd
  intro u v
  have h := hm (g q) (mfderiv P P g q u) (mfderiv P P g q v)
  rw [hi u,hi v] at h
  rw [show f (g q) = q from he.self_of_nhds] at h
  exact h

omit sm hm in
/-- The actual differential's tangent-coordinate representation uses the original source trivialization. -/
theorem inverse_coordinates_apply (g : M → Plane) (q0 q : M) (u : Plane) :
    inTangentCoordinates P P id g (mfderiv P P g) q0 q u =
      mfderiv P P g q ((trivializationAt Plane (TangentSpace P : M → Type _) q0).symmL ℝ q u) := by
  simp only [inTangentCoordinates,ContinuousLinearMap.inCoordinates,Function.id_def,
    ContinuousLinearMap.comp_apply,TangentBundle.continuousLinearMapAt_model_space]
  rfl

/-- Original metric coordinates are the actual Fermi form composed with the literal inverse differential. -/
theorem form_coordinates_germ (p : Plane) :
    let g := (sm p).localInverse
    let L := inTangentCoordinates P P id g (mfderiv P P g) (f p)
    (fun q : M => (trivializationAt B
      (fun q : M => TangentSpace P q →L[ℝ] TangentSpace P q →L[ℝ] ℝ) (f p)
        ⟨q,form q⟩).2) =ᶠ[𝓝 (f p)]
      (fun q => (ThinPartFermiRiemannian.modelForm 1 (g q).1).bilinearComp (L q) (L q)) := by
  let g := (sm p).localInverse
  let L := inTangentCoordinates P P id g (mfderiv P P g) (f p)
  filter_upwards [inverse_pairing f sm hm p,
    (chartAt Plane (f p)).open_source.mem_nhds (mem_chart_source Plane (f p))] with q hi hq
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rw [form_coordinates_apply (f p) q hq]
  rw [hi,ContinuousLinearMap.bilinearComp_apply,ThinPartFermiRiemannian.modelForm_apply]
  rw [inverse_coordinates_apply,inverse_coordinates_apply]
  rfl

/-- Analytic regularity of the actual original bilinear metric section at every covered point. -/
theorem form_regular_at (p : Plane) :
    ContMDiffAt P ((P).prod 𝓘(ℝ,B)) ω
      (fun q : M => TotalSpace.mk' B q (form q)) (f p) := by
  rw [contMDiffAt_section_iff]
  let g := (sm p).localInverse
  have hg : ContMDiffAt P P ω g (f p) := (sm p).contMDiffAt_localInverse
  have hL := hg.mfderiv_const (m := ω) (by simp)
  have hG : ContMDiffAt P 𝓘(ℝ,B) ω
      (fun q => ThinPartFermiRiemannian.modelForm 1 (g q).1) (f p) :=
    ((ThinPartFermiRiemannian.modelForm_analytic 1).contMDiff _).comp (f p)
      ((contDiff_fst.contMDiff _).comp (f p) hg)
  apply (bilinear_composition_regular _ _ (f p) hG hL).congr_of_eventuallyEq
  exact form_coordinates_germ f sm hm p

/-- Surjectivity gives the original metric's actual global analytic bilinear section. -/
theorem form_regular (sf : Function.Surjective f) :
    ContMDiff P ((P).prod 𝓘(ℝ,B)) ω (fun q : M => TotalSpace.mk' B q (form q)) := by
  intro q
  obtain ⟨p,rfl⟩ := sf q
  exact form_regular_at f sm hm p

/-- The installed original Riemannian metric is analytic; no prior C1 metric premise is used. -/
theorem analytic_bundle (sf : Function.Surjective f) :
    IsContMDiffRiemannianBundle P ω Plane (fun q : M => TangentSpace P q) :=
  ⟨form,form_regular f sm hm sf,fun q u v => (form_apply q u v).symm⟩

end OriginalMetric
section Cover
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [RiemannianBundle (fun q : M => TangentSpace P q)]
variable (pr : ℍ → M) (sm : IsLocalDiffeomorph 𝓘(ℝ,ℂ) P ω pr)
    (hg : ∀ (z : ℍ) (u v : TangentSpace 𝓘(ℝ,ℂ) z),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) P pr z u) (mfderiv 𝓘(ℝ,ℂ) P pr z v) =
        upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v))
include sm

/-- The actual covering's Fermi-coordinate local inverses require no metric regularity class. -/
theorem cover_local : IsLocalDiffeomorph P P ω (pr ∘ lift 1) := by
  let d : Diffeomorph P 𝓘(ℝ,ℂ) Plane ℍ ω :=
    { toEquiv := (ThinPartFermi.homeomorph 1 one_ne_zero).toEquiv
      contMDiff_toFun := ThinPartFermiCovering.lift_analytic 1
      contMDiff_invFun := ThinPartFermiCovering.inverse_analytic 1 }
  intro p
  exact (d.isLocalDiffeomorph p).comp P M (sm (lift 1 p))

include hg
/-- The literal covering metric law is sufficient before any original metric C1 class is installed. -/
theorem cover_pairing (p u v : Plane) :
    pairing ((pr ∘ lift 1) p) (mfderiv P P (pr ∘ lift 1) p u)
      (mfderiv P P (pr ∘ lift 1) p v) = ThinPartFermiCurvature.metric p u v := by
  unfold pairing
  have hf := mfderiv_comp p ((sm.mdifferentiable (by simp)) _)
    ((ThinPartFermiCovering.lift_analytic 1).mdifferentiable (by simp) p)
  rw [hf]
  change inner ℝ (mfderiv 𝓘(ℝ,ℂ) P pr (lift 1 p) (mfderiv P 𝓘(ℝ,ℂ) (lift 1) p u))
    (mfderiv 𝓘(ℝ,ℂ) P pr (lift 1 p) (mfderiv P 𝓘(ℝ,ℂ) (lift 1) p v)) = _
  rw [hg]
  change upperMetric (lift 1 p)
    (ThinPartFermiCovering.realTangent (lift 1 p) (ThinPartFermiCovering.liftTangent 1 p u))
    (ThinPartFermiCovering.realTangent (lift 1 p) (ThinPartFermiCovering.liftTangent 1 p v)) = _
  rw [ThinPartFermiCovering.lift_realTangent,ThinPartFermiCovering.lift_realTangent,
    ← ThinPartFermi.actual_fderiv]
  exact (ThinPartFermiCurvature.metric_native p u v).symm

/-- The whole original metric is analytic, derived solely from the actual surjective analytic-isometric cover. -/
theorem source_analytic_bundle (sp : Function.Surjective pr) :
    IsContMDiffRiemannianBundle P ω Plane (fun q : M => TangentSpace P q) := by
  have sf : Function.Surjective (pr ∘ lift 1) :=
    sp.comp (ThinPartFermi.homeomorph 1 one_ne_zero).surjective
  exact analytic_bundle (pr ∘ lift 1) (cover_local pr sm) (cover_pairing pr sm hg) sf

/-- Actual C2 source curvature with the original metric's formerly separate C1 premise derived. -/
theorem source_curvature (sp : Function.Surjective pr) :
    letI := source_analytic_bundle pr sm hg sp
    ∀ (p : Plane) (X Y Z : (q : M) → TangentSpace P q),
      MDifferentiableAt P (P).tangent (fun q => (⟨q,X q⟩ : TangentBundle P M)) (pr (lift 1 p)) →
      MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P M)) (pr (lift 1 p)) →
      ContMDiffAt P (P).tangent 2 (fun q => (⟨q,Z q⟩ : TangentBundle P M)) (pr (lift 1 p)) →
      ThinPartConnectionTransport.curvature M X Y Z (pr (lift 1 p)) =
        inner ℝ (X (pr (lift 1 p))) (Z (pr (lift 1 p))) • Y (pr (lift 1 p)) -
          inner ℝ (Y (pr (lift 1 p))) (Z (pr (lift 1 p))) • X (pr (lift 1 p)) := by
  letI := source_analytic_bundle pr sm hg sp
  intro p X Y Z hX hY hZ
  exact ThinPartCurvatureThird.source_all_fields pr sm hg p X Y Z hX hY hZ

/-- Actual all-basis sectional value with the original metric regularity supplied by its cover. -/
theorem source_sectional (sp : Function.Surjective pr) :
    letI := source_analytic_bundle pr sm hg sp
    ∀ (p : Plane) (X Y : (q : M) → TangentSpace P q),
      MDifferentiableAt P (P).tangent (fun q => (⟨q,X q⟩ : TangentBundle P M)) (pr (lift 1 p)) →
      ContMDiffAt P (P).tangent 2 (fun q => (⟨q,Y q⟩ : TangentBundle P M)) (pr (lift 1 p)) →
      inner ℝ (X (pr (lift 1 p))) (X (pr (lift 1 p))) *
        inner ℝ (Y (pr (lift 1 p))) (Y (pr (lift 1 p))) -
          (inner ℝ (X (pr (lift 1 p))) (Y (pr (lift 1 p))))^2 ≠ 0 →
      inner ℝ (ThinPartConnectionTransport.curvature M X Y Y (pr (lift 1 p))) (X (pr (lift 1 p))) /
        (inner ℝ (X (pr (lift 1 p))) (X (pr (lift 1 p))) *
          inner ℝ (Y (pr (lift 1 p))) (Y (pr (lift 1 p))) -
            (inner ℝ (X (pr (lift 1 p))) (Y (pr (lift 1 p))))^2) = -1 := by
  letI := source_analytic_bundle pr sm hg sp
  letI : RiemannianBundle (fun p : Plane => TangentSpace P p) := ThinPartFermiCurvature.bundle
  intro p X Y hX hY hd
  exact ThinPartCurvatureThird.target_sectional_C2 (pr ∘ lift 1) (cover_local pr sm)
    (fun p u v => (cover_pairing pr sm hg p u v).trans
      (ThinPartFermiCurvature.installed_inner p u v).symm) p X Y hX hY hd

end Cover

section Native
open ThinPartEmbeddedCollar ThinPartAmbientCharts

/-- The actual entire native source quotient instantiates the original-cover regularity theorem. -/
theorem native_analytic_bundle (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
      ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    IsContMDiffRiemannianBundle P ω Plane (fun q : Ambient Γ => TangentSpace P q) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
    ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  apply source_analytic_bundle (ambientProjection Γ)
    (ThinPartSmoothSource.projection_local_diffeomorph Γ h)
    (ThinPartAmbientMetric.installed_projection_inner Γ h (ThinPartIsometryAnalytic.groups_analytic Γ))
  intro q
  exact ⟨q.out,Quotient.out_eq q⟩

/-- A genuine cyclic source has the derived analytic metric and a literal nonzero unit tangent. -/
theorem cyclic_metric_instance :
    let Γ := periodGroup 1
    let h := cyclic_localDisjoint 1
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
      ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    IsContMDiffRiemannianBundle P ω Plane (fun q : Ambient Γ => TangentSpace P q) ∧
      ∃ (q : Ambient Γ) (v : TangentSpace P q), v ≠ 0 ∧ inner ℝ v v = 1 := by
  let Γ := periodGroup 1
  let h := cyclic_localDisjoint 1
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
    ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  refine ⟨native_analytic_bundle Γ h,?_⟩
  let q := ThinPartConnectionTransport.projection Γ (0,0)
  let v : TangentSpace P q := mfderiv P P (ThinPartConnectionTransport.projection Γ) (0,0) (0,1)
  have hv : inner ℝ v v = 1 := by
    have he : ThinPartFermiCurvature.metric (0,0) (0,1) (0,1) = 1 := by
      norm_num [ThinPartFermiCurvature.metric,ThinPartCollarCylinder.metric]
    exact (ThinPartConnectionTransport.projection_metric Γ h (0,0) (0,1) (0,1)).trans he
  refine ⟨q,v,?_,hv⟩
  intro hz
  rw [hz,inner_zero_left] at hv
  norm_num at hv

end Native

end Bolza.ThinPartSourceMetricRegularity
