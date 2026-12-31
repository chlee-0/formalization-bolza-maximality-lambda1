/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartFermiCurvature

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartConnectionTransport
open Topology Bundle
open scoped ContDiff Manifold Bundle UpperHalfPlane
open ThinPartFermi
local notation "P" => 𝓘(ℝ, Plane)

/-- The actual library Levi-Civita connection for any supplied analytic surface metric. -/
def connection (M : Type*) [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [RiemannianBundle (fun y : M => TangentSpace P y)]
    [IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y)] :
    CovariantDerivative P Plane (TangentSpace P : M → Type _) :=
  CovariantDerivative.leviCivitaConnection P M

theorem connection_leviCivita (M : Type*) [TopologicalSpace M] [ChartedSpace Plane M]
    [IsManifold P ω M] [RiemannianBundle (fun y : M => TangentSpace P y)]
    [IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y)] :
    (connection M).IsLeviCivitaConnection :=
  CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection P

/-- The actual iterated Levi-Civita curvature expression in the supplied manifold. -/
def curvature (M : Type*) [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [RiemannianBundle (fun y : M => TangentSpace P y)]
    [IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y)]
    (X Y Z : (y : M) → TangentSpace P y) (q : M) : TangentSpace P q :=
  connection M (fun y => connection M Z y (Y y)) q (X q) -
    connection M (fun y => connection M Z y (X y)) q (Y q) -
      connection M Z q (VectorField.mlieBracket P X Y q)

section LocalIsometry
variable {N M : Type*} [TopologicalSpace N] [ChartedSpace Plane N] [IsManifold P ω N]
    [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [RiemannianBundle (fun x : N => TangentSpace P x)]
    [RiemannianBundle (fun y : M => TangentSpace P y)]
    [IsContMDiffRiemannianBundle P 1 Plane (fun x : N => TangentSpace P x)]
    [IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y)]
variable (f : N → M) (sm : IsLocalDiffeomorph P P ω f)
variable (hg : ∀ (x : N) (u v : TangentSpace P x),
  inner ℝ (mfderiv P P f x u) (mfderiv P P f x v) = inner ℝ u v)

include sm in
/-- Literal pullback fields invert the actual covering differential. -/
theorem pullback_forward (X : (y : M) → TangentSpace P y) (x : N) :
    mfderiv P P f x (VectorField.mpullback P P f X x) = X (f x) := by
  exact (sm.isInvertible_mfderiv (by simp) x).self_apply_inverse _

include sm hg in
/-- The actual local differential metric law transports all field pairings. -/
theorem pullback_inner (X Y : (y : M) → TangentSpace P y) (x : N) :
    inner ℝ (VectorField.mpullback P P f X x) (VectorField.mpullback P P f Y x) =
      inner ℝ (X (f x)) (Y (f x)) := by
  rw [← hg x, pullback_forward f sm X x,pullback_forward f sm Y x]

include sm hg in
/-- The actual scalar derivative of each pulled pairing obeys the original chain rule. -/
theorem pairing_derivative (X Y Z : (y : M) → TangentSpace P y) (x : N)
    (hY : MDifferentiableAt P (P).tangent (fun y => (⟨y,Y y⟩ : TangentBundle P M)) (f x))
    (hZ : MDifferentiableAt P (P).tangent (fun y => (⟨y,Z y⟩ : TangentBundle P M)) (f x)) :
    mvfderiv P (fun q => inner ℝ (VectorField.mpullback P P f Y q)
      (VectorField.mpullback P P f Z q)) x (VectorField.mpullback P P f X x) =
      mvfderiv P (fun y => inner ℝ (Y y) (Z y)) (f x) (X (f x)) := by
  have he : (fun q => inner ℝ (VectorField.mpullback P P f Y q)
      (VectorField.mpullback P P f Z q)) = (fun y => inner ℝ (Y y) (Z y)) ∘ f :=
    funext (pullback_inner f sm hg Y Z)
  rw [he,mvfderiv_comp_apply x (hY.inner_bundle hZ) (sm.mdifferentiable (by simp) x),
    pullback_forward f sm]

include sm hg in
/-- Lie brackets of actual pulled fields transport their geometric pairings. -/
theorem bracket_pairing (X Y Z : (y : M) → TangentSpace P y) (x : N)
    (hY : MDifferentiableAt P (P).tangent (fun y => (⟨y,Y y⟩ : TangentBundle P M)) (f x))
    (hZ : MDifferentiableAt P (P).tangent (fun y => (⟨y,Z y⟩ : TangentBundle P M)) (f x)) :
    inner ℝ (VectorField.mpullback P P f X x)
      (VectorField.mlieBracket P (VectorField.mpullback P P f Y) (VectorField.mpullback P P f Z) x) =
      inner ℝ (X (f x)) (VectorField.mlieBracket P Y Z (f x)) := by
  rw [← VectorField.mpullback_mlieBracket hY hZ (sm.contMDiff x) (by simp)]
  exact pullback_inner f sm hg X (VectorField.mlieBracket P Y Z) x

include sm hg in
/-- Actual Levi-Civita derivatives intertwine under an analytic local differential isometry.
The conclusion is derived by both Koszul formulas, not assumed as a connection law. -/
theorem connection_natural (X Y : (y : M) → TangentSpace P y) (x : N)
    (hX : MDifferentiableAt P (P).tangent (fun y => (⟨y,X y⟩ : TangentBundle P M)) (f x))
    (hY : MDifferentiableAt P (P).tangent (fun y => (⟨y,Y y⟩ : TangentBundle P M)) (f x)) :
    mfderiv P P f x ((connection N) (VectorField.mpullback P P f Y) x
      (VectorField.mpullback P P f X x)) = (connection M) Y (f x) (X (f x)) := by
  apply injective_inner_mdifferentiableAt_section P Plane (TangentSpace P : M → Type _) (f x)
  funext Z hZ
  have hpX := hX.mpullback_vectorField (sm.contMDiff x)
    (sm.isInvertible_mfderiv (by simp) x) (by simp)
  have hpY := hY.mpullback_vectorField (sm.contMDiff x)
    (sm.isInvertible_mfderiv (by simp) x) (by simp)
  have hpZ := hZ.mpullback_vectorField (sm.contMDiff x)
    (sm.isInvertible_mfderiv (by simp) x) (by simp)
  have hs := (connection_leviCivita N).apply_eq P hpX hpY hpZ
  have ht := (connection_leviCivita M).apply_eq P hX hY hZ
  have hh := hg x ((connection N) (VectorField.mpullback P P f Y) x
    (VectorField.mpullback P P f X x)) (VectorField.mpullback P P f Z x)
  rw [pullback_forward f sm Z x] at hh
  dsimp only at hs ht ⊢
  rw [hh,hs,ht]
  rw [pairing_derivative f sm hg X Y Z x hY hZ,
    pairing_derivative f sm hg Y Z X x hZ hX,
    pairing_derivative f sm hg Z X Y x hX hY,
    bracket_pairing f sm hg Y X Z x hX hZ,
    bracket_pairing f sm hg Z Y X x hY hX,
    bracket_pairing f sm hg X Z Y x hZ hY]

include sm hg in
/-- The entire actual connection field, pulled through its original differential inverse. -/
theorem connection_pullback (X Y : (y : M) → TangentSpace P y) (x : N)
    (hX : MDifferentiableAt P (P).tangent (fun y => (⟨y,X y⟩ : TangentBundle P M)) (f x))
    (hY : MDifferentiableAt P (P).tangent (fun y => (⟨y,Y y⟩ : TangentBundle P M)) (f x)) :
    VectorField.mpullback P P f (fun y => connection M Y y (X y)) x =
      connection N (VectorField.mpullback P P f Y) x (VectorField.mpullback P P f X x) := by
  apply (sm.isInvertible_mfderiv (by simp) x).injective
  rw [pullback_forward f sm,connection_natural f sm hg X Y x hX hY]

include sm hg in
/-- Connection transport at every tangent direction, without a differentiable extension premise. -/
theorem connection_direction (Y : (y : M) → TangentSpace P y) (x : N)
    (v : TangentSpace P (f x))
    (hY : MDifferentiableAt P (P).tangent (fun y => (⟨y,Y y⟩ : TangentBundle P M)) (f x)) :
    (mfderiv P P f x).inverse (connection M Y (f x) v) =
      connection N (VectorField.mpullback P P f Y) x ((mfderiv P P f x).inverse v) := by
  have hn := connection_pullback f sm hg (FiberBundle.extend Plane v) Y x
    (FiberBundle.mdifferentiableAt_extend P Plane v) hY
  simpa only [VectorField.mpullback_apply,FiberBundle.extend_apply_self] using hn

include sm hg in
/-- Curvature transport keeps the actual regularity needed for both iterated derivatives.
No C1 metric is silently promoted to smoothness of its Levi-Civita connection. -/
theorem curvature_natural (X Y Z : (y : M) → TangentSpace P y) (x : N)
    (hX : MDifferentiable P (P).tangent (fun y => (⟨y,X y⟩ : TangentBundle P M)))
    (hY : MDifferentiable P (P).tangent (fun y => (⟨y,Y y⟩ : TangentBundle P M)))
    (hZ : MDifferentiable P (P).tangent (fun y => (⟨y,Z y⟩ : TangentBundle P M)))
    (hYZ : MDifferentiableAt P (P).tangent
      (fun y => (⟨y,connection M Z y (Y y)⟩ : TangentBundle P M)) (f x))
    (hXZ : MDifferentiableAt P (P).tangent
      (fun y => (⟨y,connection M Z y (X y)⟩ : TangentBundle P M)) (f x)) :
    VectorField.mpullback P P f (curvature M X Y Z) x =
      curvature N (VectorField.mpullback P P f X) (VectorField.mpullback P P f Y)
        (VectorField.mpullback P P f Z) x := by
  have hyz : VectorField.mpullback P P f (fun y => connection M Z y (Y y)) =
      (fun q => connection N (VectorField.mpullback P P f Z) q
        (VectorField.mpullback P P f Y q)) :=
    funext (fun q => connection_pullback f sm hg Y Z q (hY _) (hZ _))
  have hxz : VectorField.mpullback P P f (fun y => connection M Z y (X y)) =
      (fun q => connection N (VectorField.mpullback P P f Z) q
        (VectorField.mpullback P P f X q)) :=
    funext (fun q => connection_pullback f sm hg X Z q (hX _) (hZ _))
  have hbr := VectorField.mpullback_mlieBracket (hX (f x)) (hY (f x))
    (sm.contMDiff x) (by simp)
  have h₁ := connection_pullback f sm hg X (fun y => connection M Z y (Y y)) x (hX _) hYZ
  have h₂ := connection_pullback f sm hg Y (fun y => connection M Z y (X y)) x (hY _) hXZ
  have hlast : VectorField.mpullback P P f
      (fun y => connection M Z y (VectorField.mlieBracket P X Y y)) x =
      connection N (VectorField.mpullback P P f Z) x
        (VectorField.mlieBracket P (VectorField.mpullback P P f X) (VectorField.mpullback P P f Y) x) := by
    rw [← hbr]
    exact connection_direction f sm hg Z x (VectorField.mlieBracket P X Y (f x)) (hZ _)
  unfold curvature
  simp only [VectorField.mpullback_apply,map_sub]
  change VectorField.mpullback P P f (fun y => connection M (fun y => connection M Z y (Y y)) y (X y)) x -
    VectorField.mpullback P P f (fun y => connection M (fun y => connection M Z y (X y)) y (Y y)) x -
    VectorField.mpullback P P f (fun y => connection M Z y (VectorField.mlieBracket P X Y y)) x = _
  rw [h₁,h₂,hyz,hxz,hlast]
  rfl

end LocalIsometry

/-- The iterated actual connection specializes to the previously computed genuine Fermi curvature. -/
theorem fermi_curvature :
    letI : RiemannianBundle (fun p : Plane => TangentSpace P p) := ThinPartFermiCurvature.bundle
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Plane => TangentSpace P p) :=
      ⟨ThinPartFermiCurvature.metricMap,ThinPartFermiCurvature.smoothMetric.contMDiff.of_le (by simp),
        fun _ _ _ => rfl⟩
    ∀ (X Y Z : Plane → Plane) (p : Plane),
      curvature Plane X Y Z p = ThinPartFermiCurvature.curvature X Y Z p := by
  intro X Y Z p
  rfl

section Ambient
open ThinPartEmbeddedCollar ThinPartAmbientCharts
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)

/-- The actual quotient Fermi parametrization, used by the existing inverse charts. -/
def projection : Plane → Ambient Γ := ambientProjection Γ ∘ lift 1

theorem projection_analytic :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
      ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun q : Ambient Γ => TangentSpace P q) :=
      letI := ThinPartAmbientMetric.analytic_bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
      IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    ContMDiff P P ω (projection Γ) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
    ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun q : Ambient Γ => TangentSpace P q) :=
    letI := ThinPartAmbientMetric.analytic_bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  exact (ThinPartAmbientCharts.projection_analytic Γ h
    (ThinPartIsometryAnalytic.groups_analytic Γ)).comp (ThinPartFermiCovering.lift_analytic 1)

/-- The actual installed quotient metric pulls back to the already constructed Fermi metric. -/
theorem projection_metric (p u v : Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
      ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun q : Ambient Γ => TangentSpace P q) :=
      letI := ThinPartAmbientMetric.analytic_bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
      IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    inner ℝ (mfderiv P P (projection Γ) p u) (mfderiv P P (projection Γ) p v) =
      ThinPartFermiCurvature.metric p u v := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
    ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun q : Ambient Γ => TangentSpace P q) :=
    letI := ThinPartAmbientMetric.analytic_bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  have hf := mfderiv_comp p ((ThinPartAmbientCharts.projection_analytic Γ h
    (ThinPartIsometryAnalytic.groups_analytic Γ)).mdifferentiable (by simp) _)
    ((ThinPartFermiCovering.lift_analytic 1).mdifferentiable (by simp) p)
  change mfderiv P P (projection Γ) p = _ at hf
  erw [hf]
  change inner ℝ (mfderiv 𝓘(ℝ,ℂ) P (ambientProjection Γ) (lift 1 p)
      (mfderiv P 𝓘(ℝ,ℂ) (lift 1) p u))
    (mfderiv 𝓘(ℝ,ℂ) P (ambientProjection Γ) (lift 1 p)
      (mfderiv P 𝓘(ℝ,ℂ) (lift 1) p v)) = _
  rw [ThinPartAmbientMetric.installed_projection_inner Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)]
  change upperMetric (lift 1 p) (ThinPartFermiCovering.realTangent (lift 1 p) (ThinPartFermiCovering.liftTangent 1 p u))
    (ThinPartFermiCovering.realTangent (lift 1 p) (ThinPartFermiCovering.liftTangent 1 p v)) = _
  rw [ThinPartFermiCovering.lift_realTangent,ThinPartFermiCovering.lift_realTangent]
  rw [← ThinPartFermi.actual_fderiv]
  exact (ThinPartFermiCurvature.metric_native p u v).symm

/-- Every genuine nonzero coordinate tangent remains nonzero in the actual quotient. -/
theorem projection_tangent_nonzero (p v : Plane) (hv : v ≠ 0) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
      ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun q : Ambient Γ => TangentSpace P q) :=
      letI := ThinPartAmbientMetric.analytic_bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
      IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    mfderiv P P (projection Γ) p v ≠ 0 := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
    ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun q : Ambient Γ => TangentSpace P q) :=
    letI := ThinPartAmbientMetric.analytic_bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  intro hz
  have hm := projection_metric Γ h p v v
  rw [hz,inner_zero_left] at hm
  have hp : 0 < ThinPartFermiCurvature.metric p v v :=
    ThinPartCollarCylinder.metric_positive 1 p.1 (by norm_num) v hv
  rw [← hm] at hp
  exact (lt_irrefl 0) hp

/-- The same actual parametrization has genuine analytic inverse branches. -/
theorem projection_localDiffeomorph :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
      ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun q : Ambient Γ => TangentSpace P q) :=
      letI := ThinPartAmbientMetric.analytic_bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
      IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    IsLocalDiffeomorph P P ω (projection Γ) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
    ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun q : Ambient Γ => TangentSpace P q) :=
    letI := ThinPartAmbientMetric.analytic_bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  let d : Diffeomorph P 𝓘(ℝ,ℂ) Plane ℍ ω :=
    { toEquiv := (ThinPartFermi.homeomorph 1 one_ne_zero).toEquiv
      contMDiff_toFun := ThinPartFermiCovering.lift_analytic 1
      contMDiff_invFun := ThinPartFermiCovering.inverse_analytic 1 }
  intro p
  exact (d.isLocalDiffeomorph p).comp P (Ambient Γ)
    ((ThinPartSmoothSource.projection_local_diffeomorph Γ h) (lift 1 p))

/-- Actual quotient connection, with the metric already constructed from native distance. -/
def ambientConnection :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
      ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun q : Ambient Γ => TangentSpace P q) :=
      letI := ThinPartAmbientMetric.analytic_bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
      IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    CovariantDerivative P Plane (TangentSpace P : Ambient Γ → Type _) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
    ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun q : Ambient Γ => TangentSpace P q) :=
    letI := ThinPartAmbientMetric.analytic_bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  exact connection (Ambient Γ)

/-- The actual native quotient connection is identified through each Fermi projection differential. -/
theorem ambient_connection :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
      ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun q : Ambient Γ => TangentSpace P q) :=
      letI := ThinPartAmbientMetric.analytic_bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
      IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    letI : RiemannianBundle (fun p : Plane => TangentSpace P p) := ThinPartFermiCurvature.bundle
    ∀ (X Y : (q : Ambient Γ) → TangentSpace P q) (p : Plane),
    MDifferentiableAt P (P).tangent (fun q => (⟨q,X q⟩ : TangentBundle P (Ambient Γ))) (projection Γ p) →
    MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P (Ambient Γ))) (projection Γ p) →
    mfderiv P P (projection Γ) p (ThinPartFermiCurvature.connection
      (VectorField.mpullback P P (projection Γ) Y) p
      (VectorField.mpullback P P (projection Γ) X p)) =
        ambientConnection Γ h Y (projection Γ p) (X (projection Γ p)) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
    ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun q : Ambient Γ => TangentSpace P q) :=
    letI := ThinPartAmbientMetric.analytic_bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  letI : RiemannianBundle (fun p : Plane => TangentSpace P p) := ThinPartFermiCurvature.bundle
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Plane => TangentSpace P p) :=
    ⟨ThinPartFermiCurvature.metricMap,ThinPartFermiCurvature.smoothMetric.contMDiff.of_le (by simp),
      fun _ _ _ => rfl⟩
  intro X Y p hX hY
  exact connection_natural (projection Γ) (projection_localDiffeomorph Γ h)
    (fun p u v => (projection_metric Γ h p u v).trans
      (ThinPartFermiCurvature.installed_inner p u v).symm) X Y p hX hY

/-- Every actual C1 quotient field has the derived literal Fermi Christoffel formula. -/
theorem ambient_connection_formula :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
      ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun q : Ambient Γ => TangentSpace P q) :=
      letI := ThinPartAmbientMetric.analytic_bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
      IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    letI : RiemannianBundle (fun p : Plane => TangentSpace P p) := ThinPartFermiCurvature.bundle
    ∀ (X Y : (q : Ambient Γ) → TangentSpace P q) (p : Plane),
    ContMDiffAt P (P).tangent 1 (fun q => (⟨q,X q⟩ : TangentBundle P (Ambient Γ))) (projection Γ p) →
    ContMDiffAt P (P).tangent 1 (fun q => (⟨q,Y q⟩ : TangentBundle P (Ambient Γ))) (projection Γ p) →
    let U := VectorField.mpullback P P (projection Γ) X
    let V := VectorField.mpullback P P (projection Γ) Y
    VectorField.mpullback P P (projection Γ)
      (fun q => ambientConnection Γ h Y q (X q)) p =
      fderiv ℝ V p (U p) +
        (-Real.cosh p.1*Real.sinh p.1*(U p).2*(V p).2,
          Real.tanh p.1*((U p).1*(V p).2+(U p).2*(V p).1)) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
    ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun q : Ambient Γ => TangentSpace P q) :=
    letI := ThinPartAmbientMetric.analytic_bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  letI : RiemannianBundle (fun p : Plane => TangentSpace P p) := ThinPartFermiCurvature.bundle
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Plane => TangentSpace P p) :=
    ⟨ThinPartFermiCurvature.metricMap,ThinPartFermiCurvature.smoothMetric.contMDiff.of_le (by simp),
      fun _ _ _ => rfl⟩
  intro X Y p hX hY
  have hp := hY.mpullback_vectorField_preimage ((projection_analytic Γ h) p)
    ((projection_localDiffeomorph Γ h).isInvertible_mfderiv (by simp) p) (by simp)
  have hv : DifferentiableAt ℝ (fun q => VectorField.mpullback P P (projection Γ) Y q) p :=
    (contMDiffAt_vectorSpace_iff_contDiffAt.mp hp).differentiableAt (by simp)
  have hn := connection_pullback (projection Γ) (projection_localDiffeomorph Γ h)
    (fun p u v => (projection_metric Γ h p u v).trans
      (ThinPartFermiCurvature.installed_inner p u v).symm) X Y p
      (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))
  exact hn.trans (ThinPartFermiCurvature.connection_field _ p _ hv)

/-- Actual quotient curvature pulls back to the same iterated Fermi operator on admitted fields. -/
theorem ambient_curvature :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
      ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun q : Ambient Γ => TangentSpace P q) :=
      letI := ThinPartAmbientMetric.analytic_bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
      IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    letI : RiemannianBundle (fun p : Plane => TangentSpace P p) := ThinPartFermiCurvature.bundle
    ∀ (X Y Z : (q : Ambient Γ) → TangentSpace P q) (p : Plane),
    MDifferentiable P (P).tangent (fun q => (⟨q,X q⟩ : TangentBundle P (Ambient Γ))) →
    MDifferentiable P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P (Ambient Γ))) →
    MDifferentiable P (P).tangent (fun q => (⟨q,Z q⟩ : TangentBundle P (Ambient Γ))) →
    MDifferentiableAt P (P).tangent
      (fun q => (⟨q,ambientConnection Γ h Z q (Y q)⟩ : TangentBundle P (Ambient Γ))) (projection Γ p) →
    MDifferentiableAt P (P).tangent
      (fun q => (⟨q,ambientConnection Γ h Z q (X q)⟩ : TangentBundle P (Ambient Γ))) (projection Γ p) →
    VectorField.mpullback P P (projection Γ) (curvature (Ambient Γ) X Y Z) p =
      ThinPartFermiCurvature.curvature (VectorField.mpullback P P (projection Γ) X)
        (VectorField.mpullback P P (projection Γ) Y) (VectorField.mpullback P P (projection Γ) Z) p := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
    ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun q : Ambient Γ => TangentSpace P q) :=
    letI := ThinPartAmbientMetric.analytic_bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  letI : RiemannianBundle (fun p : Plane => TangentSpace P p) := ThinPartFermiCurvature.bundle
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Plane => TangentSpace P p) :=
    ⟨ThinPartFermiCurvature.metricMap,ThinPartFermiCurvature.smoothMetric.contMDiff.of_le (by simp),
      fun _ _ _ => rfl⟩
  intro X Y Z p hX hY hZ hYZ hXZ
  exact (curvature_natural (projection Γ) (projection_localDiffeomorph Γ h)
    (fun p u v => (projection_metric Γ h p u v).trans
      (ThinPartFermiCurvature.installed_inner p u v).symm) X Y Z p hX hY hZ hYZ hXZ).trans
        (fermi_curvature _ _ _ p)

end Ambient
section OriginalSource
open ThinPartEmbeddedCollar ThinPartAmbientCharts
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [RiemannianBundle (fun y : M => TangentSpace P y)]
    [IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y)]
variable (pr : ℍ → M) (e : Ambient Γ ≃ₜ M)
    (ep : ∀ z, e (ambientProjection Γ z) = pr z)
    (sm : IsLocalDiffeomorph 𝓘(ℝ,ℂ) P ω pr)
    (hg : ∀ (z : ℍ) (u v : TangentSpace 𝓘(ℝ,ℂ) z),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) P pr z u) (mfderiv 𝓘(ℝ,ℂ) P pr z v) =
        upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v))
include ep sm hg

/-- The entire actual original-source Levi-Civita connection agrees with the native one.
The original C1 metric class is explicit; no transported metric is renamed as original. -/
theorem original_connection :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
      ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    ∀ (X Y : (y : M) → TangentSpace P y) (q : Ambient Γ),
      MDifferentiableAt P (P).tangent (fun y => (⟨y,X y⟩ : TangentBundle P M)) (e q) →
      MDifferentiableAt P (P).tangent (fun y => (⟨y,Y y⟩ : TangentBundle P M)) (e q) →
      mfderiv P P e q (ambientConnection Γ h (VectorField.mpullback P P e Y) q
        (VectorField.mpullback P P e X q)) = connection M Y (e q) (X (e q)) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
    ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun q : Ambient Γ => TangentSpace P q) :=
    letI := ThinPartAmbientMetric.analytic_bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  intro X Y q hX hY
  exact connection_natural e
    (ThinPartSmoothSource.sourceDiffeomorph Γ h pr e ep sm).isLocalDiffeomorph
    (ThinPartSmoothSource.forward_inner Γ h pr e ep sm hg) X Y q hX hY

/-- Entire original-source curvature transports on the stated actual iterated derivative domain. -/
theorem original_curvature :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
      ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun q : Ambient Γ => TangentSpace P q) :=
      letI := ThinPartAmbientMetric.analytic_bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
      IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    ∀ (X Y Z : (y : M) → TangentSpace P y) (q : Ambient Γ),
    MDifferentiable P (P).tangent (fun y => (⟨y,X y⟩ : TangentBundle P M)) →
    MDifferentiable P (P).tangent (fun y => (⟨y,Y y⟩ : TangentBundle P M)) →
    MDifferentiable P (P).tangent (fun y => (⟨y,Z y⟩ : TangentBundle P M)) →
    MDifferentiableAt P (P).tangent
      (fun y => (⟨y,connection M Z y (Y y)⟩ : TangentBundle P M)) (e q) →
    MDifferentiableAt P (P).tangent
      (fun y => (⟨y,connection M Z y (X y)⟩ : TangentBundle P M)) (e q) →
    VectorField.mpullback P P e (curvature M X Y Z) q =
      curvature (Ambient Γ) (VectorField.mpullback P P e X) (VectorField.mpullback P P e Y)
        (VectorField.mpullback P P e Z) q := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
    ThinPartAmbientMetric.bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun q : Ambient Γ => TangentSpace P q) :=
    letI := ThinPartAmbientMetric.analytic_bundle Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  intro X Y Z q hX hY hZ hYZ hXZ
  exact curvature_natural e
    (ThinPartSmoothSource.sourceDiffeomorph Γ h pr e ep sm).isLocalDiffeomorph
    (ThinPartSmoothSource.forward_inner Γ h pr e ep sm hg) X Y Z q hX hY hZ hYZ hXZ

end OriginalSource

end Bolza.ThinPartConnectionTransport
