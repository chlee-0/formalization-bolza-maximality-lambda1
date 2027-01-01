/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Model.LaplacianDefinitions

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.SmoothMetricTransport
open Topology Bundle CovariantDerivative
open scoped ContDiff Manifold Bundle UpperHalfPlane
open ThinPartFermi
local notation "P" => 𝓘(ℝ, Plane)

theorem connection_leviCivita (M : Type*) [TopologicalSpace M] [ChartedSpace Plane M]
    [IsManifold P ∞ M] [RiemannianBundle (fun y : M => TangentSpace P y)]
    [IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y)] :
    (leviCivitaConnection P M).IsLeviCivitaConnection :=
  CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection P
section LocalIsometry
variable {N M : Type*} [TopologicalSpace N] [ChartedSpace Plane N] [IsManifold P ∞ N]
    [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold P ∞ M]
    [RiemannianBundle (fun x : N => TangentSpace P x)]
    [RiemannianBundle (fun y : M => TangentSpace P y)]
    [IsContMDiffRiemannianBundle P 1 Plane (fun x : N => TangentSpace P x)]
    [IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y)]
variable (f : N → M) (sm : IsLocalDiffeomorph P P ∞ f)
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
  letI : IsManifold P (minSmoothness ℝ 2) N := IsManifold.of_le (n := ∞) (by simp)
  letI : IsManifold P (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  rw [← VectorField.mpullback_mlieBracket hY hZ (sm.contMDiff x) (by simp)]
  exact pullback_inner f sm hg X (VectorField.mlieBracket P Y Z) x

include sm hg in
/-- Actual Levi-Civita derivatives intertwine under a smooth local differential isometry.
The conclusion is derived by both Koszul formulas, not assumed as a connection law. -/
theorem connection_natural (X Y : (y : M) → TangentSpace P y) (x : N)
    (hX : MDifferentiableAt P (P).tangent (fun y => (⟨y,X y⟩ : TangentBundle P M)) (f x))
    (hY : MDifferentiableAt P (P).tangent (fun y => (⟨y,Y y⟩ : TangentBundle P M)) (f x)) :
    mfderiv P P f x ((leviCivitaConnection P N) (VectorField.mpullback P P f Y) x
      (VectorField.mpullback P P f X x)) = (leviCivitaConnection P M) Y (f x) (X (f x)) := by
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
  have hh := hg x ((leviCivitaConnection P N) (VectorField.mpullback P P f Y) x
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
    VectorField.mpullback P P f (fun y => leviCivitaConnection P M Y y (X y)) x =
      leviCivitaConnection P N (VectorField.mpullback P P f Y) x (VectorField.mpullback P P f X x) := by
  apply (sm.isInvertible_mfderiv (by simp) x).injective
  rw [pullback_forward f sm,connection_natural f sm hg X Y x hX hY]

include sm hg in
/-- Connection transport at every tangent direction, without a differentiable extension premise. -/
theorem connection_direction (Y : (y : M) → TangentSpace P y) (x : N)
    (v : TangentSpace P (f x))
    (hY : MDifferentiableAt P (P).tangent (fun y => (⟨y,Y y⟩ : TangentBundle P M)) (f x)) :
    (mfderiv P P f x).inverse (leviCivitaConnection P M Y (f x) v) =
      leviCivitaConnection P N (VectorField.mpullback P P f Y) x ((mfderiv P P f x).inverse v) := by
  have hn := connection_pullback f sm hg (FiberBundle.extend Plane v) Y x
    (FiberBundle.mdifferentiableAt_extend P Plane v) hY
  simpa only [VectorField.mpullback_apply,FiberBundle.extend_apply_self] using hn

end LocalIsometry

section LocalIsometry
variable {N M : Type*} [TopologicalSpace N] [ChartedSpace Plane N] [IsManifold P ∞ N]
    [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold P ∞ M]
    [RiemannianBundle (fun x : N => TangentSpace P x)]
    [RiemannianBundle (fun y : M => TangentSpace P y)]
    [IsContMDiffRiemannianBundle P 1 Plane (fun x : N => TangentSpace P x)]
    [IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y)]
variable (f : N → M) (sm : IsLocalDiffeomorph P P ∞ f)
    (hg : ∀ (x : N) (u v : TangentSpace P x),
      inner ℝ (mfderiv P P f x u) (mfderiv P P f x v) = inner ℝ u v)
include sm hg

/-- Trace conjugacy derives intrinsic divergence transport, with no volume or quotient input. -/
theorem divergence_natural (X : (y : M) → TangentSpace P y) (x : N)
    (hX : MDifferentiableAt P (P).tangent (fun y => (⟨y,X y⟩ : TangentBundle P M)) (f x)) :
    TauCeti.Manifold.divergence P X (f x) =
      TauCeti.Manifold.divergence P (VectorField.mpullback P P f X) x := by
  let D := mfderiv P P f x
  have hi := sm.isInvertible_mfderiv (by simp) x
  let E : TangentSpace P x ≃ₗ[ℝ] TangentSpace P (f x) :=
    LinearEquiv.ofBijective D.toLinearMap hi.bijective
  have he : E.conj (leviCivitaConnection P N (VectorField.mpullback P P f X) x).toLinearMap =
      (leviCivitaConnection P M X (f x)).toLinearMap := by
    apply LinearMap.ext
    intro v
    have hn := Bolza.SmoothMetricTransport.connection_direction f sm hg X x v hX
    have hq : D.inverse v = E.symm v := by
      apply hi.injective
      rw [hi.self_apply_inverse]
      exact (E.apply_symm_apply v).symm
    rw [hq] at hn
    have ht := congrArg D hn
    rw [hi.self_apply_inverse] at ht
    exact ht.symm
  simp only [TauCeti.Manifold.divergence_def]
  rw [← he,LinearMap.trace_conj']
end LocalIsometry

end Bolza.SmoothMetricTransport
