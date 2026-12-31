/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityConformalConnection
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityConformalOutput
open Bundle Filter Topology
open scoped Manifold ContDiff
open ThinPartFermi
local notation "P" => 𝓘(ℝ,Plane)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [g : RiemannianBundle (fun p : M => TangentSpace P p)]
    [hg : IsContMDiffRiemannianBundle P 1 Plane (fun p : M => TangentSpace P p)]
/-- Derive admission of the SAME literal conformal correction from actual metric pairings. -/
theorem correction_regular (ell : (p : M) → TangentSpace P p →L[ℝ] ℝ)
    (G : (p : M) → TangentSpace P p)
    (hGP : ∀ p U,g.g.inner p (G p) U=ell p U)
    (X Y : (p : M) → TangentSpace P p) (p : M)
    (hG : MDifferentiableAt P (P).tangent (fun q => (⟨q,G q⟩ : TangentBundle P M)) p)
    (hX : MDifferentiableAt P (P).tangent (fun q => (⟨q,X q⟩ : TangentBundle P M)) p)
    (hY : MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P M)) p) :
    MDifferentiableAt P (P).tangent
      (fun q => (⟨q,LocalMaximalityConformalCorrection.correction (ell q) (G q) (Y q) (X q)⟩ : TangentBundle P M)) p := by
  have H := mdifferentiableAt_sub_section
    (mdifferentiableAt_add_section ((hG.inner_bundle hX).smul_section hY)
      ((hG.inner_bundle hY).smul_section hX))
    ((hY.inner_bundle hX).smul_section hG)
  apply H.congr_of_eventuallyEq
  filter_upwards [] with q
  apply congrArg (fun U : TangentSpace P q => (⟨q,U⟩ : TangentBundle P M))
  rw [LocalMaximalityConformalCorrection.correction_apply]
  change ell q (X q) • Y q+ell q (Y q) • X q-g.g.inner q (Y q) (X q) • G q=
    g.g.inner q (G q) (X q) • Y q+g.g.inner q (G q) (Y q) • X q-
      g.g.inner q (Y q) (X q) • G q
  rw [hGP,hGP]
/-- Baseline inner-output admission and the derived correction admit the SAME constructed inner field.
The actual curve consumer derives the baseline inner domain, rather than assuming it. -/
theorem constructed_inner_regular (ell : (p : M) → TangentSpace P p →L[ℝ] ℝ)
    (G : (p : M) → TangentSpace P p)
    (hGP : ∀ p U,g.g.inner p (G p) U=ell p U)
    (X Y : (p : M) → TangentSpace P p) (p : M)
    (hG : MDifferentiableAt P (P).tangent (fun q => (⟨q,G q⟩ : TangentBundle P M)) p)
    (hX : MDifferentiableAt P (P).tangent (fun q => (⟨q,X q⟩ : TangentBundle P M)) p)
    (hY : MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P M)) p)
    (hInner : MDifferentiableAt P (P).tangent
      (fun q => (⟨q,ThinPartConnectionTransport.connection M Y q (X q)⟩ : TangentBundle P M)) p) :
    MDifferentiableAt P (P).tangent
      (fun q => (⟨q,LocalMaximalityConformalConnection.conformal ell G Y q (X q)⟩ : TangentBundle P M)) p := by
  have H := mdifferentiableAt_add_section hInner (correction_regular ell G hGP X Y p hG hX hY)
  apply H.congr_of_eventuallyEq
  filter_upwards [] with q
  apply congrArg (fun U : TangentSpace P q => (⟨q,U⟩ : TangentBundle P M))
  exact LocalMaximalityConformalConnection.conformal_apply ell G Y q (X q)
end Bolza.LocalMaximalityConformalOutput
run_cmd do
  for n in [``Bolza.LocalMaximalityConformalOutput.correction_regular,
      ``Bolza.LocalMaximalityConformalOutput.constructed_inner_regular] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"