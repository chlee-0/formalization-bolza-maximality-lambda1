/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.BolzaTriangleGeometryCurve
public import Bolza.SpectralTrace.BolzaTriangleGeometryNormalizer
import Bolza.ThinPartConjugatedAction

/-! The generated oriented action on the actual curve, with its specified hyperbolic lifts. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.BolzaTriangleGeometryCurveAction

open Topology GluedCurve CurveAtlas
open scoped UpperHalfPlane
open Bolza.R2EOctagonBelyiSide.Action (octagonGroup XOct pOct)
open Bolza.R2EOctagonBelyiSide.Points (center)
open Bolza.SpectralTrace.BolzaTriangleGeometryCurve
open Bolza.SpectralTrace.BolzaTriangleGeometryNormalizer
open ThinPartEmbeddedCollar (Ambient ambientProjection)
open ThinPartConjugatedAction (conjugated quotientHomeomorph quotientForward_mk)

private theorem exists_octagon_lift (g : orientedGroup) :
    ∃ F : XOct ≃ₜ XOct, ∀ z, F (pOct z) = pOct ((g : ℍ ≃ᵢ ℍ) z) := by
  have hg := orientedGroup_le_normalizer g.property
  have hconj : conjugated octagonGroup (g : ℍ ≃ᵢ ℍ) = octagonGroup :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp
      ((Subgroup.normalizer (octagonGroup : Set (ℍ ≃ᵢ ℍ))).inv_mem hg)
  have h :
      ∃ F : Ambient (conjugated octagonGroup (g : ℍ ≃ᵢ ℍ)) ≃ₜ XOct,
        ∀ z, F (ambientProjection (conjugated octagonGroup (g : ℍ ≃ᵢ ℍ)) z) =
          pOct ((g : ℍ ≃ᵢ ℍ) z) :=
    ⟨quotientHomeomorph octagonGroup g, quotientForward_mk octagonGroup g⟩
  rwa [hconj] at h

theorem exists_curve_lift {G : WPNativeBolzaEvaluation.Geometry}
    (E : XOct ≃ₜ Space) (hE : ∀ z, E (pOct z) = G.projection z) (g : orientedGroup) :
    ∃ F : Space ≃ₜ Space, ∀ z, F (G.projection z) = G.projection ((g : ℍ ≃ᵢ ℍ) z) := by
  obtain ⟨F, hF⟩ := exists_octagon_lift g
  refine ⟨(E.symm.trans F).trans E, fun z => ?_⟩
  rw [← hE z, ← hE ((g : ℍ ≃ᵢ ℍ) z)]
  change E (F (E.symm (E (pOct z)))) = E (pOct ((g : ℍ ≃ᵢ ℍ) z))
  rw [E.symm_apply_apply, hF]

theorem curve_projection_surjective {G : WPNativeBolzaEvaluation.Geometry}
    (E : XOct ≃ₜ Space) (hE : ∀ z, E (pOct z) = G.projection z) :
    Function.Surjective G.projection := by
  intro p
  obtain ⟨q, rfl⟩ := E.surjective p
  exact ⟨q.out, (hE q.out).symm.trans (congrArg E (Quotient.out_eq q))⟩

def curveAction {G : WPNativeBolzaEvaluation.Geometry}
    (E : XOct ≃ₜ Space) (hE : ∀ z, E (pOct z) = G.projection z) :
    orientedGroup →* (Space ≃ₜ Space) where
  toFun g := (exists_curve_lift E hE g).choose
  map_one' := by
    apply Homeomorph.ext
    intro p
    obtain ⟨z, rfl⟩ := curve_projection_surjective E hE p
    exact (exists_curve_lift E hE 1).choose_spec z
  map_mul' g k := by
    apply Homeomorph.ext
    intro p
    obtain ⟨z, rfl⟩ := curve_projection_surjective E hE p
    rw [Homeomorph.mul_apply, (exists_curve_lift E hE (g * k)).choose_spec z,
      (exists_curve_lift E hE k).choose_spec z,
      (exists_curve_lift E hE g).choose_spec ((k : ℍ ≃ᵢ ℍ) z)] <;> rfl

theorem curveAction_apply {G : WPNativeBolzaEvaluation.Geometry}
    (E : XOct ≃ₜ Space) (hE : ∀ z, E (pOct z) = G.projection z)
    (g : orientedGroup) (z : ℍ) :
    curveAction E hE g (G.projection z) = G.projection ((g : ℍ ≃ᵢ ℍ) z) :=
  (exists_curve_lift E hE g).choose_spec z

theorem curveAction_kernel {G : WPNativeBolzaEvaluation.Geometry}
    (E : XOct ≃ₜ Space) (hE : ∀ z, E (pOct z) = G.projection z)
    (hG : G.group = octagonGroup) :
    (curveAction E hE).ker = octagonGroup.subgroupOf orientedGroup := by
  ext g
  change curveAction E hE g = 1 ↔ (g : ℍ ≃ᵢ ℍ) ∈ octagonGroup
  constructor
  · intro hg
    rw [← hG]
    apply BolzaCoverUniqueness.deck_mem G (g : ℍ ≃ᵢ ℍ)
    intro z
    have h := (exists_curve_lift E hE g).choose_spec z
    change curveAction E hE g (G.projection z) = _ at h
    rw [hg] at h
    exact h.symm
  · intro hg
    apply Homeomorph.ext
    intro p
    obtain ⟨z, rfl⟩ := curve_projection_surjective E hE p
    exact ((exists_curve_lift E hE g).choose_spec z).trans
      (BolzaCoverUniqueness.deck_project G ⟨(g : ℍ ≃ᵢ ℍ), hG.symm ▸ hg⟩ z)

/-- The exact generated action and its kernel on the same marked curve cover. -/
theorem exists_generated_curve_action :
    ∃ (G : WPNativeBolzaEvaluation.Geometry) (act : orientedGroup →* (Space ≃ₜ Space)),
      G.group = octagonGroup ∧ G.projection center = (chart false .zero).symm 0 ∧
        (∀ (g : orientedGroup) (z : ℍ), act g (G.projection z) =
          G.projection ((g : ℍ ≃ᵢ ℍ) z)) ∧
        act.ker = octagonGroup.subgroupOf orientedGroup := by
  obtain ⟨G, E, hG, hE, hcenter⟩ := exists_marked_curve_cover
  exact ⟨G, curveAction E hE, hG, hcenter, fun g => (exists_curve_lift E hE g).choose_spec,
    curveAction_kernel E hE hG⟩

end Bolza.SpectralTrace.BolzaTriangleGeometryCurveAction
