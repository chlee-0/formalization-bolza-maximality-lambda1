/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.NativeSeamChambers
public import Bolza.PaperSkeleton.MetricPants.LorentzCuffLine
public import Bolza.PaperSkeleton.BersDraft.FiniteTraces.Realization

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleWalls

open Set PaperSkeleton.Model PaperSkeleton.Geodesics PaperSkeleton.ClosedGeodesics
open PaperSkeleton.ClosedGeodesicsLoops PaperSkeleton.Straightening.Carriers
open PaperSkeleton.Straightening.Simplicity PaperSkeleton.Straightening.SimpleGeodesics
open PaperSkeleton.MetricPants.LorentzCuffLine PaperSkeleton.MetricPants.NativeSeamChambers
open PaperSkeleton.BersDraft.FiniteTraces.Realization
open HyperbolicPolygons.Lines ThinPartUniformizingAction
open scoped UpperHalfPlane

variable {X : Surface}

private theorem normalized_wall {g : X.group} (a : AxisData X g) (E : ℍ ≃ᵢ ℍ)
    (k : X.group) :
    ∃ L : GeodesicLine, L.carrier = E.symm '' ((k : ℍ ≃ᵢ ℍ) '' carrier g) := by
  let F := nativeSL2 a.matrix
  have hF : F '' {w : ℍ | w.re = 0} = carrier g := by
    rw [← axisCarrier_eq_carrier a]
    ext w
    rw [mem_axisCarrier_iff a]
    constructor
    · rintro ⟨v, hv, rfl⟩
      change v.re = 0 at hv
      change (F.symm (F v)).re = 0
      rw [F.symm_apply_apply]
      exact hv
    · intro hw
      exact ⟨F.symm w, hw, F.apply_symm_apply w⟩
  obtain ⟨L, hL⟩ := lorentz_image_vertical (E.symm * (k : ℍ ≃ᵢ ℍ) * F)
  refine ⟨L, hL.trans ?_⟩
  rw [← hF, Set.image_image, Set.image_image] <;> rfl

/-- In any normalized half-plane frame the full inverse image of the cuff
is the union of the lines of all its deck translates. -/
theorem exists_walls (ξ : SimpleGeodesic X) (E : ℍ ≃ᵢ ℍ) :
    ∃ L : X.group → GeodesicLine,
      (X.projection ∘ E) ⁻¹' range ξ.path = ⋃ k, (L k).carrier := by
  classical
  obtain ⟨g, hg, _, hrep, hlen⟩ := simpleGeodesic_class X ξ
  obtain ⟨a⟩ := axisData_nonempty X g hg.1
  have htrace : range ξ.path = X.projection '' carrier g :=
    (path_range_eq_periodic_range ξ).trans (simpleGeodesic_range_eq_projected_carrier ξ a hrep hlen)
  choose L hL using normalized_wall a E
  refine ⟨L, ?_⟩
  ext z
  rw [Set.mem_iUnion]
  change X.projection (E z) ∈ range ξ.path ↔ _
  rw [htrace]
  constructor
  · rintro ⟨w, hw, he⟩
    obtain ⟨k, hk⟩ := (projection_eq_iff_deck X w (E z)).mp he
    exact ⟨k, (hL k).symm ▸ ⟨E z, ⟨w, hw, hk⟩, E.symm_apply_apply z⟩⟩
  · rintro ⟨k, hz⟩
    rw [hL k] at hz
    obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hz
    exact ⟨w, hw, by rw [E.apply_symm_apply, projection_invariant]⟩

/-- Lifted cuff-complement components are the corresponding intersections
of strict half-planes, evaluated in the supplied frame. -/
theorem component_eq_sameSides (ξ : SimpleGeodesic X) (E : ℍ ≃ᵢ ℍ)
    (L : X.group → GeodesicLine)
    (hL : (X.projection ∘ E) ⁻¹' range ξ.path = ⋃ k, (L k).carrier)
    {z : ℍ} (hz : z ∈ (X.projection ∘ E) ⁻¹' (range ξ.path)ᶜ) :
    connectedComponentIn ((X.projection ∘ E) ⁻¹' (range ξ.path)ᶜ) z = sameSides univ L z := by
  have hremoved : (X.projection ∘ E) ⁻¹' (range ξ.path)ᶜ = removedLines univ L := by
    rw [preimage_compl, hL]
    ext w
    simp [removedLines]
  rw [hremoved] at hz ⊢
  exact PaperSkeleton.MetricPants.NativeSeamChambers.component_eq_sameSides univ L
    (fun {_ _} _ _ _ => mem_univ _) hz

/-- The whole lifted component projects into the component labelled by
its projected anchor. -/
theorem projected_component_subset (ξ : SimpleGeodesic X) (E : ℍ ≃ᵢ ℍ) {z : ℍ}
    (hz : z ∈ (X.projection ∘ E) ⁻¹' (range ξ.path)ᶜ) :
    (X.projection ∘ E) '' connectedComponentIn ((X.projection ∘ E) ⁻¹' (range ξ.path)ᶜ) z ⊆
      connectedComponentIn (range ξ.path)ᶜ (X.projection (E z)) := by
  let f := X.projection ∘ E
  let S := f ⁻¹' (range ξ.path)ᶜ
  change f '' connectedComponentIn S z ⊆ connectedComponentIn (range ξ.path)ᶜ (f z)
  have hsub := connectedComponentIn_subset S z
  intro w hw
  obtain ⟨v, hv, rfl⟩ := hw
  have hpre : IsPreconnected (f '' connectedComponentIn S z) :=
    (isPreconnected_connectedComponentIn : IsPreconnected (connectedComponentIn S z)).image f
      ((projection_continuous X).comp E.continuous).continuousOn
  exact hpre.subset_connectedComponentIn (mem_image_of_mem f (mem_connectedComponentIn hz))
    (by rintro _ ⟨u, hu, rfl⟩; exact hsub hu) (mem_image_of_mem f hv)

end Bolza.TorusSideHandleWalls
