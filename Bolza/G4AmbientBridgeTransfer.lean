/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientBridgeBoundary
public import Bolza.G4AmbientBridgeDescent
public import Bolza.G4TorusSidesAnnulusBank

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientBridgeTransfer

open Set Topology Bolza.PaperSkeleton
open Model Geodesics ClosedGeodesics
open Bolza.G4AmbientBridgeCylinder Bolza.G4AmbientBridgeLift Bolza.G4AmbientBridgeBoundary
open Bolza.G4AmbientBridgeDescent (injOn_of_boundary_separation)
open Bolza.G4TorusSidesAnnulusBank (level)

private theorem level_trans_image {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {K : Set Y} {f : Y → Z} (C : unitInterval × UnitAddCircle ≃ₜ K)
    (D : K ≃ₜ f '' K) (hD : ∀ x, (D x).val = f x.val) (t : unitInterval) :
    level (C.trans D) t = f '' level C t := by
  ext z
  constructor
  · rintro ⟨θ, rfl⟩
    exact ⟨(C (t, θ)).val, mem_range_self θ, (hD _).symm⟩
  · rintro ⟨_, ⟨θ, rfl⟩, hz⟩
    exact ⟨θ, (hD _).trans hz⟩

private theorem projected_loop_range {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {y : Y} {z : Z} (P : Path y y) (q : Path z z) {f : Y → Z}
    (hf : f ∘ P = q) : f '' range P = range q := by
  rw [← range_comp, hf]

/-- Once the cyclic cylinder contains the marked annulus and its
interior misses the two projected ends, the annulus embeds in the
original surface with both trace labels unchanged. -/
theorem marked_bridge_of_cylinder {X : Surface} {g : X.group} (a : AxisData X g)
    (ξ : SimpleGeodesic X) (hξ : Represents X g ξ.path)
    (hlen : ξ.length = translationLength X g) {x : X.carrier} (q : Path x x)
    (hq : InjOn q {t : unitInterval | (t : ℝ) < 1})
    (hd : Disjoint (range q) (range ξ.path)) {z : Cylinder} (Q : Path z z)
    (hp : cylinderProjection a ∘ Q = q) {K : Set Cylinder}
    (C : unitInterval × UnitAddCircle ≃ₜ K)
    (h₀ : level C 0 = range Q) (h₁ : level C 1 = {0} ×ˢ (univ : Set UnitAddCircle))
    (hfront : frontier K = level C 0 ∪ level C 1)
    (hgap : Disjoint (cylinderProjection a '' interior K) (range q ∪ range ξ.path)) :
    ∃ E : unitInterval × UnitAddCircle ≃ₜ cylinderProjection a '' K,
      level E 0 = range q ∧ level E 1 = range ξ.path := by
  letI positiveCirclePeriod : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  let f := cylinderProjection a
  have hr : range ((Subtype.val : K → Cylinder) ∘ C) = K := by
    rw [C.surjective.range_comp, Subtype.range_val]
  have hc := continuous_subtypeVal.comp C.continuous
  have hK : IsCompact K := hr ▸ isCompact_range hc
  have hconn : IsPreconnected K := hr ▸ isPreconnected_range hc
  have hF : (frontier K).Nonempty := by
    rw [hfront]
    exact ⟨(C (0, 0)).val, Or.inl (mem_range_self 0)⟩
  have hf₀ : f '' level C 0 = range q := by
    rw [h₀]
    exact projected_loop_range Q q hp
  have hf₁ : f '' level C 1 = range ξ.path := by
    rw [h₁]
    exact projected_core ξ a hξ hlen
  have hi₀ : InjOn f (level C 0) := by
    rw [h₀]
    exact injective_on_lifted_trace Q q hp hq
  have hi₁ : InjOn f (level C 1) := by
    rw [h₁]
    exact core_injective a ξ hξ hlen
  have hb : InjOn f (frontier K) := by
    rw [hfront]
    intro u hu v hv huv
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact hi₀ hu hv huv
    · have hq' : f u ∈ range q := hf₀ ▸ mem_image_of_mem f hu
      have hξ' : f v ∈ range ξ.path := hf₁ ▸ mem_image_of_mem f hv
      exact (disjoint_left.mp hd hq' (huv.symm ▸ hξ')).elim
    · have hq' : f v ∈ range q := hf₀ ▸ mem_image_of_mem f hv
      have hξ' : f u ∈ range ξ.path := hf₁ ▸ mem_image_of_mem f hu
      exact (disjoint_left.mp hd hq' (huv ▸ hξ')).elim
    · exact hi₁ hu hv huv
  have hsep : Disjoint (f '' interior K) (f '' frontier K) := by
    rw [hfront, image_union, hf₀, hf₁]
    exact hgap
  have hi := injOn_of_boundary_separation (cylinderProjection_continuous a)
    (cylinderProjection_open a) hK hconn hF
    (fun x _ => cylinderProjection_locally_injective a x) hb hsep
  letI compactRegion : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F : K → X.carrier := f ∘ Subtype.val
  have hFc : Continuous F := (cylinderProjection_continuous a).comp continuous_subtypeVal
  have hFi : Function.Injective F := fun p q h => Subtype.ext (hi p.property q.property h)
  have hFr : range F = f '' K := by
    rw [range_comp, Subtype.range_val]
  let D := (hFc.isClosedEmbedding hFi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hFr)
  have hD (x : K) : (D x).val = f x.val := rfl
  exact ⟨C.trans D, (level_trans_image C D hD 0).trans hf₀, (level_trans_image C D hD 1).trans hf₁⟩

end Bolza.G4AmbientBridgeTransfer
