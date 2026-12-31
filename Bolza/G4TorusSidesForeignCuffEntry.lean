/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesForeignLiftEmbedding
public import Bolza.G4AmbientBridgeLift
import Bolza.G4TorusSidesCompactReturnBracket

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesForeignCuffEntry

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.ClosedGeodesics PaperSkeleton.ClosedGeodesicsAxis
open PaperSkeleton.Straightening.AxisTranslations (Primitive)
open PaperSkeleton.Straightening.SimpleGeodesics (simpleGeodesic_axis_injective)
open PaperSkeleton.MetricPants.FermiStrips (chart chart_axis)
open G4AmbientBridgeCylinder G4TorusSidesForeignLiftEmbedding
open G4TorusSidesForeignLift (isCompact_preimage_of_foreign_lift)
open G4TorusSidesCompactReturnBracket (exists_frontier_return)
open scoped UpperHalfPlane

/-- One interior visit of a foreign cuff lift to the marked cylinder
annulus yields a return with distinct native endpoints on the
compact moving trace. The return's interior stays in the annulus. -/
theorem exists_return_of_foreign_cuff_entry {X : Surface} {g : X.group}
    (a : AxisData X g) (hg : Primitive g) (ξ : SimpleGeodesic X)
    (hξ : Represents X g ξ.path) (hlen : ξ.length = translationLength X g)
    {k : X.group} (hk : ¬ ∃ n : ℤ, k = g ^ n)
    {A P : Set Cylinder} (hA : IsCompact A)
    (hfront : frontier A = P ∪ ({0} ×ˢ (univ : Set UnitAddCircle)))
    (hP : InjOn (cylinderProjection a) P)
    {u : ℝ} (hu : cylinderPoint a ((k : ℍ ≃ᵢ ℍ) (axisLift a u)) ∈ interior A) :
    ∃ s t : ℝ, s < u ∧ u < t ∧
      cylinderPoint a ((k : ℍ ≃ᵢ ℍ) (axisLift a s)) ∈ P ∧
      cylinderPoint a ((k : ℍ ≃ᵢ ℍ) (axisLift a t)) ∈ P ∧
      cylinderProjection a (cylinderPoint a ((k : ℍ ≃ᵢ ℍ) (axisLift a s))) ≠
        cylinderProjection a (cylinderPoint a ((k : ℍ ≃ᵢ ℍ) (axisLift a t))) ∧
      ∀ w ∈ Ioo s t, cylinderPoint a ((k : ℍ ≃ᵢ ℍ) (axisLift a w)) ∈ interior A := by
  let G : C(ℝ, ℍ) := ⟨axisLift a, by
    rw [show axisLift a = (fun t => chart a (0, t)) from
      funext fun t => (chart_axis a t).symm]
    exact (chart a).continuous.comp (continuous_const.prodMk continuous_id)⟩
  let H (t : ℝ) := cylinderPoint a ((k : ℍ ≃ᵢ ℍ) (G t))
  have hcont : Continuous H := (cylinderPoint_openQuotient a).continuous.comp
    ((k : ℍ ≃ᵢ ℍ).continuous.comp G.continuous)
  have hperiod : InjOn (X.projection ∘ G) (Ico (0 : ℝ) 1) :=
    simpleGeodesic_axis_injective ξ a hξ hlen
  have hcompact : IsCompact (H ⁻¹' A) :=
    isCompact_preimage_of_foreign_lift a hg G (axisLift_add_one a) hk hA
  have hinj : Function.Injective H :=
    foreign_lift_injective a G (axisLift_add_one a) hperiod hg hk
  have hdis := foreign_lift_disjoint_base a G (axisLift_add_one a) hperiod hk
  have hcore : ({0} ×ˢ (univ : Set UnitAddCircle)) ⊆ range (cylinderPoint a ∘ G) := by
    rintro ⟨r, θ⟩ ⟨hr, _⟩
    have hr' : r = 0 := hr
    subst r
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    exact ⟨t, cylinderPoint_axis a t⟩
  obtain ⟨s, t, hsu, hut, hs, ht, hspan⟩ :=
    exists_frontier_return H hcont hA.isClosed hcompact hu
  have hmem (w : ℝ) (hw : H w ∈ frontier A) : H w ∈ P := by
    rw [hfront] at hw
    exact hw.resolve_right (fun hc => disjoint_left.mp hdis (mem_range_self w) (hcore hc))
  have hsP := hmem s hs
  have htP := hmem t ht
  exact ⟨s, t, hsu, hut, hsP, htP,
    fun he => (hsu.trans hut).ne (hinj (hP hsP htP he)), hspan⟩

end Bolza.G4TorusSidesForeignCuffEntry
