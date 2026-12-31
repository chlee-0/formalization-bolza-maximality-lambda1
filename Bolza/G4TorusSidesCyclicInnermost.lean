/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesNativeInnermost
public import Bolza.G4TorusSidesUniversalReturn

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesCyclicInnermost

open Set Topology TauCeti PaperSkeleton.Model PaperSkeleton.ClosedGeodesics
open G4AmbientBridgeCylinder
open G4TorusSidesReturnRegion G4TorusSidesDevelopedLiftFamily
open G4TorusSidesUniversalReturn G4TorusSidesNativeInnermost
open scoped UpperHalfPlane

/-- Select a region with empty interior traces from a cyclic return.
The starting return may use the core or a foreign translate. -/
theorem exists_innermost_of_cyclic_return {X : Surface} {g : X.group}
    (a : AxisData X g) (G H : C(ℝ, ℍ)) (hiG : Function.Injective G) (hiH : Function.Injective H)
    (hG : ∀ t : ℝ, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t))
    (hH : ∀ t : ℝ, H (t + 1) = (g : ℍ ≃ᵢ ℍ) (H t))
    (hpiG : InjOn (X.projection ∘ G) (Ico (0 : ℝ) 1))
    (hpiH : InjOn (X.projection ∘ H) (Ico (0 : ℝ) 1))
    (hfinite : (range (X.projection ∘ G) ∩ range (X.projection ∘ H)).Finite)
    (k : X.group) {s t : ℝ} (hst : s < t)
    (hs : cylinderPoint a ((k : ℍ ≃ᵢ ℍ) (H s)) ∈ range (cylinderPoint a ∘ G))
    (ht : cylinderPoint a ((k : ℍ ≃ᵢ ℍ) (H t)) ∈ range (cylinderPoint a ∘ G))
    (hgap : ∀ r ∈ Ioo s t,
      cylinderPoint a ((k : ℍ ≃ᵢ ℍ) (H r)) ∉ range (cylinderPoint a ∘ G)) :
    let e := planeDevelopment a
    ∃ E : ReturnRegion (developedLift (X := X) e G) (developedLift (X := X) e H),
      ((X.projection ∘ e.symm) ⁻¹' (range (X.projection ∘ G) ∪ range (X.projection ∘ H)))
        ∩ E.region = E.rim := by
  let e := planeDevelopment a
  let K : C(ℝ, ℍ) := ⟨fun r => (k : ℍ ≃ᵢ ℍ) (H r),
    (k : ℍ ≃ᵢ ℍ).continuous.comp H.continuous⟩
  obtain ⟨u, v, huv, hu, hv, hmeet, _, _⟩ :=
    exists_planar_banks_of_cyclic_return a G K hiG ((k : ℍ ≃ᵢ ℍ).injective.comp hiH)
      hG hst hs ht hgap
  have hone (r : ℝ) : developedLift e G (1 : X.group) r = e (G r) := by
    change e (((1 : X.group) : ℍ ≃ᵢ ℍ) (G r)) = e (G r)
    simp
  let D : ReturnRegion (developedLift (X := X) e G) (developedLift (X := X) e H) :=
    ⟨1, k, u, v, s, t, huv,
      (hone u).trans (congrArg e hu), (hone v).trans (congrArg e hv), by
        have he : (developedLift e G (1 : X.group) : ℝ → ℂ) = e ∘ G := funext hone
        change (developedLift e G (1 : X.group)) '' uIcc u v ∩
          (e ∘ K) '' uIcc s t = {developedLift e G (1 : X.group) u, developedLift e G 1 v}
        rw [he, uIcc_of_le hst.le]
        exact hmeet⟩
  obtain ⟨E, _, hE⟩ := exists_native_innermost_return a e G H hiG hiH
    hG hH hpiG hpiH hfinite D
  exact ⟨E, hE⟩

end Bolza.G4TorusSidesCyclicInnermost
