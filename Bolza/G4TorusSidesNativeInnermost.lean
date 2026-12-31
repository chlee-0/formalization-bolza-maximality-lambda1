/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesInnermostReturn
public import Bolza.G4TorusSidesDevelopedLiftFamily
import Bolza.G4TorusSidesCompactContactFibres

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesNativeInnermost

open Set Topology TauCeti PaperSkeleton.Model PaperSkeleton.ClosedGeodesics
open G4TorusSidesReturnRegion G4TorusSidesSmallerReturn G4TorusSidesInnermostReturn
open G4TorusSidesDevelopedLiftFamily G4TorusSidesCompactContactFibres
open scoped UpperHalfPlane

variable {X : Surface} {g : X.group}

/-- Apply planar descent to the full lift families of the two native
traces. Compactness and finite native contacts give the finite
contact set required for the descent. -/
theorem exists_native_innermost_return (a : AxisData X g) (e : ℍ ≃ₜ ℂ)
    (G H : C(ℝ, ℍ)) (hiG : Function.Injective G) (hiH : Function.Injective H)
    (hG : ∀ t : ℝ, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t))
    (hH : ∀ t : ℝ, H (t + 1) = (g : ℍ ≃ᵢ ℍ) (H t))
    (hpiG : InjOn (X.projection ∘ G) (Ico (0 : ℝ) 1))
    (hpiH : InjOn (X.projection ∘ H) (Ico (0 : ℝ) 1))
    (hfinite : (range (X.projection ∘ G) ∩ range (X.projection ∘ H)).Finite)
    (D : ReturnRegion (developedLift (X := X) e G) (developedLift (X := X) e H)) :
    ∃ E : ReturnRegion (developedLift (X := X) e G) (developedLift (X := X) e H),
      E.region ⊆ D.region ∧
      ((X.projection ∘ e.symm) ⁻¹' (range (X.projection ∘ G) ∪ range (X.projection ∘ H)))
        ∩ E.region = E.rim := by
  let L := developedLift (X := X) e G
  let M := developedLift (X := X) e H
  have hiL (k : X.group) : Function.Injective (L k) :=
    e.injective.comp ((k : ℍ ≃ᵢ ℍ).injective.comp hiG)
  have hiM (k : X.group) : Function.Injective (M k) :=
    e.injective.comp ((k : ℍ ≃ᵢ ℍ).injective.comp hiH)
  have hA := (D.region_properties hiL hiM).1
  have hcompact := finite_compact_preimage X (e.isCompact_preimage.mpr hA) hfinite
  have hf : (D.region ∩ (trace L ∩ trace M)).Finite := by
    apply (hcompact.image (e : ℍ → ℂ)).subset
    rintro z ⟨hz, hL, hM⟩
    have hzL : X.projection (e.symm z) ∈ range (X.projection ∘ G) :=
      (developed_trace_eq_preimage e G).subset hL
    have hzM : X.projection (e.symm z) ∈ range (X.projection ∘ H) :=
      (developed_trace_eq_preimage e H).subset hM
    exact ⟨e.symm z, ⟨by rwa [mem_preimage, e.apply_symm_apply], hzL, hzM⟩,
      e.apply_symm_apply z⟩
  obtain ⟨E, hsub, hd⟩ := exists_innermost_return D hiL hiM
    (developed_lifts_equal_or_disjoint e G hG hpiG)
    (developed_lifts_equal_or_disjoint e H hH hpiH)
    (isCompact_preimage_developedLift a e G hG)
    (isCompact_preimage_developedLift a e H hH) hf
  refine ⟨E, hsub, ?_⟩
  rw [preimage_union, ← developed_trace_eq_preimage e G, ← developed_trace_eq_preimage e H]
  exact traces_on_innermost_rim E hiL hiM hd

end Bolza.G4TorusSidesNativeInnermost
