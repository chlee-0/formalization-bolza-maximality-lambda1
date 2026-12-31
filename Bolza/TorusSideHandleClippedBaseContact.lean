/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleClippedBaseDeck
public import Bolza.TorusSideHandleClippedBaseSameLift
import Bolza.PaperSkeleton.Straightening.Simplicity

@[expose] public section
set_option autoImplicit false

namespace Bolza.TorusSideHandleClippedBaseContact

open Set PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.Straightening.Simplicity (projection_eq_iff_deck)
open PaperSkeleton.BersDraft.CutMeshFanBases
open PaperSkeleton.BersDraft.CutMeshTriangleBoundary
open TorusTwoHoledCutMarkedClipping TorusTwoHoledCutClippedTriangles
open TorusSideHandleClippedBaseDeck TorusSideHandleClippedBaseSameLift
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {o : ℍ}

/-- Native lifts of the same point on two open parent bases determine
a deck transport of the whole unordered endpoint pair. -/
theorem clipped_base_pair_of_projected_contact (P : MarkedClipping c o)
    {q r : Face P} {u v : ℍ}
    (hu : u ∈ openSpoke (baseLeft q.2) (baseRight q.2))
    (hv : v ∈ openSpoke (baseLeft r.2) (baseRight r.2))
    (he : X.projection u = X.projection v) :
    ∃ g : X.group, (g : ℍ ≃ᵢ ℍ) u = v ∧
      s((g : ℍ ≃ᵢ ℍ) (baseLeft q.2), (g : ℍ ≃ᵢ ℍ) (baseRight q.2)) =
        s(baseLeft r.2, baseRight r.2) := by
  obtain ⟨g, hgu⟩ := (projection_eq_iff_deck X u v).mp he
  refine ⟨g, hgu, Sym2.eq_iff.mpr ?_⟩
  by_cases hg : g = 1
  · subst g
    have huv : u = v := hgu
    exact clipped_base_same_lift_endpoints P hu (huv.symm ▸ hv)
  · have hinv : g⁻¹ ≠ 1 := fun h => hg (inv_eq_one.mp h)
    have hgu' : ((g⁻¹ : X.group) : ℍ ≃ᵢ ℍ).symm u = v := hgu
    exact clipped_base_deck_endpoints P hu hv g⁻¹ hinv hgu'

end Bolza.TorusSideHandleClippedBaseContact
