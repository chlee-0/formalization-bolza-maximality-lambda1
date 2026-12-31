/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleCollarCollapse
public import Bolza.TorusTwoHoledCutCompressionFormula
import all Bolza.TorusSideHandleActualCoreReadout
import Bolza.TorusSideHandleCollapseSign
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaClosedCollar

open Set PaperSkeleton.Model PaperSkeleton.Geodesics
open CutTopologyTruncation (signedRadius)
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedBands
open TorusTwoHoledCutCompressionFormula TorusSideHandleCollarCollapse
open TorusSideHandleRadialCollapse TorusSideHandleCollapseSign TorusSideHandleActualCoreReadout

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X}

private theorem collapse_bank_radius (b : Bool) :
    collapseRadius (signedRadius b) = CutTopologyCuffCylinder.center := by
  apply Subtype.ext
  exact collapseRadius_zero_of_abs_le_one (signedRadius b) (by
    cases b <;> norm_num [signedRadius])

/-- The inverse of open collar compression extends across both banks.
Each signed bank maps onto the original cuff under the same map. -/
theorem exists_collapse_with_bank_images (A : Collars c) :
    ∃ (E : clearAt A 0 ≃ₜ clearAt A 1) (F : C(X.carrier, X.carrier)),
      (∀ y : clearAt A 1, F y.val = (E.symm y).val) ∧
      ∀ q : Fin n × Bool, F '' bank A q = range (c q.1).path := by
  obtain ⟨C⟩ := exists_compression_formula A
  obtain ⟨F, hTube, hFar⟩ := exists_collarCollapse A
  refine ⟨C.map, F, ?_, ?_⟩
  · intro y
    have h := collapse_after_compress C F hTube hFar (C.map.symm y)
    rwa [C.map.apply_symm_apply] at h
  · intro q
    have hcenter (θ : UnitAddCircle) :
        F (ambientChart A q.1 (signedRadius q.2, θ)) =
          ambientChart A q.1 (CutTopologyCuffCylinder.center, θ) := by
      rw [hTube, collapse_bank_radius]
    rw [← A.centerTrace q.1]
    ext x
    constructor
    · rintro ⟨y, ⟨θ, hθ⟩, hy⟩
      have he : ambientChart A q.1 (signedRadius q.2, θ) = y := hθ
      exact ⟨θ, (hcenter θ).symm.trans ((congrArg F he).trans hy)⟩
    · rintro ⟨θ, hθ⟩
      exact ⟨ambientChart A q.1 (signedRadius q.2, θ), ⟨θ, rfl⟩, (hcenter θ).trans hθ⟩

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaClosedCollar
