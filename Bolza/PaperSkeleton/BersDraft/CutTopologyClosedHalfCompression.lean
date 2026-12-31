/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyHalfPatches
public import Bolza.PaperSkeleton.BersDraft.CutTopologyClosedRadialCompression
import Bolza.PaperSkeleton.BersDraft.CutTopologyCoreCharts
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyClosedHalfCompression

open Set Topology Model Geodesics CutTopologyCuffCylinder CutTopologyTruncation
open CutTopologyHalfPatches CutTopologyClosedRadialCompression CutTopologyCoreCharts

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}

/-- Apply the signed collar compression formula even at the cuff itself. -/
def closedHalfRadius (b : Bool) (r : Ico (0 : ℝ) 2) : Radial :=
  ⟨signedValue b (compressRadius r.val), by
    have h := compressRadius_mem_closed r.property
    cases b
    · change -2 < -compressRadius r.val ∧ -compressRadius r.val < 2
      exact ⟨by linarith only [h.2], by linarith only [h.1]⟩
    · change -2 < compressRadius r.val ∧ compressRadius r.val < 2
      exact ⟨by linarith only [h.1], h.2⟩⟩

/-- The closed-half collar map to the actual surface. -/
def closedHalfCompression (A : CuffCollars c) (q : Fin 3 × Bool)
    (p : Ico (0 : ℝ) 2 × UnitAddCircle) : X.carrier :=
  ambientChart A q.1 (closedHalfRadius q.2 p.1, p.2)

theorem closedHalfCompression_continuous (A : CuffCollars c) (q : Fin 3 × Bool) :
    Continuous (closedHalfCompression A q) := by
  have hc : Continuous (compressRadius ∘ (Subtype.val : Ico (0 : ℝ) 2 → ℝ)) :=
    compressRadius_continuous.comp continuous_subtypeVal
  have hs (b : Bool) : Continuous (fun r : Ico (0 : ℝ) 2 => signedValue b (compressRadius r.val)) := by
    cases b
    · exact hc.neg
    · exact hc
  have hr : Continuous (closedHalfRadius q.2) := (hs q.2).subtype_mk _
  exact (ambientChart_openEmbedding A q.1).continuous.comp
    ((hr.comp continuous_fst).prodMk continuous_snd)

theorem closedHalfCompression_mem_core (A : CuffCollars c) (q : Fin 3 × Bool)
    (p : Ico (0 : ℝ) 2 × UnitAddCircle) : closedHalfCompression A q p ∈ truncatedCore A := by
  apply (chart_inCore_iff A q.1 (closedHalfRadius q.2 p.1, p.2)).mpr
  have h := compressRadius_mem_closed p.1.property
  change 1 ≤ |signedValue q.2 (compressRadius p.1.val)|
  have hrad (b : Bool) : 1 ≤ |signedValue b (compressRadius p.1.val)| := by
    cases b
    · change 1 ≤ |-compressRadius p.1.val|
      rw [abs_neg]
      exact h.1.trans (le_abs_self _)
    · exact h.1.trans (le_abs_self _)
  exact hrad q.2

theorem closedHalfCompression_at_zero (A : CuffCollars c) (q : Fin 3 × Bool)
    (r : Ico (0 : ℝ) 2) (θ : UnitAddCircle) (hr : r.val = 0) :
    closedHalfCompression A q (r, θ) = boundaryMap A q θ := by
  change ambientChart A q.1 (closedHalfRadius q.2 r, θ) = ambientChart A q.1 (signedRadius q.2, θ)
  apply congrArg (ambientChart A q.1)
  refine Prod.ext (Subtype.ext ?_) rfl
  change signedValue q.2 (compressRadius r.val) = (signedRadius q.2).val
  rw [hr, compressRadius_zero]
  cases q.2 <;> rfl

theorem closedHalfCompression_eq_open (A : CuffCollars c) (q : Fin 3 × Bool)
    (p : Ioo (0 : ℝ) 2 × UnitAddCircle) :
    closedHalfCompression A q (⟨p.1.val, p.1.property.1.le, p.1.property.2⟩, p.2) =
      halfMap A zero_le_one q (radialInteriorEquiv p.1, p.2) := by
  apply congrArg (ambientChart A q.1)
  refine Prod.ext (Subtype.ext ?_) rfl
  change signedValue q.2 (compressRadius p.1.val) = signedValue q.2 (radialInteriorEquiv p.1).val
  rw [radialInteriorEquiv_val]

end Bolza.PaperSkeleton.BersDraft.CutTopologyClosedHalfCompression
