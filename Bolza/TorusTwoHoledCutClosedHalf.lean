/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutIndexedHalfTubes
public import Bolza.PaperSkeleton.BersDraft.CutTopologyClosedHalfCompression

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutClosedHalf

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder (Radial)
open PaperSkeleton.BersDraft.CutTopologyTruncation (signedRadius)
open PaperSkeleton.BersDraft.CutTopologyHalfPatches (halfRadius signedValue)
open PaperSkeleton.BersDraft.CutTopologyClosedHalfCompression (closedHalfRadius)
open PaperSkeleton.BersDraft.CutTopologyClosedRadialCompression (compressRadius compressRadius_continuous compressRadius_zero)
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedBands TorusTwoHoledCutIndexedHalfTubes

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X}

/-- The closed formula sends the signed point at radius zero to its
physical boundary bank of the compact truncation. -/
def closedHalf (A : Collars c) (q : Fin n × Bool)
    (p : Ico (0 : ℝ) 2 × UnitAddCircle) : X.carrier :=
  ambientChart A q.1 (closedHalfRadius q.2 p.1, p.2)

theorem closedHalf_continuous (A : Collars c) (q : Fin n × Bool) :
    Continuous (closedHalf A q) := by
  have hc : Continuous (fun r : Ico (0 : ℝ) 2 => compressRadius r.val) :=
    compressRadius_continuous.comp continuous_subtypeVal
  have hs (b : Bool) : Continuous (fun r : Ico (0 : ℝ) 2 => signedValue b (compressRadius r.val)) := by
    cases b
    · exact hc.neg
    · exact hc
  have hr : Continuous (closedHalfRadius q.2) := (hs q.2).subtype_mk _
  exact (ambientChart_openEmbedding A q.1).continuous.comp
    ((hr.comp continuous_fst).prodMk continuous_snd)

theorem closedHalf_at_zero (A : Collars c) (q : Fin n × Bool) (r : Ico (0 : ℝ) 2)
    (θ : UnitAddCircle) (hr : r.val = 0) :
    closedHalf A q (r, θ) = ambientChart A q.1 (signedRadius q.2, θ) := by
  apply congrArg (ambientChart A q.1)
  refine Prod.ext (Subtype.ext ?_) rfl
  change signedValue q.2 (compressRadius r.val) = (signedRadius q.2).val
  rw [hr, compressRadius_zero]
  cases q.2 <;> rfl

end Bolza.TorusTwoHoledCutClosedHalf
