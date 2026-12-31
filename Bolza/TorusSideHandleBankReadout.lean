/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleActualCoreReadout
public import Bolza.TorusTwoHoledCutSignedExtension
public import Bolza.TorusSideHandleCollapseSign
import all Bolza.TorusSideHandleActualCoreReadout
import Bolza.TorusSideHandleCollarCollapse
import Mathlib.Tactic.NormNum

@[expose] public section
set_option autoImplicit false

namespace Bolza.TorusSideHandleBankReadout

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics PaperSkeleton.BersDraft
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder (Radial)
open PaperSkeleton.BersDraft.CutTopologyTruncation (signedRadius)
open PaperSkeleton.BersDraft.CutTopologyHalfPatches (signedValue)
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedBands
open TorusTwoHoledCutCompatibleCore TorusTwoHoledCutSignedExtension
open TorusSideHandleActualCoreReadout TorusSideHandleClosedReadout TorusSideHandleCollarCollapse
open TorusSideHandleRadialCollapse TorusSideHandleCollapseSign

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X}

/-- The ambient collapse restricts to the inverse readout for the actual
compression, with its chart formula available on both banks. -/
theorem exists_actual_readout_with_chart {A : Collars c} (C : CompatibleCore A) :
    ∃ F : C(X.carrier, X.carrier),
      (∀ (i : Fin n) (u : Radial × UnitAddCircle),
        F (ambientChart A i u) = ambientChart A i (collapseRadius u.1, u.2)) ∧
      ∀ k : Fin C.core.count,
        ExtendsInverseCompression C.core k (F.comp ⟨Subtype.val, continuous_subtypeVal⟩) := by
  obtain ⟨F, hTube, hFar⟩ := exists_collarCollapse A
  refine ⟨F, hTube, fun k y => ?_⟩
  let x := (C.core.compress k).symm y
  have hx : x.val ∈ clearAt A 0 := by
    rw [clearAt_zero, ← C.core.cover]
    exact mem_iUnion.mpr ⟨k, x.property⟩
  have he : (C.compression.map ⟨x.val, hx⟩).val = y.val :=
    (C.restriction k x hx).symm.trans
      (congrArg (fun z : interior (C.core.piece k) => z.val) ((C.core.compress k).apply_symm_apply y))
  exact (congrArg F he).symm.trans (collapse_after_compress C.compression F hTube hFar ⟨x.val, hx⟩)

/-- The readout sends a signed bank to the original cuff and preserves
the bank angular coordinate. -/
theorem readout_on_bank {A : Collars c} (F : C(X.carrier, X.carrier))
    (hF : ∀ (i : Fin n) (u : Radial × UnitAddCircle),
      F (ambientChart A i u) = ambientChart A i (collapseRadius u.1, u.2))
    (q : Fin n × Bool) (θ : UnitAddCircle) :
    F (ambientChart A q.1 (signedRadius q.2, θ)) =
      ambientChart A q.1 (CutTopologyCuffCylinder.center, θ) := by
  have hr (b : Bool) : |(signedRadius b).val| ≤ 1 := by
    cases b <;> norm_num [signedRadius]
  have hz : collapseRadius (signedRadius q.2) = CutTopologyCuffCylinder.center :=
    Subtype.ext (collapseRadius_zero_of_abs_le_one _ (hr q.2))
  rw [hF, hz]

/-- Projection equality on one signed bank identifies the points of the
cut, because the collar chart still records the angular coordinate. -/
theorem readout_injOn_bank {A : Collars c} (F : C(X.carrier, X.carrier))
    (hF : ∀ (i : Fin n) (u : Radial × UnitAddCircle),
      F (ambientChart A i u) = ambientChart A i (collapseRadius u.1, u.2))
    (q : Fin n × Bool) : InjOn F (bank A q) := by
  rintro _ ⟨θ, rfl⟩ _ ⟨φ, rfl⟩ h
  change F (ambientChart A q.1 (signedRadius q.2, θ)) =
    F (ambientChart A q.1 (signedRadius q.2, φ)) at h
  rw [readout_on_bank F hF q θ, readout_on_bank F hF q φ] at h
  have ht := (ambientChart_openEmbedding A q.1).injective h
  have hθφ : θ = φ := congrArg Prod.snd ht
  exact congrArg (fun a => (A.chart q.1 (signedRadius q.2, a)).val) hθφ

/-- A cut neighborhood of a bank has readout in its weak signed
half-tube, including the cuff itself. -/
theorem exists_bank_readout_neighborhood {A : Collars c} (F : C(X.carrier, X.carrier))
    (hF : ∀ (i : Fin n) (u : Radial × UnitAddCircle),
      F (ambientChart A i u) = ambientChart A i (collapseRadius u.1, u.2))
    (q : Fin n × Bool) {z : X.carrier} (hz : z ∈ bank A q) :
    ∃ V : Set X.carrier, IsOpen V ∧ z ∈ V ∧
      ∀ y ∈ V, ∃ h : F y ∈ A.tube q.1,
        0 ≤ signedValue q.2 (radius A q.1 ⟨F y, h⟩) := by
  let U : Set (Radial × UnitAddCircle) := {u | 0 < signedValue q.2 u.1.val}
  have hc (b : Bool) : Continuous (fun u : Radial × UnitAddCircle => signedValue b u.1.val) := by
    have hv : Continuous (fun u : Radial × UnitAddCircle => u.1.val) :=
      continuous_subtypeVal.comp continuous_fst
    cases b
    · simpa [signedValue] using hv.neg
    · simpa [signedValue] using hv
  refine ⟨ambientChart A q.1 '' U,
    (ambientChart_openEmbedding A q.1).isOpenMap _ (isOpen_lt continuous_const (hc q.2)), ?_, ?_⟩
  · obtain ⟨θ, rfl⟩ := hz
    refine ⟨(signedRadius q.2, θ), ?_, rfl⟩
    change 0 < signedValue q.2 (signedRadius q.2).val
    cases q.2 <;> norm_num [signedValue, signedRadius]
  · rintro _ ⟨u, hu, rfl⟩
    rw [hF]
    refine ⟨(A.chart q.1 (collapseRadius u.1, u.2)).property, ?_⟩
    change 0 ≤ signedValue q.2 (((A.chart q.1).symm (A.chart q.1 (collapseRadius u.1, u.2))).1.val)
    rw [(A.chart q.1).symm_apply_apply]
    exact collapseRadius_nonnegative q.2 u.1 (le_of_lt hu)

end Bolza.TorusSideHandleBankReadout
