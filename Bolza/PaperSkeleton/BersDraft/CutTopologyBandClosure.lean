/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyTruncation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.AddCircle.Real

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyBandClosure

open Set Topology Model Geodesics CutTopologyCuffCylinder CutTopologyTruncation

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}

private def closedRadius (s : Icc (-1 : ℝ) 1) : Radial :=
  ⟨s.val, ⟨by linarith only [s.property.1], by linarith only [s.property.2]⟩⟩

private theorem closed_radial_band_compact :
    IsCompact ({u : Radial × UnitAddCircle | |u.1.val| ≤ 1}) := by
  letI compactInterval : CompactSpace (Icc (-1 : ℝ) 1) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  let f : Icc (-1 : ℝ) 1 × UnitAddCircle → Radial × UnitAddCircle :=
    fun u => (closedRadius u.1, u.2)
  have hc : Continuous closedRadius := continuous_subtypeVal.subtype_mk _
  have hf : Continuous f := (hc.comp continuous_fst).prodMk continuous_snd
  have hrange : range f = {u : Radial × UnitAddCircle | |u.1.val| ≤ 1} := by
    ext u
    constructor
    · rintro ⟨v, rfl⟩
      exact abs_le.mpr v.1.property
    · intro hu
      exact ⟨(⟨u.1.val, abs_le.mp hu⟩, u.2), Prod.ext (Subtype.ext rfl) rfl⟩
  rw [← hrange]
  exact isCompact_range hf

private theorem closure_radial_band :
    closure ({u : Radial × UnitAddCircle | |u.1.val| < 1}) =
      {u : Radial × UnitAddCircle | |u.1.val| ≤ 1} := by
  let f : Radial × UnitAddCircle → ℝ × UnitAddCircle := fun u => (u.1.val, u.2)
  have hf : IsOpenEmbedding f := isOpen_Ioo.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  have hopen : {u : Radial × UnitAddCircle | |u.1.val| < 1} =
      f ⁻¹' (Ioo (-1 : ℝ) 1 ×ˢ (univ : Set UnitAddCircle)) := by
    ext u
    change |u.1.val| < 1 ↔ u.1.val ∈ Ioo (-1 : ℝ) 1 ∧ u.2 ∈ (univ : Set UnitAddCircle)
    exact ⟨fun h => ⟨abs_lt.mp h, mem_univ _⟩, fun h => abs_lt.mpr h.1⟩
  rw [hopen, ← hf.isOpenMap.preimage_closure_eq_closure_preimage hf.continuous,
    closure_prod_eq, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1), closure_univ]
  ext u
  change (u.1.val ∈ Icc (-1 : ℝ) 1 ∧ u.2 ∈ (univ : Set UnitAddCircle)) ↔ |u.1.val| ≤ 1
  exact ⟨fun h => abs_le.mpr h.1, fun h => ⟨abs_le.mp h, mem_univ _⟩⟩

/-- A closed band is compact in the supplied surface and stays inside its own tube. -/
def closedBand (A : CuffCollars c) (i : Fin 3) : Set X.carrier :=
  ambientChart A i '' {u | |u.1.val| ≤ 1}

theorem closedBand_compact (A : CuffCollars c) (i : Fin 3) : IsCompact (closedBand A i) :=
  closed_radial_band_compact.image (ambientChart_openEmbedding A i).continuous

theorem closure_removedBand (A : CuffCollars c) (i : Fin 3) :
    closure (removedBand A i) = closedBand A i := by
  refine le_antisymm (closure_minimal ?_ (closedBand_compact A i).isClosed) ?_
  · apply image_mono
    intro u hu
    change |u.1.val| < (1 : ℝ) at hu
    change |u.1.val| ≤ (1 : ℝ)
    exact hu.le
  · change ambientChart A i '' _ ⊆ closure (ambientChart A i '' _)
    rw [← closure_radial_band]
    exact image_closure_subset_closure_image (ambientChart_openEmbedding A i).continuous

end Bolza.PaperSkeleton.BersDraft.CutTopologyBandClosure
