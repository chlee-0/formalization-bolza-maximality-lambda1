/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Authors: The Tau Ceti contributors
SPDX-License-Identifier: Apache-2.0

Adapted from https://github.com/TauCetiProject/TauCeti
at commit f98bd9c3c208db35fc8f57a4d28b8c152fb83008,
TauCeti/Topology/Covering/Pullback.lean, lines 65–123.
Changes: specialize to the eighth power and the Bolza radicand, use the
explicit equation subtype, and use the pinned Mathlib's continuity lemmas.
-/
module

public import Bolza.R2CCyclicCoverIdentification.Base
public import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Tactic.NormNum

public section

namespace Bolza.R2CCyclicCoverIdentification.Covering

open Set Bolza.R2CCyclicCoverIdentification.Base

private theorem pullbackEvenlyCovered {I : Type*} [TopologicalSpace I] (t : U)
    (h : IsEvenlyCovered (fun w : ℂ => w ^ 8) (radicand t) I) :
    IsEvenlyCovered projection t I := by
  obtain ⟨hI, V, ht, hV, _, H, hH⟩ := h
  let root (q : projection ⁻¹' (radicand ⁻¹' V)) : (fun w : ℂ => w ^ 8) ⁻¹' V :=
    ⟨q.val.val.2, by
      change q.val.val.2 ^ 8 ∈ V
      rw [q.val.property]
      exact q.property⟩
  let sheet (v : (radicand ⁻¹' V) × I) : V × I := (⟨radicand v.1.val, v.1.property⟩, v.2)
  let lift (v : (radicand ⁻¹' V) × I) : (fun w : ℂ => w ^ 8) ⁻¹' V := H.symm (sheet v)
  have lift_pow (v : (radicand ⁻¹' V) × I) : (lift v).val ^ 8 = radicand v.1.val :=
    (hH (lift v)).symm.trans
      (congrArg (fun p : V × I => p.1.val) (H.apply_symm_apply (sheet v)))
  let trivialize (q : projection ⁻¹' (radicand ⁻¹' V)) : (radicand ⁻¹' V) × I :=
    (⟨projection q.val, q.property⟩, (H (root q)).2)
  have lift_trivialize (q : projection ⁻¹' (radicand ⁻¹' V)) :
      lift (trivialize q) = root q := by
    have eq_sheet : H (root q) = sheet (trivialize q) :=
      Prod.ext (Subtype.ext ((hH (root q)).trans q.val.property)) rfl
    exact (congrArg H.symm eq_sheet).symm.trans (H.symm_apply_apply (root q))
  refine ⟨hI, radicand ⁻¹' V, ht, hV.preimage radicand_continuous,
    (hV.preimage radicand_continuous).preimage projection_continuous,
    { toFun := trivialize
      invFun v := ⟨⟨(v.1.val, (lift v).val), lift_pow v⟩, v.1.property⟩
      left_inv q := Subtype.ext (Subtype.ext (Prod.ext rfl (congrArg Subtype.val (lift_trivialize q))))
      right_inv v := by
        refine Prod.ext rfl ?_
        change (H (lift v)).2 = v.2
        exact congrArg (fun p : V × I => p.2) (H.apply_symm_apply (sheet v))
      continuous_toFun := ?_
      continuous_invFun := ?_ }, fun _ => rfl⟩
  · have hroot : Continuous root :=
      (continuous_snd.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _
    exact ((projection_continuous.comp continuous_subtypeVal).subtype_mk _).prodMk
      (continuous_snd.comp (H.continuous.comp hroot))
  · have hbase : Continuous (fun v : (radicand ⁻¹' V) × I => v.1.val) :=
      continuous_subtypeVal.comp continuous_fst
    have hsheet : Continuous sheet :=
      ((radicand_continuous.comp hbase).subtype_mk _).prodMk continuous_snd
    exact ((hbase.prodMk (continuous_subtypeVal.comp (H.symm.continuous.comp hsheet))).subtype_mk
      _).subtype_mk _

/-- Pull back the evenly covered neighborhoods of the eighth power away from zero. -/
theorem projection_isCoveringMap : IsCoveringMap projection := by
  have hp : IsCoveringMapOn (fun w : ℂ => w ^ 8) ({0}ᶜ : Set ℂ) :=
    isCoveringMapOn_npow 8 (by norm_num)
  intro t
  have ht : radicand t ∈ ({0}ᶜ : Set ℂ) := radicand_ne_zero t
  exact (pullbackEvenlyCovered t (hp (radicand t) ht)).to_isEvenlyCovered_preimage

end Bolza.R2CCyclicCoverIdentification.Covering
