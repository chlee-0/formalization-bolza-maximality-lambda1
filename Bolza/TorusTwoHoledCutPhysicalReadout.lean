/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutBankCoordinates
public import Bolza.TorusSideHandleActualCoreReadout
import all Bolza.TorusSideHandleActualCoreReadout
import all Bolza.TorusSideHandleRadialCollapse
import Bolza.TorusSideHandleCollarCollapse
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutPhysicalReadout

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft
open PaperSkeleton.BersDraft.CutTopologyTruncation (signedRadius)
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedBands
open TorusTwoHoledCutCompatibleCore TorusTwoHoledCutBankCoordinates
open TorusSideHandleActualCoreReadout TorusSideHandleClosedReadout
open TorusSideHandleRadialCollapse TorusSideHandleCollarCollapse

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}

private theorem collapse_at_bank (b : Bool) : collapseRadius (signedRadius b) = CutTopologyCuffCylinder.center := by
  apply Subtype.ext
  change signedCollapse (signedRadius b).val = 0
  cases b <;> norm_num [signedRadius, signedCollapse, positivePart, min_def, max_def]

private theorem cuffPoint_mem (A : Collars c) (i : Fin n) (θ : UnitAddCircle) :
    cuffPoint A i θ ∈ range (c i).path := by
  rw [← A.centerTrace i]
  exact mem_range_self θ

theorem cuffPoint_injective (A : Collars c) (i : Fin n) : Function.Injective (cuffPoint A i) :=
  fun _ _ h => congrArg Prod.snd ((ambientChart_openEmbedding A i).injective h)

/-- Retain the physical readout on the banks, together with its checked
agreement with inverse compression on the interior. -/
theorem exists_physical_readout (C : CompatibleCore A) (k : Fin C.core.count) :
    ∃ F : C((C.core.piece k), X.carrier), ExtendsInverseCompression C.core k F ∧
      ∀ (q : Fin n × Bool) (θ : UnitAddCircle) (y : C.core.piece k),
        y.val = bankPoint A q θ → F y = cuffPoint A q.1 θ := by
  obtain ⟨F, hTube, hFar⟩ := exists_collarCollapse A
  refine ⟨F.comp ⟨Subtype.val, continuous_subtypeVal⟩, ?_, ?_⟩
  · intro y
    let x := (C.core.compress k).symm y
    have hx : x.val ∈ clearAt A 0 := by
      rw [clearAt_zero, ← C.core.cover]
      exact mem_iUnion.mpr ⟨k, x.property⟩
    have he : (C.compression.map ⟨x.val, hx⟩).val = y.val :=
      (C.restriction k x hx).symm.trans
        (congrArg (fun z : interior (C.core.piece k) => z.val) ((C.core.compress k).apply_symm_apply y))
    exact (congrArg F he).symm.trans (collapse_after_compress C.compression F hTube hFar ⟨x.val, hx⟩)
  · intro q θ y hy
    change F y.val = _
    rw [hy]
    change F (ambientChart A q.1 (signedRadius q.2, θ)) = _
    rw [hTube q.1 (signedRadius q.2, θ), collapse_at_bank]
    rfl

theorem readout_mem_cuff_iff (D : Core A) (k : Fin D.count)
    (F : C((D.piece k), X.carrier)) (hF : ExtendsInverseCompression D k F)
    (hBank : ∀ (q : Fin n × Bool) (θ : UnitAddCircle) (y : D.piece k),
      y.val = bankPoint A q θ → F y = cuffPoint A q.1 θ)
    (i : Fin n) (y : D.piece k) :
    F y ∈ range (c i).path ↔ ∃ b : Bool, y.val ∈ bank A (i, b) := by
  constructor
  · intro hc
    have hn : y.val ∉ interior (D.piece k) := by
      intro hi
      let z : interior (D.piece k) := ⟨y.val, hi⟩
      have he : F y = ((D.compress k).symm z).val := hF z
      have hm : F y ∈ (⋃ j, range (c j).path)ᶜ := by
        rw [← D.cover, he]
        exact mem_iUnion.mpr ⟨k, ((D.compress k).symm z).property⟩
      exact hm (mem_iUnion.mpr ⟨i, hc⟩)
    have hb : y.val ∈ D.piece k \ interior (D.piece k) := ⟨y.property, hn⟩
    rw [D.pieceBoundary k] at hb
    obtain ⟨q, θ, hθ⟩ := mem_iUnion.mp hb
    have he : F y = cuffPoint A q.val.1 θ := hBank q.val θ y hθ.symm
    have hi : i = q.val.1 := by
      by_contra hne
      have h₁ : F y ∈ A.tube i := by
        rw [← A.centerTrace i] at hc
        obtain ⟨φ, hφ⟩ := hc
        rw [← hφ]
        exact (A.chart i (CutTopologyCuffCylinder.center, φ)).property
      have h₂ : F y ∈ A.tube q.val.1 := by
        rw [he]
        exact (A.chart q.val.1 (CutTopologyCuffCylinder.center, θ)).property
      exact disjoint_left.mp (A.disjointTube hne) h₁ h₂
    refine ⟨q.val.2, θ, ?_⟩
    have hq : (i, q.val.2) = q.val := Prod.ext hi rfl
    change bankPoint A (i, q.val.2) θ = y.val
    rw [hq]
    exact hθ
  · rintro ⟨b, θ, hθ⟩
    rw [hBank (i, b) θ y hθ.symm]
    exact cuffPoint_mem A i θ

end Bolza.TorusTwoHoledCutPhysicalReadout
