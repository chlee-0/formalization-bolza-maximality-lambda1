/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutCompressionFormula

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutSignedExtension

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder (Radial)
open PaperSkeleton.BersDraft.CutTopologyHalfPatches (signedValue halfRadius)
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedBands TorusTwoHoledCutIndexedHalfTubes
open TorusTwoHoledCutClosedHalf TorusTwoHoledCutCompressionFormula

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}

def radius (A : Collars c) (i : Fin n) (u : A.tube i) : ℝ :=
  ((A.chart i).symm u).1.val

theorem radius_continuous (A : Collars c) (i : Fin n) : Continuous (radius A i) :=
  continuous_subtypeVal.comp (continuous_fst.comp (A.chart i).symm.continuous)

theorem radius_zero_iff (A : Collars c) (i : Fin n) (u : A.tube i) :
    radius A i u = 0 ↔ u.val ∈ range (c i).path := by
  constructor
  · intro h
    rw [← A.centerTrace i]
    refine ⟨((A.chart i).symm u).2, ?_⟩
    have he : (PaperSkeleton.BersDraft.CutTopologyCuffCylinder.center, ((A.chart i).symm u).2) =
        (A.chart i).symm u := Prod.ext (Subtype.ext h.symm) rfl
    exact (congrArg (fun v => ((A.chart i) v).val) he).trans
      (congrArg Subtype.val ((A.chart i).apply_symm_apply u))
  · intro h
    rw [← A.centerTrace i] at h
    obtain ⟨θ, hθ⟩ := h
    have he : A.chart i (PaperSkeleton.BersDraft.CutTopologyCuffCylinder.center, θ) = u := Subtype.ext hθ
    change ((A.chart i).symm u).1.val = 0
    rw [← he, (A.chart i).symm_apply_apply]
    rfl

def extendSigned (A : Collars c) (i : Fin n) (b : Bool) (u : A.tube i) : X.carrier :=
  closedHalf A (i, b)
    (⟨|radius A i u|, abs_nonneg _, abs_lt.mpr ((A.chart i).symm u).1.property⟩,
      ((A.chart i).symm u).2)

theorem extendSigned_continuous (A : Collars c) (i : Fin n) (b : Bool) :
    Continuous (extendSigned A i b) :=
  (closedHalf_continuous A (i, b)).comp
    (((radius_continuous A i).abs.subtype_mk _).prodMk
      (continuous_snd.comp (A.chart i).symm.continuous))

theorem extendSigned_mem_bank (A : Collars c) (i : Fin n) (b : Bool) (u : A.tube i)
    (h : u.val ∈ range (c i).path) : extendSigned A i b u ∈ bank A (i, b) := by
  have hz := (radius_zero_iff A i u).mpr h
  refine ⟨((A.chart i).symm u).2, ?_⟩
  exact (closedHalf_at_zero A (i, b) _ _
    (by change |radius A i u| = 0; rw [hz, abs_zero])).symm

theorem extendSigned_agrees (F : Compression A) (i : Fin n) (b : Bool)
    (u : A.tube i) (hu : u.val ∈ clearAt A 0) (hb : 0 ≤ signedValue b (radius A i u)) :
    (F.map ⟨u.val, hu⟩).val = extendSigned A i b u := by
  let r := radius A i u
  let θ := ((A.chart i).symm u).2
  have hn : r ≠ 0 := by
    intro h
    have hc := (radius_zero_iff A i u).mp h
    have haway := hu
    rw [clearAt_zero A] at haway
    exact haway (mem_iUnion.mpr ⟨i, hc⟩)
  let p : Ioo (0 : ℝ) 2 × UnitAddCircle :=
    (⟨|r|, abs_pos.mpr hn, abs_lt.mpr ((A.chart i).symm u).1.property⟩, θ)
  have hs : signedValue b |r| = r := by
    cases b
    · change 0 ≤ -r at hb
      change -|r| = r
      rw [abs_of_nonpos (neg_nonneg.mp hb), neg_neg]
    · exact abs_of_nonneg hb
  have he : halfMap A (le_rfl : (0 : ℝ) ≤ 0) (i, b) p = u.val := by
    change ambientChart A i (halfRadius le_rfl b p.1, θ) = u.val
    have hp : (halfRadius le_rfl b p.1, θ) = (A.chart i).symm u :=
      Prod.ext (Subtype.ext hs) rfl
    rw [hp]
    exact congrArg Subtype.val ((A.chart i).apply_symm_apply u)
  let hpre := (halfMap_mem_clearAt A le_rfl (i, b) p).mpr p.1.property.1
  have him : (⟨halfMap A le_rfl (i, b) p, hpre⟩ : clearAt A 0) = ⟨u.val, hu⟩ := Subtype.ext he
  rw [← him]
  exact F.onHalf (i, b) p hpre

end Bolza.TorusTwoHoledCutSignedExtension
