/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyCompressionBoundaryFormula
public import Bolza.PaperSkeleton.BersDraft.CutTopologySignedEdgeCopies
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologySignedTubeExtension

open Set Topology Model Geodesics
open CutTopologyCuffCylinder CutTopologyTruncation CutTopologyCutCore CutTopologyHalfPatches
open CutTopologyClosedHalfCompression CutTopologySignedEdgeCopies

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}

/-- The radial coordinate on the original cuff tube. -/
def tubeRadius (A : CuffCollars c) (i : Fin 3) (u : A.tube i) : ℝ :=
  ((A.chart i).symm u).1.val

theorem tubeRadius_continuous (A : CuffCollars c) (i : Fin 3) : Continuous (tubeRadius A i) :=
  continuous_subtypeVal.comp (continuous_fst.comp (A.chart i).symm.continuous)

/-- Radius zero is exactly the original cuff inside the tube. -/
theorem tubeRadius_eq_zero_iff (A : CuffCollars c) (i : Fin 3) (u : A.tube i) :
    tubeRadius A i u = 0 ↔ u.val ∈ range (c i).path := by
  constructor
  · intro h
    rw [← A.coreTrace i]
    refine ⟨((A.chart i).symm u).2, ?_⟩
    have he : (CutTopologyCuffCylinder.center, ((A.chart i).symm u).2) = (A.chart i).symm u :=
      Prod.ext (Subtype.ext h.symm) rfl
    exact (congrArg (fun v => ((A.chart i) v).val) he).trans
      (congrArg Subtype.val ((A.chart i).apply_symm_apply u))
  · intro h
    rw [← A.coreTrace i] at h
    obtain ⟨θ, hθ⟩ := h
    have he : A.chart i (CutTopologyCuffCylinder.center, θ) = u := Subtype.ext hθ
    change ((A.chart i).symm u).1.val = 0
    rw [← he, (A.chart i).symm_apply_apply]
    rfl

/-- Take the unsigned radial coordinate, and then map continuously into
the chosen closed half of the compact cut collar. -/
def signedTubeExtension (A : CuffCollars c) (i : Fin 3) (b : Bool) (u : A.tube i) : X.carrier :=
  closedHalfCompression A (i, b)
    (⟨|tubeRadius A i u|, abs_nonneg _, abs_lt.mpr ((A.chart i).symm u).1.property⟩,
      ((A.chart i).symm u).2)

theorem signedTubeExtension_continuous (A : CuffCollars c) (i : Fin 3) (b : Bool) :
    Continuous (signedTubeExtension A i b) :=
  (closedHalfCompression_continuous A (i, b)).comp
    (((tubeRadius_continuous A i).abs.subtype_mk _).prodMk
      (continuous_snd.comp (A.chart i).symm.continuous))

theorem signedTubeExtension_mem_core (A : CuffCollars c) (i : Fin 3) (b : Bool) (u : A.tube i) :
    signedTubeExtension A i b u ∈ truncatedCore A := closedHalfCompression_mem_core A (i, b) _

/-- On the cuff the closed collar formula is exactly the signed copy map. -/
theorem signedTubeExtension_at_cuff (A : CuffCollars c) (i : Fin 3) (b : Bool)
    (u : range (c i).path) :
    signedTubeExtension A i b ⟨u.val, cuff_subset_tube A i u.property⟩ = signedCuffPoint A i b u := by
  let v : A.tube i := ⟨u.val, cuff_subset_tube A i u.property⟩
  have hz : tubeRadius A i v = 0 := (tubeRadius_eq_zero_iff A i v).mpr u.property
  exact closedHalfCompression_at_zero A (i, b) _ _ (by change |tubeRadius A i v| = 0; rw [hz, abs_zero])

/-- A preconnected set in the tube away from the cuff has a single sign,
which also holds weakly on its closure in the tube. -/
theorem exists_closed_tube_sign (A : CuffCollars c) (i : Fin 3)
    {S : Set (A.tube i)} (hS : IsPreconnected S) (haway : ∀ u ∈ S, u.val ∉ range (c i).path) :
    ∃ b : Bool, ∀ u ∈ closure S, 0 ≤ signedValue b (tubeRadius A i u) := by
  have hn (u : A.tube i) (hu : u ∈ S) : tubeRadius A i u ≠ 0 :=
    fun h => haway u hu ((tubeRadius_eq_zero_iff A i u).mp h)
  rcases hS.mapsTo_Ioi_or_Iio (tubeRadius_continuous A i).continuousOn hn with h | h
  · refine ⟨true, ?_⟩
    intro u hu
    exact closure_minimal (fun w hw => (show 0 < tubeRadius A i w from h hw).le)
      (isClosed_le continuous_const (tubeRadius_continuous A i)) hu
  · refine ⟨false, ?_⟩
    intro u hu
    exact closure_minimal (fun w hw => neg_nonneg.mpr (show tubeRadius A i w < 0 from h hw).le)
      (isClosed_le continuous_const (tubeRadius_continuous A i).neg) hu

/-- A compression with the checked half-collar formula agrees on each
open signed half with the map that extends across its cuff. -/
theorem signedTubeExtension_agrees {A : CuffCollars c} (C : CutCore A)
    (hformula : ∀ (q : Fin 3 × Bool) (p : Ioo (0 : ℝ) 2 × UnitAddCircle)
      (hp : halfMap A (le_rfl : (0 : ℝ) ≤ 0) q p ∈ cuffComplement c),
      (C.compression ⟨halfMap A (le_rfl : (0 : ℝ) ≤ 0) q p, hp⟩).val =
        closedHalfCompression A q (⟨p.1.val, p.1.property.1.le, p.1.property.2⟩, p.2))
    (i : Fin 3) (b : Bool) (u : A.tube i) (hu : u.val ∈ cuffComplement c)
    (hb : 0 ≤ signedValue b (tubeRadius A i u)) :
    (C.compression ⟨u.val, hu⟩).val = signedTubeExtension A i b u := by
  let r := tubeRadius A i u
  let θ := ((A.chart i).symm u).2
  have hn : r ≠ 0 := by
    intro h
    apply hu
    exact mem_iUnion.mpr ⟨i, (tubeRadius_eq_zero_iff A i u).mp h⟩
  let p : Ioo (0 : ℝ) 2 × UnitAddCircle := (⟨|r|, abs_pos.mpr hn,
    abs_lt.mpr ((A.chart i).symm u).1.property⟩, θ)
  have hsign : signedValue b |r| = r := by
    cases b
    · change 0 ≤ -r at hb
      change -|r| = r
      rw [abs_of_nonpos (neg_nonneg.mp hb), neg_neg]
    · exact abs_of_nonneg hb
  have he : halfMap A (le_rfl : (0 : ℝ) ≤ 0) (i, b) p = u.val := by
    change ambientChart A i (halfRadius (le_rfl : (0 : ℝ) ≤ 0) b p.1, θ) = u.val
    have he' : (halfRadius (le_rfl : (0 : ℝ) ≤ 0) b p.1, θ) = (A.chart i).symm u :=
      Prod.ext (Subtype.ext hsign) rfl
    rw [he']
    exact congrArg Subtype.val ((A.chart i).apply_symm_apply u)
  have hmem : halfMap A (le_rfl : (0 : ℝ) ≤ 0) (i, b) p ∈ cuffComplement c := he.symm ▸ hu
  have hsub : (⟨halfMap A (le_rfl : (0 : ℝ) ≤ 0) (i, b) p, hmem⟩ : cuffComplement c) =
      ⟨u.val, hu⟩ := Subtype.ext he
  have hcomp := congrArg (fun w : cuffComplement c => (C.compression w).val) hsub
  exact hcomp.symm.trans (hformula (i, b) p hmem)

end Bolza.PaperSkeleton.BersDraft.CutTopologySignedTubeExtension
