/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.MarkedFrameTypes

/-! The common sign of a KY frame.

The frame laws fix a KY frame only up to one common sign: if `P` is a frame,
then `neg P` (all three functions negated) is a frame, and a realized frame
`(T, P, a)` gives the realized frame `(T, neg P, -a)`. The mixed input `bZ` is
odd under this sign, so a numeric premise quantified over all realized frames
must be stated for one of the two sign normalizations:
`Inputs.Bounds P ∨ Inputs.Bounds (neg P)`. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.FrameNeg

open GluedCurve MeasureTheory WPNativeBolzaEvaluation MarkedFrameTypes
open scoped InnerProductSpace

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

theorem smooth_neg {f : Space → ℝ} (hf : Reference.Smooth f) :
    Reference.Smooth (fun p => -f p) :=
  hf.neg

/-- The native full-H1 lift is odd on smooth functions. -/
theorem value_lift_neg (f : Space → ℝ) (hf : Reference.Smooth f) :
    Reference.value G A (Reference.lift G A (fun p => -f p) (smooth_neg hf)) =
      -Reference.value G A (Reference.lift G A f hf) := by
  apply Lp.ext
  filter_upwards [T3AxialBaseline.liftSmooth_ae G A (fun p => -f p) (smooth_neg hf),
    T3AxialBaseline.liftSmooth_ae G A f hf,
    Lp.coeFn_neg (Reference.value G A (Reference.lift G A f hf))] with p h1 h2 h3
  rw [h1, h3, Pi.neg_apply, h2]

/-- The negated frame: all three functions change sign. -/
def neg (P : Inputs.Frame G A) : Inputs.Frame G A where
  phi i p := -P.phi i p
  smooth i := smooth_neg (P.smooth i)
  ortho := by
    have h (i : Fin 3) := value_lift_neg (G := G) (A := A) (P.phi i) (P.smooth i)
    rw [orthonormal_iff_ite]
    intro i j
    rw [h i, h j, inner_neg_neg]
    exact orthonormal_iff_ite.mp P.ortho i j
  span_eq := by
    have h (i : Fin 3) := value_lift_neg (G := G) (A := A) (P.phi i) (P.smooth i)
    rw [← P.span_eq]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      dsimp only
      rw [h i]
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hi : Reference.value G A (Reference.lift G A (P.phi i) (P.smooth i)) =
          -Reference.value G A
            (Reference.lift G A (fun p => -P.phi i p) (smooth_neg (P.smooth i))) := by
        rw [h i, neg_neg]
      dsimp only
      rw [hi]
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  rotation := by
    intro g p i
    simp only [P.rotation g p i, mul_neg, Finset.sum_neg_distrib]
  quarter := by
    intro p i
    simp only [P.quarter p i, mul_neg]
  odd := by
    intro p i
    simp only [P.odd p i]

theorem neg_phi (P : Inputs.Frame G A) (i : Fin 3) (p : Space) :
    (neg P).phi i p = -P.phi i p :=
  rfl

/-- Frames with the same functions are equal (the other fields are propositions). -/
theorem ext {P Q : Inputs.Frame G A} (h : P.phi = Q.phi) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

theorem neg_neg (P : Inputs.Frame G A) : neg (neg P) = P :=
  ext (funext fun i => funext fun p => _root_.neg_neg (P.phi i p))

/-- One sign normalization satisfies the bounds: this is the existential KY input. -/
theorem kyInputs_of_signed (P : Inputs.Frame G A)
    (h : Inputs.Bounds P ∨ Inputs.Bounds (neg P)) : Inputs.KYInputs G A :=
  h.elim (fun hP => ⟨P, hP⟩) (fun hN => ⟨neg P, hN⟩)

/-- The signed premise is invariant under the residual common sign. -/
theorem signed_neg_iff (P : Inputs.Frame G A) :
    (Inputs.Bounds (neg P) ∨ Inputs.Bounds (neg (neg P))) ↔
      (Inputs.Bounds P ∨ Inputs.Bounds (neg P)) := by
  rw [neg_neg]
  exact Or.comm

/-- A realized marked frame stays realized after the common sign change. -/
theorem realizes_neg {A : ThinPartAmbientL2.Cover markedGeometry.group markedGeometry.disjoint}
    {T : Intertwiner} {P : Inputs.Frame markedGeometry A} {a : ℝ}
    (h : Realizes A T P a) : Realizes A T (neg P) (-a) := by
  intro i
  change Reference.value markedGeometry A
      (Reference.lift markedGeometry A (fun p => -P.phi i p) (smooth_neg (P.smooth i))) =
    (-a) • T (Pi.basisFun ℝ (Fin 3) (i + 1))
  rw [value_lift_neg _ (P.smooth i), h i, neg_smul]

end Bolza.KYBall.FrameNeg
