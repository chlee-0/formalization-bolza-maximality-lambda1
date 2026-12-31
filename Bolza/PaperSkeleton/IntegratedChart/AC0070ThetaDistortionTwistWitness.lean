/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionReferenceBandArea
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionNativePants
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionSewing
import Mathlib.Tactic.NormNum

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionTwistWitness

open Set MeasureTheory Model Theta Topology
open HyperbolicPants.Gluing (Pants)
open HyperbolicPants.Area (pantsArea)
open MetricPants.ActualCutInputs (CutInputs)
open ThetaFamily.CuffCircle (period period_pos cuffParam)
open ThetaFamily.Double (Double incl)
open ThetaFamily.Dumbbell.RealizeCutPants (CutPants)
open ThetaFamily.OrbitSurface.ClosedDouble (closedDoubleSurface closedDoubleHomeomorph)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open AC0070ThetaDistortionFixedCut (BankWidth)
open AC0070ThetaDistortionLength (intermediate)
open AC0070ThetaDistortionPantsBandCoordinates
  (bandCoordinates openPantsBand bandCoordinates_outwardShear ae_fixed_off_openPantsBands)
open AC0070ThetaDistortionHalfFermi (openHalfStrip outwardShear)
open AC0070ThetaDistortionNativePants (native_twist_measurePreserving_of_halfBands)
open AC0070ThetaDistortionReferenceBands
open AC0070ThetaDistortionReferenceBandArea (reference_band_measurePreserving)
open AC0070ThetaDistortionSewing (halfTwist exists_pants_twist exists_sewn_twist_lift)
open ThinPartCollarCylinder (area Cylinder)
open scoped UpperHalfPlane unitInterval

local notation "K" => thetaHexagon BolzaFN.lengths
local notation "w" => (9 / 16 : ℝ)

/-- Keep the local shear and identity formulas for the very same pants
map and native twist lift used to transport area. -/
theorem exists_measured_twist_witness (p : Point)
    {C : Fin 3 → Set (Pants K)} (hC : ∀ i, IsClosed (C i))
    (hClosedDisj : Pairwise fun i j => Disjoint (C i) (C j))
    (E : ∀ i, (AddCircle (period K i) × unitInterval) ≃ₜ C i)
    (hEdge : ∀ i v, (E i v).val ∈ frontier (C i) → v.2 = 1)
    (hCuff : ∀ i s, (E i (s, 0)).val = cuffParam K i s)
    (hOpen : ∀ i, MeasurableSet (openPantsBand fun v => (E i v).val))
    (hArea : ∀ i, MeasurePreserving
      (fun q => (E i (bandCoordinates (period_pos K i) w q)).val)
      ((area (period K i)).restrict (openHalfStrip w))
      ((pantsArea K).restrict (openPantsBand fun v => (E i v).val))) :
    let t := twist BolzaFN.point
    let u := twist (intermediate p)
    let X := closedDoubleSurface BolzaFN.lengths t
    let Y := closedDoubleSurface BolzaFN.lengths u
    ∃ (Q : Pants K ≃ₜ Pants K) (F : Double K t ≃ₜ Double K u) (T : ℍ ≃ₜ ℍ),
      let S := ((closedDoubleHomeomorph BolzaFN.lengths t).trans F).trans
        (closedDoubleHomeomorph BolzaFN.lengths u).symm
      (∀ i v, Q (E i v).val =
        (E i (TwistHalfBand.shear (period K i) w (halfTwist p i) v)).val) ∧
      (∀ x, (∀ i, x ∉ C i) → Q x = x) ∧
      (∀ j v, F (incl K t j v) = incl K u j (Q v)) ∧
      (∀ z, Y.projection (T z) = S (X.projection z)) ∧
      MeasurePreserving S (PaperSkeleton.Model.volume X) (PaperSkeleton.Model.volume Y) := by
  dsimp only
  obtain ⟨Q, hOn, hOff, hQ⟩ := exists_pants_twist p hC hClosedDisj E hEdge hCuff
  obtain ⟨F, T, hF, hT⟩ := exists_sewn_twist_lift p Q hQ
  let U (i : Fin 3) := openPantsBand fun v => (E i v).val
  have hSub (i : Fin 3) : U i ⊆ C i := by
    rintro _ ⟨v, _, rfl⟩
    exact (E i v).property
  have hDisj : Pairwise fun i j => Disjoint (U i) (U j) :=
    fun i j hij => (hClosedDisj hij).mono (hSub i) (hSub j)
  have hPhase : ThinPartEdgePrimitive.phase w ≠ 0 :=
    ((by norm_num : (0 : ℝ) < 0.5348).trans ReferenceTwistCalibration.phase_lower).ne'
  have hFixed := ae_fixed_off_openPantsBands Q (fun i v => (E i v).val) hPhase
    (halfTwist p) hCuff hOn
    (fun x hx => hOff x (fun i hi => by
      let y : C i := ⟨x, hi⟩
      exact hx i ⟨(E i).symm y, congrArg Subtype.val ((E i).apply_symm_apply y)⟩)) hOpen
  let V (i : Fin 3) (q : Cylinder) := (E i (bandCoordinates (period_pos K i) w q)).val
  have hV (i : Fin 3) (q : Cylinder) (hq : q ∈ openHalfStrip w) :
      Q (V i q) = V i (outwardShear (period K i) w (halfTwist p i) q) := by
    dsimp only [V]
    rw [bandCoordinates_outwardShear (period_pos K i) (by norm_num) _ q hq]
    exact hOn i _
  exact ⟨Q, F, T, hOn, hOff, hF, hT,
    native_twist_measurePreserving_of_halfBands BolzaFN.lengths (twist BolzaFN.point)
      (twist (intermediate p)) Q F hF hOpen hDisj V (period K) (halfTwist p) hArea hV hFixed⟩

variable {X₀ : GenusTwo} {l : Lengths} {D : PantsDecomposition X₀ l}
variable {b : Bool} {cut : CutInputs D b}

/-- The measured witness uses the specific fixed-cut bands developed
by the native BankPlane charts. -/
theorem exists_fixed_cut_twist_witness (P : CutPants cut) (hL : ∀ j, l.val j = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (hw : ∀ i, BankWidth cut i) (p : Point) :
    let B (i : Fin 3) := band P hL m hm i (hw i)
    let t := twist BolzaFN.point
    let u := twist (intermediate p)
    let X := closedDoubleSurface BolzaFN.lengths t
    let Y := closedDoubleSurface BolzaFN.lengths u
    ∃ (Q : Pants K ≃ₜ Pants K) (F : Double K t ≃ₜ Double K u) (T : ℍ ≃ₜ ℍ),
      let S := ((closedDoubleHomeomorph BolzaFN.lengths t).trans F).trans
        (closedDoubleHomeomorph BolzaFN.lengths u).symm
      (∀ i v, Q (B i v) = B i (TwistHalfBand.shear (period K i) w (halfTwist p i) v)) ∧
      (∀ x, (∀ i, x ∉ range (B i)) → Q x = x) ∧
      (∀ j v, F (incl K t j v) = incl K u j (Q v)) ∧
      (∀ z, Y.projection (T z) = S (X.projection z)) ∧
      MeasurePreserving S (PaperSkeleton.Model.volume X) (PaperSkeleton.Model.volume Y) := by
  dsimp only
  let B (i : Fin 3) := band P hL m hm i (hw i)
  have hB (i : Fin 3) : IsClosedEmbedding (B i) := band_embedding P hL m hm i (hw i)
  exact exists_measured_twist_witness p
    (fun i => (hB i).isClosed_range) (band_ranges_disjoint P hL m hm hw)
    (fun i => (hB i).isEmbedding.toHomeomorph)
    (fun i => band_frontier P hL m hm i (hw i))
    (fun i => band_cuff P hL m hm i (hw i))
    (fun i => band_open_measurable P hL m hm i (hw i))
    (fun i => reference_band_measurePreserving P hL m hm i (hw i))

#print axioms exists_fixed_cut_twist_witness

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionTwistWitness
