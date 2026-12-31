/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPants.CuffGeodesic
public import Bolza.ThetaFamily.Dumbbell.RealizeCuffArcs
public import Bolza.ThetaFamily.Dumbbell.RealizeCuffOrientation
import Bolza.PaperSkeleton.MetricPants.ActualSideGluingMotion
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaSideArclength

open scoped UpperHalfPlane
open Model Theta MetricPants.ActualCutInputs MetricPants.SignedCuffPeriodCut
open MetricPants.ActualSideGluingMotion MetricPants.ActualSideGluingEdges
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing HyperbolicPants.CuffPath
open HyperbolicPants.CuffGeodesic (periodicCuff)
open ThetaFamily.DoubleAtlasBall (pieceInclusion)
open ThetaFamily.Dumbbell.RealizeCutPants ThetaFamily.Dumbbell.RealizeCuffArcs
open ThetaFamily.Dumbbell.RealizeCuffOrientation
open ThetaFamily.Dumbbell.RealizeMarkedCuts (angularSign)
open ThetaFamily.Symmetry.PantsCongruence (sheet)

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l} {b : Bool}
variable {I : CutInputs D b}

private theorem cut_half_coordinate (P : CutPants I) (j : Fin 3) (c : Bool) (u : unitInterval) :
    P.equiv (pieceInclusion P.G₀.hexagon c (half P.G₀.hexagon j u)) =
      boundaryAt (I.T (I.q j)) (I.s j + angularSign (if c then P.side₁ j else P.side₀ j) * (u.val / 2)) := by
  let H := P.G₀.hexagon
  let J := P.G₁.hexagon
  have hf : (half H j u).val ∈ H.side (cuffIndex j) := half_mem_side H j u
  have hd : dist (half H j u).val (H.vertex (cuffIndex j)) =
      l.val (I.q j).val.1 / 2 * u.val := by
    change dist (half H j u) (start H j) = _
    calc
      _ = dist (half H j u) (half H j 0) :=
        congrArg (dist (half H j u)) (half H j).source.symm
      _ = _ := by
        rw [half_dist]
        change P.G₀.hexagon.length (cuffIndex j) * |u.val - 0| = _
        rw [sub_zero, abs_of_nonneg u.property.1, P.length₀]
  cases c
  · change P.equiv (left H (half H j u)) = _
    rw [P.on_left]
    exact cutMap_cuff_half P.G₀ j (arc_half_period P j) u _ hf hd
  · let M := pieceMotion J H P.motion P.vertices
    obtain ⟨q, he⟩ := M.surjective (half H j u)
    have hq : q.val ∈ J.side (cuffIndex j) := by
      apply (mem_side_transport J H P.motion P.vertices (cuffIndex j) q.val).mp
      change (M q).val ∈ H.side (cuffIndex j)
      rwa [he]
    have hdq : dist q.val (J.vertex (cuffIndex j)) = l.val (I.q j).val.1 / 2 * u.val := by
      rw [← P.motion.dist_eq, P.vertices]
      change dist (M q).val (H.vertex (cuffIndex j)) = _
      rwa [he]
    change P.equiv (right H (half H j u)) = _
    rw [← he, P.on_right]
    exact cutMap_cuff_half P.G₁ j (arc_half_period P j) u _ hq hdq

private theorem integer_period (s : ℝ) (n : ℤ) :
    ((s + (n : ℝ) : ℝ) : UnitAddCircle) = (s : UnitAddCircle) := by
  have hn : ((n : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨n, by rw [zsmul_eq_mul, mul_one]⟩
  rw [AddCircle.coe_add, hn, add_zero]

private theorem cut_cuff_unit (P : CutPants I) (j : Fin 3) (u : unitInterval) :
    P.equiv (cuff P.G₀.hexagon j u) =
      boundaryAt (I.T (I.q j)) (I.s j + angularSign (P.side₀ j) * u.val) := by
  let H := P.G₀.hexagon
  let q := I.q j
  by_cases hu : u.val ≤ 1 / 2
  · rw [cuff_apply_left H j u hu]
    change P.equiv (pieceInclusion H false (half H j (leftParameter u hu))) = _
    rw [cut_half_coordinate]
    change boundaryAt (I.T q) (I.s j + angularSign (P.side₀ j) * ((2 * u.val) / 2)) = _
    congr 1 <;> ring
  · let hu' := le_of_lt (lt_of_not_ge hu)
    rw [cuff_apply_right H j u hu']
    let v := unitInterval.symm (rightParameter u hu')
    change P.equiv (pieceInclusion H true (half H j v)) = _
    rw [cut_half_coordinate]
    change boundaryAt (I.T q) (I.s j + angularSign (P.side₁ j) * (v.val / 2)) = _
    have hv : v.val = 1 - (2 * u.val - 1) := rfl
    rw [P.complementary j]
    apply (boundaryAt_eq_iff _ _ _).mpr
    cases P.side₁ j
    · have he : I.s j + angularSign false * (v.val / 2) =
          I.s j + angularSign (!false) * u.val + ((1 : ℤ) : ℝ) := by
        rw [hv]
        simp [angularSign] <;> ring
      rw [he, integer_period]
    · have he : I.s j + angularSign true * (v.val / 2) =
          I.s j + angularSign (!true) * u.val + ((-1 : ℤ) : ℝ) := by
        rw [hv]
        simp [angularSign] <;> ring
      rw [he, integer_period]

/-- The cut-pants map reads the arclength of each original cuff in its
signed bank, with the initial seam foot retained. -/
theorem cut_cuff_periodic (P : CutPants I) (j : Fin 3) (u : ℝ) :
    P.equiv (periodicCuff P.G₀.hexagon j u) =
      boundaryAt (I.T (I.q j)) (I.s j + angularSign (P.side₀ j) * u) := by
  let v : unitInterval := ⟨Int.fract u, unitInterval.fract_mem u⟩
  change P.equiv (cuff P.G₀.hexagon j v) = _
  rw [cut_cuff_unit]
  apply (boundaryAt_eq_iff _ _ _).mpr
  change ((I.s j + angularSign (P.side₀ j) * Int.fract u : ℝ) : UnitAddCircle) = _
  cases P.side₀ j
  · have he : I.s j + angularSign false * Int.fract u =
        I.s j + angularSign false * u + ((-⌊u⌋ : ℤ) : ℝ) := by
      change I.s j + 1 * (u - (⌊u⌋ : ℝ)) = I.s j + 1 * u + ((-⌊u⌋ : ℤ) : ℝ)
      rw [Int.cast_neg]
      ring
    rw [he, integer_period]
  · have he : I.s j + angularSign true * Int.fract u =
        I.s j + angularSign true * u + (⌊u⌋ : ℝ) := by
      change I.s j + (-1) * (u - (⌊u⌋ : ℝ)) = I.s j + (-1) * u + (⌊u⌋ : ℝ)
      ring
    rw [he, integer_period]

/-- Orienting the model by the first sheet makes the angular sign the
actual side label on each bank. -/
theorem cut_cuff_firstSheet_sign (P : CutPants I) (j : Fin 3) :
    angularSign (P.side₀ j) * angularSign (firstSheet P) = angularSign (I.q j).val.2 := by
  have hd := sheet_direction P j false
  have hc := P.complementary j
  generalize P.side₀ j = s₀ at *
  generalize P.side₁ j = s₁ at *
  generalize firstSheet P = f at *
  generalize (I.q j).val.2 = b' at *
  cases s₀ <;> cases s₁ <;> cases f <;> cases b' <;> simp_all [sheet, angularSign]

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaSideArclength
