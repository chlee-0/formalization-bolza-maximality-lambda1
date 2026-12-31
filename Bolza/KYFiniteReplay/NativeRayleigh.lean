/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.KYGlobal.ShortestMatchingComparison
import Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.CenteredDeficit
import Bolza.ThetaFamily.Symmetry.ClosedDoubleFamily

/-! The Rayleigh input of the KY finite comparison on the native closed double. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYFiniteReplay.NativeRayleigh

open Basic (Trial)
open PaperSkeleton.Model (lambda1)
open PaperSkeleton.Theta (Point ThetaFamily atPoint twist)
open PaperSkeleton.KYGlobal.ShortestMatching (Admissible TestFunctions level)
open PaperSkeleton.IntegratedChart.TrialPhysical
open PaperSkeleton.IntegratedChart.TrialPhysical.CenteredDeficit (rows lambda1_lt_of_rows_neg)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open ThetaFamily.Symmetry.ClosedDoubleFamily (closedDoubleFamily)

theorem physical_twist_eq (p : Point) : Cuff.twist (thetaHexagon p.lengths) p.ratios = twist p := by
  funext i
  unfold Cuff.twist twist _root_.Bolza.ThetaFamily.CuffCircle.period
  have hLength : (thetaHexagon p.lengths).length (HyperbolicPants.Gluing.cuffIndex i) =
      p.lengths.val i / 2 :=
    HyperbolicPants.Lengths.hexagon_length p.lengths.val p.lengths.property i
  rw [hLength]
  ring

/-- A cell using a trial must verify the length cap. The zero value on the
other points gives the comparison a total test function. -/
def deficit (p : Point) (z : Trial) : ℝ := by
  classical
  exact if ∀ i, p.lengths.val i ≤ 3.51 then rows p.lengths.val p.ratios z else 0

theorem deficit_eq_rows (p : Point) (z : Trial) (hl : ∀ i, p.lengths.val i ≤ 3.51) :
    deficit p z = rows p.lengths.val p.ratios z := by
  classical
  simp [deficit, hl]

theorem native_nonneg (p : Point)
    (hlevel : level ≤ lambda1 (closedDoubleFamily p.lengths (twist p)).val)
    (z : Trial) : 0 ≤ deficit p z := by
  classical
  by_cases hl : ∀ i, p.lengths.val i ≤ 3.51
  · rw [deficit_eq_rows p z hl]
    apply le_of_not_gt
    intro hnegative
    have h := lambda1_lt_of_rows_neg p.lengths hl p.ratios z hnegative
    rw [physical_twist_eq p] at h
    exact (not_lt_of_ge hlevel) h
  · simp [deficit, hl]

/-- The spectral leg of the finite comparison for a theta family whose
surface field is the native closed double. -/
theorem rayleigh {T : ThetaFamily} (hT : T.surface = closedDoubleFamily)
    (lengthEnergy : Point → ℝ) :
    let tests : TestFunctions := ⟨lengthEnergy, deficit⟩
    ∀ p, Admissible p → level ≤ lambda1 (atPoint T p).val → ∀ z, 0 ≤ tests.trialDeficit p z := by
  intro tests p _ hlevel z
  unfold atPoint at hlevel
  rw [hT] at hlevel
  exact native_nonneg p hlevel z

end Bolza.KYFiniteReplay.NativeRayleigh

#print axioms Bolza.KYFiniteReplay.NativeRayleigh.physical_twist_eq
#print axioms Bolza.KYFiniteReplay.NativeRayleigh.deficit_eq_rows
#print axioms Bolza.KYFiniteReplay.NativeRayleigh.native_nonneg
#print axioms Bolza.KYFiniteReplay.NativeRayleigh.rayleigh
