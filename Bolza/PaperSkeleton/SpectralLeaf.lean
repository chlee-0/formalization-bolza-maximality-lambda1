/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.ThetaCoordinates
import Bolza.PaperSkeleton.SurfaceTheta.WeightedDeficit

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.SpectralLeaf
open Model Constants Theta ThetaCoordinates RationalBoxes
open scoped BigOperators

/-- The source length box and the source twists, with rational trial vectors
and their weights. The numerical implementation supplies the upper endpoint. -/
structure SpectralRecord where
  center : Fin 3 → ℚ
  center_pos : ∀ i, 0 < center i
  eta : ℚ
  eta_pos : 0 < eta
  xiLo : Fin 3 → ℚ
  xiHi : Fin 3 → ℚ
  xi_bounds : ∀ i, -1 ≤ xiLo i ∧ xiLo i ≤ xiHi i ∧ xiHi i ≤ 1
  tLo : Fin 3 → ℚ
  tHi : Fin 3 → ℚ
  trialCount : ℕ
  dimension : ℕ
  trials : Fin trialCount → Fin dimension → ℚ
  weights : Fin trialCount → ℚ
  weight_nonneg : ∀ i, 0 ≤ weights i
  testValue : ℚ
  deficitUpper : ℚ

def SpectralRecord.box (r : SpectralRecord) : Box :=
  ⟨Sum.elim (fun i => r.center i + r.eta * r.xiLo i) (fun i => r.tLo i / r.center i),
   Sum.elim (fun i => r.center i + r.eta * r.xiHi i) (fun i => r.tHi i / r.center i)⟩

/-- Physical moments of the transported trial on the target orbifold.
The H1 realization and transfer of the moments are separate obligations. -/
structure TrialMoments (r : SpectralRecord) where
  energy : Point → Fin r.trialCount → ℝ
  squareMass : Point → Fin r.trialCount → ℝ
  meanIntegral : Point → Fin r.trialCount → ℝ

def TrialMoments.centeredMass {r : SpectralRecord} (V : TrialMoments r)
    (p : Point) (i : Fin r.trialCount) : ℝ :=
  V.squareMass p i - (V.meanIntegral p i)^2 / (2 * Real.pi)

def TrialMoments.deficit {r : SpectralRecord} (V : TrialMoments r)
    (p : Point) (i : Fin r.trialCount) : ℝ :=
  V.energy p i - (r.testValue : ℝ) * V.centeredMass p i

def SpectralEnclosures (records : List SpectralRecord)
    (moments : ∀ r : SpectralRecord, TrialMoments r) : Prop :=
  ∀ r ∈ records, ∀ p, r.box.contains (coordinates p) →
    (∑ i, (r.weights i : ℝ) * (moments r).deficit p i) ≤ (r.deficitUpper : ℝ)

/-- Full-H1 admission, transfer and variational interpretation on the
actual target orbifold. The same moments occur in the numerical enclosure. -/
def OrbifoldRayleigh (T : ThetaFamily) (records : List SpectralRecord)
    (moments : ∀ r : SpectralRecord, TrialMoments r) : Prop :=
  ∀ r ∈ records, ∀ p, r.box.contains (coordinates p) →
    ∀ i, 0 ≤ (moments r).energy p i ∧ 0 ≤ (moments r).centeredMass p i ∧
      (0 < (moments r).centeredMass p i →
        T.orbifoldLambda (T.folded p.lengths (twist p)) ≤
          (moments r).energy p i / (moments r).centeredMass p i)

def ThetaSpec (T : ThetaFamily) (records : List SpectralRecord) : Prop :=
  ∀ r ∈ records, (r.testValue : ℝ) ≤ threshold → r.deficitUpper < 0 →
    ∀ p, r.box.contains (coordinates p) → lambda1 (atPoint T p).val < threshold

theorem theta_spec (T : ThetaFamily) (records : List SpectralRecord)
    (moments : ∀ r : SpectralRecord, TrialMoments r)
    (model : ThetaModel T) (enclosures : SpectralEnclosures records moments)
    (rayleigh : OrbifoldRayleigh T records moments) : ThetaSpec T records := by
  intro r hr htest hupper p hp
  have hupperReal : (r.deficitUpper : ℝ) < 0 := by exact_mod_cast hupper
  have hsurface := (model.1 p.lengths (twist p)).2.2
  have hlt := SurfaceTheta.WeightedDeficit.lt_test_of_weighted_deficit
    (fun i => (r.weights i : ℝ)) ((moments r).energy p) ((moments r).centeredMass p)
    (lambda1 (atPoint T p).val) (r.testValue : ℝ)
    (fun i => by exact_mod_cast r.weight_nonneg i)
    (fun i =>
      let h := rayleigh r hr p hp i
      ⟨h.1, h.2.1, fun hpos => hsurface.trans (h.2.2 hpos)⟩)
    ((enclosures r hr p hp).trans_lt hupperReal)
  exact hlt.trans_le htest

end Bolza.PaperSkeleton.SpectralLeaf
