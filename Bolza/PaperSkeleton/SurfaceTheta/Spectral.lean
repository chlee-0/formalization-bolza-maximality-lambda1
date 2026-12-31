/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.SpectralLeaf
import Bolza.PaperSkeleton.SurfaceTheta.WeightedDeficit

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.SurfaceTheta.Spectral
open Model Constants Theta ThetaCoordinates RationalBoxes
open SpectralLeaf (SpectralRecord TrialMoments SpectralEnclosures OrbifoldRayleigh)

/-- The recorded trial moments bound the first eigenvalue of the target surface
using the same centered mass and quotient as in the author interface. -/
def SurfaceRayleigh (S : Lengths → Triple → GenusTwo) (records : List SpectralRecord)
    (moments : ∀ r : SpectralRecord, TrialMoments r) : Prop :=
  ∀ r ∈ records, ∀ p, r.box.contains (coordinates p) →
    ∀ i, 0 ≤ (moments r).energy p i ∧ 0 ≤ (moments r).centeredMass p i ∧
      (0 < (moments r).centeredMass p i →
        lambda1 (S p.lengths (twist p)).val ≤
          (moments r).energy p i / (moments r).centeredMass p i)

theorem surfaceRayleigh_of_orbifold {T : ThetaFamily} {records : List SpectralRecord}
    {moments : ∀ r : SpectralRecord, TrialMoments r}
    (model : ThetaModel T) (rayleigh : OrbifoldRayleigh T records moments) :
    SurfaceRayleigh T.surface records moments := by
  intro r hr p hp i
  obtain ⟨he, hm, h⟩ := rayleigh r hr p hp i
  exact ⟨he, hm, fun hpos => ((model.1 p.lengths (twist p)).2.2).trans (h hpos)⟩

def ThetaSpec (S : Lengths → Triple → GenusTwo) (records : List SpectralRecord) : Prop :=
  ∀ r ∈ records, (r.testValue : ℝ) ≤ threshold → r.deficitUpper < 0 →
    ∀ p, r.box.contains (coordinates p) → lambda1 (S p.lengths (twist p)).val < threshold

theorem theta_spec (S : Lengths → Triple → GenusTwo) (records : List SpectralRecord)
    (moments : ∀ r : SpectralRecord, TrialMoments r)
    (enclosures : SpectralEnclosures records moments)
    (rayleigh : SurfaceRayleigh S records moments) : ThetaSpec S records := by
  intro r hr htest hupper p hp
  have hupperReal : (r.deficitUpper : ℝ) < 0 := by exact_mod_cast hupper
  have hlt := WeightedDeficit.lt_test_of_weighted_deficit
    (fun i => (r.weights i : ℝ)) ((moments r).energy p) ((moments r).centeredMass p)
    (lambda1 (S p.lengths (twist p)).val) (r.testValue : ℝ)
    (fun i => by exact_mod_cast r.weight_nonneg i)
    (rayleigh r hr p hp) ((enclosures r hr p hp).trans_lt hupperReal)
  exact hlt.trans_le htest

end Bolza.PaperSkeleton.SurfaceTheta.Spectral
