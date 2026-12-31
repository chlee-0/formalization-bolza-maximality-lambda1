/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.CenteredRayleigh
public import Bolza.PaperSkeleton.SurfaceTheta.Spectral
public import Bolza.ThetaFamily.Symmetry.ClosedDoubleFamily

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.PantsRayleigh

open MeasureTheory
open scoped NNReal
open PaperSkeleton.Model (Surface lambda1)
open PaperSkeleton.Theta (Lengths Point Triple twist)
open PaperSkeleton.ThetaCoordinates (coordinates)
open PaperSkeleton.SpectralLeaf (SpectralRecord TrialMoments)
open PaperSkeleton.SurfaceTheta.Spectral (SurfaceRayleigh)
open HyperbolicPants.Gluing (Pants)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open ThetaFamily.OrbitSurface.ClosedDouble (closedDoubleSurface)
open ThetaFamily.Symmetry.ClosedDoubleFamily (closedDoubleFamily)
open LipschitzNativeH1.Admission (SourceH1 sourceVolume sourceValue sourceDirichlet)
open Descent (CuffCompatible)
open Integrals.Energy (pantsEnergy)
open Integrals.Quotient (pantsVariance centeredMass surfaceTrial_quotient)

/-- Record-specific trial data on the target pants at `(p.lengths, twist p)`.
The moment identities use one pants, with no factor of two. Producing these
trials from the source records and identifying their physical moments are
inputs, as are the separate numerical enclosures in `SpectralEnclosures`. -/
def PantsTrials (records : List SpectralRecord)
    (moments : ∀ r : SpectralRecord, TrialMoments r) : Prop :=
  ∀ r ∈ records, ∀ p : Point, r.box.contains (coordinates p) →
    ∀ i : Fin r.trialCount, ∃ (f : Pants (thetaHexagon p.lengths) → ℝ) (K : ℝ≥0),
      CuffCompatible (twist p) f ∧ LipschitzWith K f ∧
        (moments r).energy p i = pantsEnergy f ∧
        (moments r).centeredMass p i = pantsVariance p.lengths f

private theorem source_energy_nonneg (X : Surface) (u : SourceH1 X) :
    0 ≤ sourceDirichlet X u u := by
  let A := ThinPartAmbientL2.canonicalCover X.group X.disjoint
  unfold sourceDirichlet
  rw [ThinPartSourceOperator.dirichlet_pull X.group X.disjoint X.projection X.quotient
    X.projection_eq X.localDiffeo X.pullback A u u]
  exact ThinPartAmbientResolvent.dirichlet_nonneg A
    (ThinPartIsometryAnalytic.groups_analytic X.group) _

/-- The quotient Rayleigh constraint
for a cuff-compatible Lipschitz trial on the actual model pants. -/
theorem pants_deficit_nonneg_of_level (l : Lengths) (t : Triple)
    (f : Pants (thetaHexagon l) → ℝ) (hc : CuffCompatible t f)
    {K : ℝ≥0} (hf : LipschitzWith K f) {level : ℝ} (hlevel : 0 ≤ level)
    (hspectral : level ≤ lambda1 (closedDoubleFamily l t).val) :
    0 ≤ pantsEnergy f - level * pantsVariance l f := by
  let X := closedDoubleSurface l t
  obtain ⟨u, _, hE, hV, hQ⟩ := surfaceTrial_quotient l t f hc hf
  by_cases hpos : 0 < pantsVariance l f
  · have hposX : 0 < centeredMass (sourceVolume X) (sourceValue X u) := by
      rw [hV]
      exact mul_pos (by norm_num) hpos
    have hray := (CenteredRayleigh.lambda1_le_trialQuotient X u hposX).trans_eq (hQ hpos)
    exact sub_nonneg.mpr ((le_div_iff₀ hpos).mp (hspectral.trans hray))
  · have he := source_energy_nonneg X u
    rw [hE] at he
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hlevel (le_of_not_gt hpos)).trans
      (nonneg_of_mul_nonneg_right he (by norm_num)))

#print axioms pants_deficit_nonneg_of_level

/-- Double the target pants trial, then apply the centered Rayleigh bound.
The doubled Dirichlet and centered-mass integrals also give both signs. -/
theorem surfaceRayleigh_of_pantsTrials {records : List SpectralRecord}
    {moments : ∀ r : SpectralRecord, TrialMoments r} (trials : PantsTrials records moments) :
    SurfaceRayleigh closedDoubleFamily records moments := by
  intro r hr p hp i
  obtain ⟨f, K, hc, hf, henergy, hmass⟩ := trials r hr p hp i
  let X := closedDoubleSurface p.lengths (twist p)
  obtain ⟨u, _, hE, hV, hQ⟩ := surfaceTrial_quotient p.lengths (twist p) f hc hf
  have he := source_energy_nonneg X u
  have hv : 0 ≤ centeredMass (sourceVolume X) (sourceValue X u) := by
    unfold centeredMass
    exact integral_nonneg (fun _ => sq_nonneg _)
  rw [hE] at he
  rw [hV] at hv
  rw [henergy, hmass]
  refine ⟨nonneg_of_mul_nonneg_right he (by norm_num),
    nonneg_of_mul_nonneg_right hv (by norm_num), fun hpos => ?_⟩
  have hposX : 0 < centeredMass (sourceVolume X) (sourceValue X u) := by
    rw [hV]
    exact mul_pos (by norm_num) hpos
  change lambda1 X ≤ pantsEnergy f / pantsVariance p.lengths f
  exact (CenteredRayleigh.lambda1_le_trialQuotient X u hposX).trans_eq (hQ hpos)

end Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.PantsRayleigh
