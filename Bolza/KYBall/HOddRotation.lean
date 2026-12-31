/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.HOddDeck
import Bolza.KYBall.HLineRotation

/-! Irreducibility makes a nonzero odd part fill the first rotation copy. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.HOddRotation

open GluedCurve MeasureTheory SpectralTrace
open scoped ENNReal
open MarkedFrameTypes FrameRealizeColumns
open BolzaSpectralInput (eigenspace)
open GeneratorTransport (Generator)
open ThinPartRotationTriple
open HOddPullback (pullback)
open HOddDeck (first_eq_range first_hyperelliptic_even generator_pullback_commutes)

local notation "B" => SigmaLiftBase.markedComparison
local notation "U" => FirstEigenspace.Deck.pullback B
local notation "L" => Lp ℝ 2 (SigmaLiftBase.nativeVolume B)

theorem all_first_odd_of_nonzero (A : Cover) (T : Intertwiner) (hspan : SpansFirst A T)
    (hodd : ∃ x ∈ eigenspace markedGeometry A, x ≠ 0 ∧ pullback markedGeometry A x = -x) :
    AntipodalOddOnFirst A := by
  let P : L →ₗ[ℝ] L := pullback markedGeometry A
  let K : Submodule ℝ Triple :=
    (LinearMap.ker (P + (LinearMap.id : L →ₗ[ℝ] L))).comap T.toLinearMap
  have hK (v : Triple) : v ∈ K ↔ P (T.toLinearMap v) = -T.toLinearMap v := by
    change P (T.toLinearMap v) + T.toLinearMap v = 0 ↔ P (T.toLinearMap v) = -T.toLinearMap v
    exact add_eq_zero_iff_eq_neg
  obtain ⟨lift, _, hlift, _, _⟩ := NativeDeckLift.exists_native_lifts B
  have hstable (g : Generator) : ∀ v ∈ K, HLineRotation.generatorMap g v ∈ K := by
    intro v hv
    apply (hK _).mpr
    rw [← HLineRotation.generatorMap_eq g (lift g) (hlift g)]
    have hT : T.toLinearMap (HLineRotation.rhoDeck (lift g)⁻¹ v) =
        U (lift g)⁻¹ (T.toLinearMap v) :=
      DFunLike.congr_fun (T.isIntertwining' (lift g)⁻¹) v
    have hx : T.toLinearMap v ∈ eigenspace markedGeometry A := by
      rw [first_eq_range A T hspan]
      exact ⟨v, rfl⟩
    have hcomm := generator_pullback_commutes A g (lift g) (hlift g) (T.toLinearMap v)
      (first_hyperelliptic_even A T hspan hx)
    change P (U (lift g)⁻¹ (T.toLinearMap v)) =
      U (lift g)⁻¹ (P (T.toLinearMap v)) at hcomm
    rw [hT, hcomm, (hK v).mp hv, map_neg]
  have htop : K = ⊤ := by
    rcases invariant_submodule K (hstable .reciprocal) (hstable .negation) (hstable .cycle)
      with hbot | htop
    · obtain ⟨x, hx, hne, hparity⟩ := hodd
      rw [first_eq_range A T hspan] at hx
      obtain ⟨v, rfl⟩ := hx
      have hv := (hK v).mpr hparity
      rw [hbot, Submodule.mem_bot] at hv
      exact (hne ((congrArg T.toLinearMap hv).trans T.toLinearMap.map_zero)).elim
    · exact htop
  intro x hx
  rw [first_eq_range A T hspan] at hx
  obtain ⟨v, rfl⟩ := hx
  apply (HOddPullback.odd_iff_ae markedGeometry A _).mp
  exact (hK v).mp (by simp [htop])

end Bolza.KYBall.HOddRotation
