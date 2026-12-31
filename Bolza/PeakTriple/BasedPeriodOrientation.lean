/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakMarkedChart.PeriodReparam
public import Bolza.HyperellipticQuotientG9SeparatorDeckCommutator
import Bolza.PaperSkeleton.ClosedGeodesicsLoops

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakTriple.BasedPeriodOrientation

open Set
open scoped UpperHalfPlane
open Bolza.PaperSkeleton.Model
open Bolza.PaperSkeleton.ClosedGeodesicsLoops (projection_covering)
open Bolza.PaperSkeleton.Straightening.AxisTranslations (deck_eval_injective)
open Bolza.HyperellipticQuotientG9SeparatorDeckCommutator (BasedLift)
open Bolza.PeakMarkedChart.PeriodReparam (exists_reparam)

variable {X : Surface} {x : X.carrier} {p q : Path x x} {z : ℍ} {g k : X.group}

private theorem same_of_reparam (hp : BasedLift p z g) (hq : BasedLift q z k)
    (r : C(unitInterval, unitInterval)) (h₀ : r 0 = 0) (h₁ : r 1 = 1)
    (hr : ∀ t, q (r t) = p t) : g = k := by
  obtain ⟨P, hP⟩ := hp
  obtain ⟨Q, hQ⟩ := hq
  have hcomp : X.projection ∘ P = X.projection ∘ (Q ∘ r) := by
    funext t
    exact (hP t).trans ((hQ (r t)).trans (hr t)).symm
  have hstart : P 0 = Q (r 0) := by rw [h₀, P.source, Q.source]
  have hlift := (projection_covering X).eq_of_comp_eq P.continuous
    (Q.continuous.comp r.continuous) hcomp 0 hstart
  have he := congrFun hlift 1
  change P 1 = Q (r 1) at he
  rw [h₁, P.target, Q.target] at he
  exact deck_eval_injective X z he

/-- Embedded based periods with the same trace give the same deck
motion up to reversing the direction of traversal. -/
theorem same_or_inverse (hp : BasedLift p z g) (hq : BasedLift q z k)
    (hpi : InjOn p {t | (t : ℝ) < 1}) (hqi : InjOn q {t | (t : ℝ) < 1})
    (htrace : range p = range q) : g = k ∨ g = k⁻¹ := by
  obtain ⟨e, he, hends⟩ := exists_reparam q p hqi hpi htrace
  rcases hends with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · exact Or.inl (same_of_reparam hp hq ⟨e, e.continuous⟩ h₀ h₁ he)
  · let r : C(unitInterval, unitInterval) :=
      ⟨unitInterval.symm ∘ e, unitInterval.continuous_symm.comp e.continuous⟩
    have hr₀ : r 0 = 0 := by
      change unitInterval.symm (e 0) = 0
      rw [h₀, unitInterval.symm_one]
    have hr₁ : r 1 = 1 := by
      change unitInterval.symm (e 1) = 1
      rw [h₁, unitInterval.symm_zero]
    have hr (t : unitInterval) : q.symm (r t) = p t := by
      change q (unitInterval.symm (unitInterval.symm (e t))) = _
      rw [unitInterval.symm_symm, he]
    exact Or.inr (same_of_reparam hp hq.symm r hr₀ hr₁ hr)

end Bolza.PeakTriple.BasedPeriodOrientation
