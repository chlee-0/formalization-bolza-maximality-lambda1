/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientG4Cut
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientMarkedThetaRealization
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientMixedSeparation
import Bolza.TorusTwoHoledGeomMinimum
import Mathlib.Tactic.FinCases

noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledGeomMarked

open Set
open PaperSkeleton.Model PaperSkeleton.Geodesics PaperSkeleton.Theta
open PaperSkeleton.BersDraft.HyperellipticQuotientG4Cut (TraceCutStatement)
open PaperSkeleton.BersDraft.Incidence (Mixed mixed_cases)
open PaperSkeleton.BersDraft.HyperellipticQuotientMixedSeparation (one_mixed_cuff_separating)
open PaperSkeleton.BersDraft.HyperellipticQuotientMarkedThetaRealization (markedThetaRealization)
open PaperSkeleton.MetricPants.ActualCollars (collars_exist)
open ThetaFamily.DoubleDecomposition.CuffCurve (closedDoubleCuff)
open ThetaFamily.Symmetry.ClosedDoubleFamily (closedDoubleFamily)
open TorusTwoHoledGeomMinimum

variable {S : GenusTwo}

def cuffs (c₀ α β : SimpleGeodesic S.val) : Fin 3 → SimpleGeodesic S.val :=
  ![c₀, α, β]

def lengths (c₀ α β : SimpleGeodesic S.val) : Lengths :=
  ⟨fun i => (cuffs c₀ α β i).length, fun i => (cuffs c₀ α β i).positive⟩

theorem cuffs_pairwise (c₀ α β : SimpleGeodesic S.val)
    (hα : α ∈ alphaFamily c₀) (hβ : β ∈ betaFamily c₀ α) :
    Pairwise (fun i j => Disjoint (range (cuffs c₀ α β i).path)
      (range (cuffs c₀ α β j).path)) := by
  have hα₀ : Disjoint (range α.path) (range c₀.path) := hα
  obtain ⟨hβ₀, hβα, _⟩ := hβ
  have hβ₀' : Disjoint (range β.path) (range c₀.path) := hβ₀
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact (hij rfl).elim | exact hα₀ | exact hα₀.symm |
      exact hβ₀' | exact hβ₀'.symm | exact hβα | exact hβα.symm

private theorem all_mixed_of_preconnected {l : Lengths} {P : PantsDecomposition S l}
    (A : PaperSkeleton.MetricPants.ActualCollars.Collars P)
    (hc : ∀ i, IsPreconnected (range (P.curves i).path)ᶜ) :
    ∀ i, Mixed A i := by
  rcases mixed_cases A with hm | ⟨j, hj⟩
  · exact hm
  · exact (one_mixed_cuff_separating A j hj (hc j)).elim

/-- The marked form of closed-double realization
retains the trace of each of the three minimizing-family cuffs. -/
theorem realize_of_upstream (hCut : TraceCutStatement) (c₀ α β : SimpleGeodesic S.val)
    (h₀ : IsPreconnected (range c₀.path)ᶜ) (h₁ : IsPreconnected (range α.path)ᶜ)
    (hα : α ∈ alphaFamily c₀) (hβ : β ∈ betaFamily c₀ α) :
    let l := lengths c₀ α β
    ∃ (t : Triple) (f : @IsometryEquiv S.val.carrier (closedDoubleFamily l t).val.carrier
      (intrinsicPseudoMetric S.val) (intrinsicPseudoMetric (closedDoubleFamily l t).val)),
      ∀ i, f '' range (cuffs c₀ α β i).path = range (closedDoubleCuff l t i).path := by
  let l := lengths c₀ α β
  have hcut : ∃ P : PantsDecomposition S l, P.curves = cuffs c₀ α β :=
    hCut S (cuffs c₀ α β) (cuffs_pairwise c₀ α β hα hβ)
  obtain ⟨P, hP⟩ := hcut
  obtain ⟨A⟩ := collars_exist P
  have hconn (i : Fin 3) : IsPreconnected (range (P.curves i).path)ᶜ := by
    rw [hP]
    fin_cases i
    · exact h₀
    · exact h₁
    · exact hβ.2.2
  obtain ⟨t, f, hf⟩ := markedThetaRealization S l P A (all_mixed_of_preconnected A hconn)
  refine ⟨t, f, ?_⟩
  intro i
  have hi : P.curves i = cuffs c₀ α β i := congrFun hP i
  have htrace : f '' range (cuffs c₀ α β i).path = f '' range (P.curves i).path :=
    congrArg (fun c : SimpleGeodesic S.val => f '' range c.path) hi.symm
  exact htrace.trans (hf i)

end Bolza.TorusTwoHoledGeomMarked
