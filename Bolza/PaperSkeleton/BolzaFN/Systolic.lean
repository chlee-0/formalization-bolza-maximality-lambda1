/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BolzaFN.Essential
public import Bolza.PaperSkeleton.BolzaFN.Rigidity
public import Bolza.PaperSkeleton.Thin
public import Bolza.PaperSkeleton.ClosedGeodesics
public import Bolza.PaperSkeleton.Reference
public import Bolza.ThetaFamily.DoubleDecomposition.ThetaDecomposition
public import Bolza.ThetaFamily.Symmetry.ClosedDoubleFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The lower bound comes from the reference geometry, independently of
the spectral enclosures. Only upper bounds on lengths of explicit model
paths need to be provided. No systolic lower bound is a field of Arcs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN

open Set Topology
open scoped ENNReal
open Model (Surface Isometric systole intrinsicPseudoMetric)
open Theta (Triple)
open Reference (BolzaWitness surface)
open Geodesics (BalancedCut)
open ThetaFamily.DoubleDecomposition.ThetaDecomposition (closedDoubleBalancedCut)
open ThetaFamily.Symmetry.ClosedDoubleFamily (closedDoubleFamily)

theorem reference_lower (B : BolzaWitness) :
    ENNReal.ofReal (2 * a) ≤ systole (surface B) := by
  rw [Thin.systole_eq_native]
  apply le_sInf
  rintro L ⟨z, q, hn, hv, _⟩
  rw [← hv]
  exact ThinPartAmbientLengthMetric.noncontractible_variation_lower
    B.geometry.group B.geometry.disjoint B.geometry.analytic
    WPNativeBolzaEvaluation.systole (B.systoleInput B.geometry) q hn

theorem systole_eq {X Y : Surface} (h : Isometric X Y) :
    systole X = systole Y := by
  letI : PseudoEMetricSpace X.carrier := intrinsicPseudoMetric X
  letI : PseudoEMetricSpace Y.carrier := intrinsicPseudoMetric Y
  obtain ⟨e⟩ := h
  let g : X.carrier ≃ᵢ Y.carrier := e
  exact (ThinPartSourceThin.rectifiableSystole_isometry g.toHomeomorph g.isometry).symm

section Cut

variable {X : Surface} (K : BalancedCut X)

def cuffTraceSet (i : Fin K.count) : Set X.carrier := range (K.curves i).path

theorem closed_sides_cover :
    closure (K.side false) ∪ closure (K.side true) = univ := by
  apply eq_univ_of_forall
  intro z
  by_cases hz : z ∈ ⋃ i, range (K.curves i).path
  · left
    apply frontier_subset_closure
    rwa [K.boundsEachSide]
  · have hm : z ∈ K.side false ∪ K.side true := by rw [K.complement]; exact hz
    rcases hm with hf | ht
    · exact Or.inl (subset_closure hf)
    · exact Or.inr (subset_closure ht)

theorem closed_sides_meet :
    closure (K.side false) ∩ closure (K.side true) ⊆ ⋃ i, cuffTraceSet K i := by
  rintro z ⟨hf, ht⟩
  rw [closure_eq_interior_union_frontier, (K.openSide false).interior_eq,
    K.boundsEachSide] at hf
  rw [closure_eq_interior_union_frontier, (K.openSide true).interior_eq,
    K.boundsEachSide] at ht
  rcases hf with hf | hf
  · rcases ht with ht | ht
    · exact (disjoint_left.mp K.sides_disjoint hf ht).elim
    · exact ht
  · exact hf

theorem essential_crossing {i j : Fin K.count} (hij : i ≠ j)
    {z w : X.carrier} (hz : z ∈ cuffTraceSet K i) (hw : w ∈ cuffTraceSet K j)
    (p : Path z w) (q : Path w z) (hp : range p ⊆ closure (K.side false))
    (hq : range q ⊆ closure (K.side true)) :
    ¬ (p.trans q).Homotopic (Path.refl z) :=
  essential_of_distinct_cuffs p q _ _ isClosed_closure isClosed_closure (closed_sides_cover K)
    hp hq (cuffTraceSet K) (fun k => (isCompact_range (K.curves k).path.continuous).isClosed)
    K.disjoint (closed_sides_meet K) hij hz hw

/-- A certificate for two paths with a common upper bound on their total
variation in the native metric. The witness d can be their half length. -/
def Arcs (i j : Fin K.count) (U : ℝ) : Prop :=
  ∃ z ∈ cuffTraceSet K i, ∃ w ∈ cuffTraceSet K j,
    ∃ (p : Path z w) (q : Path w z) (d : ℝ),
      range p ⊆ closure (K.side false) ∧ range q ⊆ closure (K.side true) ∧
      0 ≤ d ∧ ClosedGeodesics.variation X (p.trans q) ≤ ENNReal.ofReal (2 * d) ∧
      Real.cosh d ≤ U

theorem lower_of_arcs {i j : Fin K.count} (hij : i ≠ j)
    {U : ℝ} (ha : Arcs K i j U) (hs : ENNReal.ofReal (2 * a) ≤ systole X) :
    C ≤ U := by
  obtain ⟨z, hz, w, hw, p, q, d, hp, hq, hd, hv, hu⟩ := ha
  have hn := essential_crossing K hij hz hw p q hp hq
  have hb : systole X ≤ ClosedGeodesics.variation X (p.trans q) :=
    sInf_le ⟨z, p.trans q, hn, rfl, hv.trans_lt ENNReal.ofReal_lt_top⟩
  have h := (hs.trans hb).trans hv
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (by linarith [a_pos] : 0 ≤ 2 * a),
    ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * d)] at h'
  have had : a ≤ d := by linarith
  exact cosh_a.symm.trans_le ((Real.cosh_strictMonoOn.monotoneOn a_pos.le hd had).trans hu)

end Cut

/-- This is a pure model-geometry target. For each pair, join the chosen
folds through the one- or two-hexagon development and return on the other
copy. Only the indicated shifts are needed. -/
def ModelArcs (r : Triple) : Prop :=
  ∀ i j : Fin 3, i ≠ j → ∀ k, Shift (r j) k →
    Arcs (closedDoubleBalancedCut lengths (twice r)) i j (F (r i) (r j + k))

theorem tests_of_model {r : Triple} (m : ModelArcs r)
    (hs : ENNReal.ofReal (2 * a) ≤ systole (closedDoubleFamily lengths (twice r)).val) :
    Tests r := by
  intro i j hij k hk
  exact lower_of_arcs (closedDoubleBalancedCut lengths (twice r)) hij (m i j hij k hk) hs

theorem rigidity_of_systole {r : Triple} (hr : Centered r) (m : ModelArcs r)
    (hs : ENNReal.ofReal (2 * a) ≤ systole (closedDoubleFamily lengths (twice r)).val) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ twice r = signed e :=
  rigidity hr (tests_of_model m hs)

end Bolza.PaperSkeleton.BolzaFN
