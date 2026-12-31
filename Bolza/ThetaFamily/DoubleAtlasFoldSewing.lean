/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasFoldMatch

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleAtlasFoldSewing

open scoped UpperHalfPlane MatrixGroups
open Set Metric Topology
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Lines
open HyperbolicPants.Gluing
open ThetaFamily.CuffCircle ThetaFamily.Double
open ThetaFamily.DoubleAtlasCuffMotion ThetaFamily.DoubleAtlasMarkedHalf
open ThetaFamily.DoubleAtlasSewingDomain ThetaFamily.DoubleAtlasSewingChart
open ThetaFamily.DoubleAtlasFoldMatch
open ThinPartUniformizingAction (nativeSL2)

/-- The same arclength radius about the two equivalent cuff representatives. -/
def foldWindows (H : RightAngledHexagon) (t : Fin 3 → ℝ) (j : Fin 3) (s r : ℝ) :
    Bool → Set (Pants H)
  | false => ball (cuffParam H j s) r
  | true => ball (cuffParam H j ((t j - s : ℝ) : AddCircle (period H j))) r

/-- The two normalized metric half-disks sew to one open hyperbolic chart,
using the positive half-turn on the second pants. -/
theorem sewn_marked_halves_chart (H : RightAngledHexagon) (t : Fin 3 → ℝ)
    (j : Fin 3) (G : ℝ → ℍ) (s r : ℝ) (hr : 0 < r)
    (hG : Isometry G) (hL : range G = (H.line (cuffIndex j)).carrier)
    (D₀ : MarkedHalf H j G s r) (D₁ : MarkedHalf H j G (t j - s) r) :
    let U := foldWindows H t j s r
    let hglue := marked_halves_pair (t := t) D₀ D₁ hG hL
    ∃ a : SL(2, ℝ), (∀ u, nativeSL2 a (G u) = G (t j - u)) ∧
      ∃ chart : sewnDomain H t U → ℍ,
        IsOpen (sewnDomain H t U) ∧ IsOpenEmbedding chart ∧ range chart = ball (G s) r ∧
        incl H t false (cuffParam H j s) ∈ sewnDomain H t U ∧
        (∀ x, chart (sewnIncl U hglue false x) = (D₀.chart x).val) ∧
        ∀ y, chart (sewnIncl U hglue true y) = nativeSL2 a (D₁.chart y).val := by
  dsimp only
  let U := foldWindows H t j s r
  let hg := marked_halves_pair (t := t) D₀ D₁ hG hL
  let L := H.line (cuffIndex j)
  obtain ⟨a, ha, hscore⟩ := line_fold L G hG hL (t j)
  have hc : nativeSL2 a (G (t j - s)) = G s := by
    rw [ha]
    congr 1
    ring
  have ho (b : Bool) : IsOpen (U b) := by cases b <;> exact isOpen_ball
  let e := foldHalfHomeomorph L (G s) (G (t j - s)) r a hc hscore
  let e₁ := D₁.chart.toHomeomorph.trans e
  have hmatch (p : U false) (q : U true) :
      incl H t false p.val = incl H t true q.val ↔ (D₀.chart.toHomeomorph p).val = (e₁ q).val :=
    fold_fibre_iff D₀ D₁ hG hL ha hscore p q
  obtain ⟨chart, hopen, he, hRange, h₀, h₁⟩ :=
    sew_halfCharts ho hg L isOpen_ball D₀.chart.toHomeomorph e₁ hmatch
  have hcenter : incl H t false (cuffParam H j s) ∈ sewnDomain H t U :=
    Or.inl ⟨_, mem_ball_self hr, rfl⟩
  exact ⟨a, ha, chart, hopen, he, hRange, hcenter, h₀, h₁⟩

end Bolza.ThetaFamily.DoubleAtlasFoldSewing
