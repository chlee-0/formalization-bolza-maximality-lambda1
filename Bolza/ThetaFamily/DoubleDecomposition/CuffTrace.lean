/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasCuffPieces
public import Bolza.ThetaFamily.OrbitSurface.ConcreteAtlas
public import Bolza.ThetaFamily.AtlasMetric.ChainMetric

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleDecomposition.CuffTrace

open scoped UpperHalfPlane MatrixGroups
open Set Metric Topology
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open ThetaFamily.CuffCircle ThetaFamily.Double ThetaFamily.DoubleTopology
open ThetaFamily.DoubleAtlasBall ThetaFamily.DoubleAtlasCuffAxis
open ThetaFamily.DoubleAtlasCuffNormalize ThetaFamily.DoubleAtlasMarkedHalf
open ThetaFamily.DoubleAtlasRawHalf ThetaFamily.DoubleAtlasPieceCoordinates
open ThetaFamily.DoubleAtlasPieceChart ThetaFamily.DoubleAtlasFoldSewing
open ThetaFamily.DoubleAtlasSewingDomain
open ThetaFamily.AtlasMetric.ChainCharts ThetaFamily.AtlasMetric.ChainMetric
open ThetaFamily.AtlasMetric.ChainDistance
open ThetaFamily.OrbitSurface.ConcreteAtlas
open ThinPartUniformizingAction (nativeSL2)

variable {H : RightAngledHexagon} {t : Fin 3 → ℝ}

/-- The actual cuff on the sewn double with its arclength parameter. -/
def cuffTrace (H : RightAngledHexagon) (t : Fin 3 → ℝ) (i : Fin 3) (s : ℝ) : Double H t :=
  incl H t false (cuffParam H i (s : AddCircle (period H i)))

theorem cuffTrace_continuous (i : Fin 3) : Continuous (cuffTrace H t i) :=
  (incl_continuous H t false).comp
    ((cuffParam_continuous H i).comp (AddCircle.continuous_mk' (period H i)))

private theorem coord_pieces {U : Bool → Set (Pants H)}
    (hg : ∀ i s, cuffParam H i s ∈ U false ↔ paired H t i s ∈ U true)
    (f : sewnDomain H t U → ℍ) (b : Bool) (g : U b → ℍ)
    (hp : PieceCoordinates H (U b) g) (hf : ∀ x, f (sewnIncl U hg b x) = g x)
    (c : Bool) :
    ∃ a : SL(2, ℝ), ∀ (q : Piece H)
      (h : incl H t b (pieceInclusion H c q) ∈ sewnDomain H t U),
      f ⟨incl H t b (pieceInclusion H c q), h⟩ = nativeSL2 a (pieceOrientation c q.val) := by
  obtain ⟨a, ha⟩ := hp c
  refine ⟨a, fun q h => ?_⟩
  have hq : pieceInclusion H c q ∈ U b := (incl_mem_sewnDomain hg b _).mp h
  exact (hf ⟨pieceInclusion H c q, hq⟩).trans (ha q hq)

/-- A concrete G3f piece chart comes with the parametrized axis trace,
including at seam feet. -/
theorem pieceChart_cuffTrace (j : Fin 3) (s : ℝ) :
    ∃ (c : PieceChart H t) (G : ℝ → ℍ) (r : ℝ), 0 < r ∧ Isometry G ∧
      ∀ a, |a - s| < r → cuffTrace H t j a ∈ c.dom ∧ chartTotal c (cuffTrace H t j a) = G a := by
  obtain ⟨A⟩ := cuffAxis_exists H j
  obtain ⟨ρ₀, hρ₀, h₀⟩ := cuff_marked_half_pieces A s
  obtain ⟨ρ₁, hρ₁, h₁⟩ := cuff_marked_half_pieces A (t j - s)
  let r := min ρ₀ ρ₁
  have hr : 0 < r := lt_min hρ₀ hρ₁
  obtain ⟨D₀, hD₀⟩ := h₀ r hr (min_le_left _ _)
  obtain ⟨D₁, hD₁⟩ := h₁ r hr (min_le_right _ _)
  obtain ⟨a, _, f, ho, he, _, _, hf₀, hf₁⟩ :=
    sewn_marked_halves_chart H t j A.G s r hr A.iso A.carrier D₀ D₁
  let U := foldWindows H t j s r
  let hg := marked_halves_pair (t := t) D₀ D₁ A.iso A.carrier
  let C : PieceChart H t := ⟨sewnDomain H t U, f, ho, he, fun b c => by
    cases b
    · exact coord_pieces hg f false (fun x => (D₀.chart x).val) hD₀ hf₀ c
    · exact coord_pieces hg f true (fun x => nativeSL2 a (D₁.chart x).val)
        (postcompose_pieceCoordinates hD₁ a) hf₁ c⟩
  refine ⟨C, A.G, r, hr, A.iso, fun u hu => ?_⟩
  obtain ⟨hp, hc⟩ := D₀.trace u hu
  let q : U false := ⟨cuffParam H j u, hp⟩
  have hq : cuffTrace H t j u ∈ C.dom := (sewnIncl U hg false q).property
  refine ⟨hq, (chartTotal_on C hq).trans ?_⟩
  exact (hf₀ q).trans hc

theorem cuffTrace_chain_local (j : Fin 3) (s : ℝ) :
    ∃ r > 0, ∀ a b, |a - s| < r → |b - s| < r →
      chainDist (pieceAtlas H t) (cuffTrace H t j a) (cuffTrace H t j b) = |a - b| := by
  let A := pieceAtlas H t
  let f := cuffTrace H t j
  obtain ⟨c, G, r, hr, hG, hc⟩ := pieceChart_cuffTrace (H := H) (t := t) j s
  have hs : f s ∈ A.dom c := (hc s (by simpa using hr)).1
  obtain ⟨R, hR, hbound⟩ := exists_chartClosedBall A c hs
  let U := chartPreimage A c (ball (A.chart c (f s)) (R / 4))
  have hU : IsOpen U := isOpen_chartPreimage A c isOpen_ball
  have hsf : f s ∈ U := ⟨hs, mem_ball_self (by positivity)⟩
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp
    ((hU.preimage (cuffTrace_continuous j)).mem_nhds hsf)
  refine ⟨min r δ, lt_min hr hδ, fun a b ha hb => ?_⟩
  have ha' := lt_min_iff.mp ha
  have hb' := lt_min_iff.mp hb
  have hUa : f a ∈ U := hsub (show a ∈ ball s δ from by simpa [Real.dist_eq] using ha'.2)
  have hUb : f b ∈ U := hsub (show b ∈ ball s δ from by simpa [Real.dist_eq] using hb'.2)
  rw [chainDist_eq_chart_dist A c _ hR hbound hUa hUb]
  change dist (chartTotal c (cuffTrace H t j a)) (chartTotal c (cuffTrace H t j b)) = _
  rw [(hc a ha'.1).2, (hc b hb'.1).2, hG.dist_eq, Real.dist_eq]

end Bolza.ThetaFamily.DoubleDecomposition.CuffTrace
