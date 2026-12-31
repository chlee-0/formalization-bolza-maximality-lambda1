/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.ActualHexagonsChart
public import Bolza.PaperSkeleton.MetricPants.ActualHexagonsIncidence
public import Bolza.PaperSkeleton.MetricPants.SignedCuffArcLengths
public import Bolza.PaperSkeleton.MetricPants.CyclicChamberHexagon

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ActualHexagons

open Set Metric Topology Model Theta TauCeti HyperbolicPants.Gluing
open HyperbolicPolygons.Lines HyperbolicPolygons.Hexagon HyperbolicPolygons.Area
open ThinPartNativeHalfspaces
open MetricPants.ActualCollars MetricPants.EndComparison MetricPants.CutCollarLift
open MetricPants.CollarCompressionMap MetricPants.SeamLiftData MetricPants.ProjectedSeamDisjoint
open MetricPants.LabelledSeamWalk MetricPants.CompressedJordanWalks MetricPants.SignedCuffPeriodCut
open MetricPants.PlanarCuffsChart MetricPants.PlanarCuffs MetricPants.PlanarCrosscutExhaustion.Domain
open MetricPants.ActualLiftedSeamChambers MetricPants.SeamChamberOrbits MetricPants.CyclicChamberHexagon
open MetricPants.ActualHexagonsClosure MetricPants.ActualHexagonsChart MetricPants.ActualHexagonsWalk
open MetricPants.ActualHexagonsFrontier MetricPants.ActualHexagonsIncidence
open MetricPants.ActualHexagonsEdges MetricPants.SeamLiftTranslate MetricPants.SignedCuffWalkArc
open MetricPants.SignedCuffArcLengths MetricPants.SeamCuffHalfLengths
open MetricPants.LorentzLineMotion MetricPants.CutPieceCover MetricPants.AlternatingSixEdges
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b}

structure CyclicFrontier (Ω : Set ℍ) (q : Fin 3 ≃ Adjacent A b)
    (T : ∀ c : Adjacent A b, InwardLift hz c) (S : Fin 3 → SeamLift A b z)
    (s t : Fin 3 → ℝ) (side : Fin 3 → Bool) where
  located : ChamberFrontier Ω q T S s t side
  distinct : Function.Injective located.walk.vertex
  start_mem : ∀ j, located.walk.vertex j ∈ (located.line j).carrier
  end_mem : ∀ j, located.walk.vertex (j + 1) ∈ (located.line j).carrier
  frontier_eq : frontier Ω =
    ⋃ j, range (pathPoint (located.walk.vertex j) (located.walk.vertex (j + 1)))

structure ChamberBoundary (Ω : Set ℍ) (q : Fin 3 ≃ Adjacent A b)
    (T : ∀ c : Adjacent A b, InwardLift hz c) (S : Fin 3 → SeamLift A b z)
    (s t : Fin 3 → ℝ) (side : Fin 3 → Bool) where
  cyclic : CyclicFrontier Ω q T S s t side
  boundary : SixEdgeBoundary Ω
  vertex_eq : boundary.vertex = cyclic.located.walk.vertex
  line_eq : boundary.line = cyclic.located.line

structure ChamberHexagon (Ω : Set ℍ) (q : Fin 3 ≃ Adjacent A b)
    (T : ∀ c : Adjacent A b, InwardLift hz c) (S : Fin 3 → SeamLift A b z)
    (s t : Fin 3 → ℝ) (side : Fin 3 → Bool) where
  cyclic : CyclicFrontier Ω q T S s t side
  hexagon : RightAngledHexagon
  region_eq : region hexagon = closure Ω
  vertex_eq : hexagon.vertex = cyclic.located.walk.vertex
  line_eq : ∀ j, (hexagon.line j).carrier = (cyclic.located.line j).carrier
  proj_inj : InjOn (project D b z) (Subtype.val ⁻¹' region hexagon)
  seam_support : ∀ i, (hexagon.line (seamIndex i)).carrier =
    ((cyclic.located.seamDeck i).val : ℍ ≃ᵢ ℍ) '' (S i).line.carrier
  cuff_support : ∀ i, (hexagon.line (cuffIndex i)).carrier =
    (translateAxis (T (q i)).boundary (cyclic.located.cuffDeck i)).axis

variable (q : Fin 3 ≃ Adjacent A b) (T : ∀ c : Adjacent A b, InwardLift hz c)
variable (S : Fin 3 → SeamLift A b z) (s t : Fin 3 → ℝ) (f : Adjacent A b ≃ Fin 3)

/-- The same complementary chart walks serve all lifts, and each walk
is realized by a chamber. -/
def ChamberPair (F : MetricPants.SeamComplementCover.BaseCut D b z → ℂ)
    (Q : (Fin 3 → Bool) → ClosedPiece D b z → Prop) : Prop :=
  ∃ a₀ a₁ : Bool,
    let V₀ := chartChamber q T S s t f F false (!a₀) (!a₁)
    let V₁ := chartChamber q T S s t f F true a₀ a₁
    (∃ u : ClosedPiece D b z, u.val ∈ liftedCutDomain S ∧ projects D b z (chamber S u.val) = V₀) ∧
    (∃ u : ClosedPiece D b z, u.val ∈ liftedCutDomain S ∧ projects D b z (chamber S u.val) = V₁) ∧
    ∀ u : ClosedPiece D b z, u.val ∈ liftedCutDomain S →
      let V := projects D b z (chamber S u.val)
      (V = V₀ ∨ V = V₁) ∧
      InjOn (project D b z) (Subtype.val ⁻¹' closure (chamber S u.val)) ∧
      (V = V₀ → Q (fun i => bits false (!a₀) (!a₁) (f (q i))) u) ∧
      (V = V₁ → Q (fun i => bits true a₀ a₁ (f (q i))) u)

private theorem ChamberPair.map
    {F : MetricPants.SeamComplementCover.BaseCut D b z → ℂ}
    {Q Q' : (Fin 3 → Bool) → ClosedPiece D b z → Prop}
    (h : ChamberPair q T S s t f F Q)
    (hm : ∀ side u, u.val ∈ liftedCutDomain S →
      InjOn (project D b z) (Subtype.val ⁻¹' closure (chamber S u.val)) → Q side u → Q' side u) :
    ChamberPair q T S s t f F Q' := by
  unfold ChamberPair at h ⊢
  obtain ⟨a₀, a₁, hu₀, hu₁, hall⟩ := h
  refine ⟨a₀, a₁, hu₀, hu₁, fun u hu => ?_⟩
  obtain ⟨hproj, hi, h₀, h₁⟩ := hall u hu
  exact ⟨hproj, hi, fun e => hm _ u hu hi (h₀ e), fun e => hm _ u hu hi (h₁ e)⟩

private theorem cyclic_of_chart
    (F : MetricPants.SeamComplementCover.BaseCut D b z → ℂ) (hF : Function.Injective F)
    (d a c : Bool) (u : ClosedPiece D b z) (hu : u.val ∈ liftedCutDomain S)
    (hp : projects D b z (chamber S u.val) = chartChamber q T S s t f F d a c)
    (hcl : closure (chartChamber q T S s t f F d a c) =
      F ⁻¹' closure (inside (chartJordan q T S s t f F d a c)))
    (hf : frontier (inside (chartJordan q T S s t f F d a c)) = chartJordan q T S s t f F d a c)
    (hJ : IsJordanCurve (chartJordan q T S s t f F d a c))
    [SimplyConnectedSpace (closure (chartChamber q T S s t f F d a c))]
    [LocallyPathConnectedSpace (closure (chartChamber q T S s t f F d a c))]
    (hi : InjOn (project D b z) (Subtype.val ⁻¹' closure (chamber S u.val)))
    (hst : ∀ i, s i < t i) (hts : ∀ i, t i < s i + 1)
    (hStart : ∀ i, cuffLabel hz (S i).startAxis = q i)
    (hEnd : ∀ i, cuffLabel hz (S i).endAxis = q (i + 1))
    (hs : ∀ i, boundaryAt (T (q i)) (s i) = incoming S i)
    (ht : ∀ i, boundaryAt (T (q i)) (t i) = outgoing S i)
    (he : ∀ i, IsEmbedding (projectedSegment (S i)))
    (hd : Pairwise (fun i j => Disjoint (range (projectedSegment (S i)))
      (range (projectedSegment (S j))))) :
    Nonempty (CyclicFrontier (chamber S u.val) q T S s t (fun i => bits d a c (f (q i)))) := by
  let side := fun i => bits d a c (f (q i))
  obtain ⟨K⟩ := closureSection S u hu hp hi
  have hx (x : MetricPants.SeamComplementCover.BaseCut D b z) :=
    chartBoundary_membership q T S s t f F hF d a c x hcl hf hJ
  obtain ⟨W⟩ := liftWalk S u hp K (walkEdge_continuous q S T s t side he)
    (walkEdge_start q S T s t side hs) (walkEdge_end q S T s t side ht)
    (fun j v => (hx _).mpr ⟨j, v, rfl⟩) (fun x h => (hx x).mp h)
  obtain ⟨B⟩ := locateWalk W
  exact ⟨⟨B, B.walk.vertex_injective (walkVertex_injective q S hStart hEnd hd),
    fun j => B.path_on_line j 0, fun j => B.path_end j ▸ B.path_on_line j 1,
    B.frontier_eq hst hts he⟩⟩

/-- Lift both cyclic six-segment walks to each of their actual chambers. -/
theorem chamber_frontier_lift
    (q : Fin 3 ≃ Adjacent A b) (T : ∀ c : Adjacent A b, InwardLift hz c)
    (R : Width) (hR : R.val < A.width) (e : D.side b ≃ₜ interior pantsRegion)
    (S : Fin 3 → SeamLift A b z) (s t : Fin 3 → ℝ)
    (hst : ∀ i, s i < t i) (hts : ∀ i, t i < s i + 1)
    (hStart : ∀ i, cuffLabel hz (S i).startAxis = q i)
    (hEnd : ∀ i, cuffLabel hz (S i).endAxis = q (i + 1))
    (hs : ∀ i, boundaryAt (T (q i)) (s i) = incoming S i)
    (ht : ∀ i, boundaryAt (T (q i)) (t i) = outgoing S i)
    (he : ∀ i, IsEmbedding (projectedSegment (S i)))
    (hd : Pairwise (fun i j => Disjoint (range (projectedSegment (S i)))
      (range (projectedSegment (S j)))))
    (f : Adjacent A b ≃ Fin 3) (H : PlanarCuffRegions T R hR e f) :
    ChamberPair q T S s t f (cutToComplex T R hR e) (fun side u =>
      Nonempty (CyclicFrontier (chamber S u.val) q T S s t side)) := by
  let F := cutToComplex T R hR e
  have hF : Function.Injective F := (cutChart_embedding T R hR e).injective
  obtain ⟨a₀, a₁, hj₀, hj₁, hf₀, hf₁, _, _, _, _, _, hcl₀, hcl₁, _, _, _, hu₀, hu₁, hall, _⟩ :=
    ActualChamberLifts.actual_chamber_lifts q T R hR e S s t hst hts hStart hEnd hs ht he hd f H
  unfold ChamberPair
  refine ⟨a₀, a₁, hu₀, hu₁, fun u hu => ?_⟩
  obtain ⟨hp, _, hsc, hlpc, hi⟩ := hall u hu
  refine ⟨hp, hi, ?_, ?_⟩
  · intro h
    letI sc₀ : SimplyConnectedSpace (closure (chartChamber q T S s t f F false (!a₀) (!a₁))) := h ▸ hsc
    letI lpc₀ : LocallyPathConnectedSpace (closure (chartChamber q T S s t f F false (!a₀) (!a₁))) := h ▸ hlpc
    exact cyclic_of_chart q T S s t f F hF false (!a₀) (!a₁) u hu h hcl₀ hf₀ hj₀
      hi hst hts hStart hEnd hs ht he hd
  · intro h
    letI sc₁ : SimplyConnectedSpace (closure (chartChamber q T S s t f F true a₀ a₁)) := h ▸ hsc
    letI lpc₁ : LocallyPathConnectedSpace (closure (chartChamber q T S s t f F true a₀ a₁)) := h ▸ hlpc
    exact cyclic_of_chart q T S s t f F hF true a₀ a₁ u hu h hcl₁ hf₁ hj₁
      hi hst hts hStart hEnd hs ht he hd

/-- Incidence and strict side membership make each cyclic frontier a
six-edge boundary with the original translated geometric supports. -/
theorem chamber_sixEdgeBoundary
    (q : Fin 3 ≃ Adjacent A b) (T : ∀ c : Adjacent A b, InwardLift hz c)
    (R : Width) (hR : R.val < A.width) (e : D.side b ≃ₜ interior pantsRegion)
    (S : Fin 3 → SeamLift A b z) (s t : Fin 3 → ℝ)
    (hst : ∀ i, s i < t i) (hts : ∀ i, t i < s i + 1)
    (hStart : ∀ i, cuffLabel hz (S i).startAxis = q i)
    (hEnd : ∀ i, cuffLabel hz (S i).endAxis = q (i + 1))
    (hs : ∀ i, boundaryAt (T (q i)) (s i) = incoming S i)
    (ht : ∀ i, boundaryAt (T (q i)) (t i) = outgoing S i)
    (he : ∀ i, IsEmbedding (projectedSegment (S i)))
    (hd : Pairwise (fun i j => Disjoint (range (projectedSegment (S i)))
      (range (projectedSegment (S j)))))
    (f : Adjacent A b ≃ Fin 3) (H : PlanarCuffRegions T R hR e f) :
    ChamberPair q T S s t f (cutToComplex T R hR e) (fun side u =>
      Nonempty (ChamberBoundary (chamber S u.val) q T S s t side)) := by
  apply ChamberPair.map q T S s t f
    (chamber_frontier_lift q T R hR e S s t hst hts hStart hEnd hs ht he hd f H)
  rintro side u hu _ ⟨B⟩
  exact ⟨⟨B, ⟨B.located.walk.vertex, B.located.line, B.start_mem, B.end_mem,
    perpendicular B.located, fun j _ hw => avoids S u hu B.located hStart hEnd j hw,
    other_off B.located hStart hEnd hd, B.frontier_eq⟩, rfl, rfl⟩⟩

private theorem realize (side : Fin 3 → Bool) (u : ClosedPiece D b z)
    (hu : u.val ∈ liftedCutDomain S)
    (hi : InjOn (project D b z) (Subtype.val ⁻¹' closure (chamber S u.val)))
    (B : ChamberBoundary (chamber S u.val) q T S s t side) :
    Nonempty (ChamberHexagon (chamber S u.val) q T S s t side) := by
  obtain ⟨G, hv, hl, hr⟩ := hexagon_of_six_edge_boundary _
    (liftedCutDomain_open S).connectedComponentIn (isConnected_connectedComponentIn_iff.mpr hu) B.boundary
  have hline (j : Fin 6) : (G.line j).carrier = (B.cyclic.located.line j).carrier :=
    (hl j).trans (congrArg (fun L : Fin 6 → GeodesicLine => (L j).carrier) B.line_eq)
  refine ⟨⟨B.cyclic, G, hr, hv.trans B.vertex_eq, hline, hr.symm ▸ hi, ?_, ?_⟩⟩
  · intro i
    rw [hline, ChamberFrontier.line, alternate_seam]
    exact transportLine_carrier ((B.cyclic.located.seamDeck i).val : ℍ ≃ᵢ ℍ) (S i).line
  · intro i
    rw [hline, ChamberFrontier.line, alternate_cuff, (B.cyclic.located.seam i).start_carrier]
    exact (B.cyclic.located.cuff_axis_eq i).symm

private theorem seam_length {side : Fin 3 → Bool} {Ω : Set ℍ}
    (B : ChamberHexagon Ω q T S s t side) (i : Fin 3) :
    B.hexagon.length (seamIndex i) = dist ((S i).segment 0).val ((S i).segment 1).val := by
  let L := B.cyclic.located
  rw [RightAngledHexagon.length, B.vertex_eq]
  change dist (L.walk.vertex (seamIndex i)) (L.walk.vertex (seamIndex i + 1)) = _
  rw [← L.path_end (seamIndex i)]
  change dist (L.walk.edge (seamIndex i) 0).val (L.walk.edge (seamIndex i) 1).val = _
  rw [L.seam_eq]
  exact ((L.seamDeck i).val : ℍ ≃ᵢ ℍ).dist_eq _ _

private theorem cuff_length {side : Fin 3 → Bool} {Ω : Set ℍ}
    (B : ChamberHexagon Ω q T S s t side) (i : Fin 3) :
    B.hexagon.length (cuffIndex i) =
      dist (cuffPoint (q i) (T (q i)).motion (if side i then s i + 1 else s i))
        (cuffPoint (q i) (T (q i)).motion (t i)) := by
  let L := B.cyclic.located
  rw [RightAngledHexagon.length, B.vertex_eq]
  change dist (L.walk.vertex (cuffIndex i)) (L.walk.vertex (cuffIndex i + 1)) = _
  rw [← L.path_end (cuffIndex i)]
  change dist (L.walk.edge (cuffIndex i) 0).val (L.walk.edge (cuffIndex i) 1).val = _
  rw [L.cuff_eq]
  let g : ℍ ≃ᵢ ℍ := (L.cuffDeck i).val
  change dist (g (rawPoint (T (q i)) 0 (cuffWalkParameter (s i) (t i) (side i) 0)))
    (g (rawPoint (T (q i)) 0 (cuffWalkParameter (s i) (t i) (side i) 1))) = _
  rw [g.dist_eq, rawPoint_zero_eq_cuffPoint, rawPoint_zero_eq_cuffPoint]
  simp [cuffWalkParameter]

private theorem paired_cuff_lengths {side₀ side₁ : Fin 3 → Bool} {Ω₀ Ω₁ : Set ℍ}
    (B₀ : ChamberHexagon Ω₀ q T S s t side₀) (B₁ : ChamberHexagon Ω₁ q T S s t side₁)
    (hbit : ∀ i, side₀ i = !(side₁ i)) (hst : ∀ i, s i < t i) (hts : ∀ i, t i < s i + 1) :
    ∀ i, B₀.hexagon.length (cuffIndex i) = l.val (q i).val.1 / 2 ∧
      B₁.hexagon.length (cuffIndex i) = l.val (q i).val.1 / 2 := by
  apply cuff_half_lengths_of_common_seams B₀.hexagon B₁.hexagon (fun i => l.val (q i).val.1)
    (fun i => (seam_length q T S s t B₀ i).trans (seam_length q T S s t B₁ i).symm)
  intro i
  rw [cuff_length q T S s t B₀ i, cuff_length q T S s t B₁ i, hbit i]
  let p := cuffPoint (q i) (T (q i)).motion
  have h : dist (p (s i)) (p (t i)) + dist (p (t i)) (p (s i + 1)) = l.val (q i).val.1 :=
    signed_cuff_period_split_length (q i) (T (q i)).motion (hst i).le (hts i).le
  cases side₁ i
  · change dist (p (s i + 1)) (p (t i)) + dist (p (s i)) (p (t i)) = _
    rw [dist_comm (p (s i + 1)), add_comm]
    exact h
  · change dist (p (s i)) (p (t i)) + dist (p (s i + 1)) (p (t i)) = _
    rw [dist_comm (p (s i + 1))]
    exact h

/-- Both complementary Jordan domains have actual right-angled
hexagons upstairs, with injective closed-region projection. -/
theorem actual_hexagons
    (q : Fin 3 ≃ Adjacent A b) (T : ∀ c : Adjacent A b, InwardLift hz c)
    (R : Width) (hR : R.val < A.width) (e : D.side b ≃ₜ interior pantsRegion)
    (S : Fin 3 → SeamLift A b z) (s t : Fin 3 → ℝ)
    (hst : ∀ i, s i < t i) (hts : ∀ i, t i < s i + 1)
    (hStart : ∀ i, cuffLabel hz (S i).startAxis = q i)
    (hEnd : ∀ i, cuffLabel hz (S i).endAxis = q (i + 1))
    (hs : ∀ i, boundaryAt (T (q i)) (s i) = incoming S i)
    (ht : ∀ i, boundaryAt (T (q i)) (t i) = outgoing S i)
    (he : ∀ i, IsEmbedding (projectedSegment (S i)))
    (hd : Pairwise (fun i j => Disjoint (range (projectedSegment (S i)))
      (range (projectedSegment (S j)))))
    (f : Adjacent A b ≃ Fin 3) (H : PlanarCuffRegions T R hR e f) :
    let F := cutToComplex T R hR e
    ∃ a₀ a₁ : Bool, ∃ u₀ u₁ : ClosedPiece D b z,
      u₀.val ∈ liftedCutDomain S ∧ u₁.val ∈ liftedCutDomain S ∧
      projects D b z (chamber S u₀.val) = chartChamber q T S s t f F false (!a₀) (!a₁) ∧
      projects D b z (chamber S u₁.val) = chartChamber q T S s t f F true a₀ a₁ ∧
      ∃ (G₀ : ChamberHexagon (chamber S u₀.val) q T S s t (fun i => bits false (!a₀) (!a₁) (f (q i))))
        (G₁ : ChamberHexagon (chamber S u₁.val) q T S s t (fun i => bits true a₀ a₁ (f (q i)))),
        (∀ i, G₀.hexagon.length (seamIndex i) = G₁.hexagon.length (seamIndex i)) ∧
        ∀ i, G₀.hexagon.length (cuffIndex i) = l.val (q i).val.1 / 2 ∧
          G₁.hexagon.length (cuffIndex i) = l.val (q i).val.1 / 2 := by
  have h := chamber_sixEdgeBoundary q T R hR e S s t hst hts hStart hEnd hs ht he hd f H
  unfold ChamberPair at h
  obtain ⟨a₀, a₁, ⟨u₀, hu₀, hp₀⟩, ⟨u₁, hu₁, hp₁⟩, hall⟩ := h
  obtain ⟨_, hi₀, hb₀, _⟩ := hall u₀ hu₀
  obtain ⟨_, hi₁, _, hb₁⟩ := hall u₁ hu₁
  obtain ⟨B₀⟩ := hb₀ hp₀
  obtain ⟨B₁⟩ := hb₁ hp₁
  obtain ⟨G₀⟩ := realize q T S s t _ u₀ hu₀ hi₀ B₀
  obtain ⟨G₁⟩ := realize q T S s t _ u₁ hu₁ hi₁ B₁
  exact ⟨a₀, a₁, u₀, u₁, hu₀, hu₁, hp₀, hp₁, G₀, G₁,
    fun i => (seam_length q T S s t G₀ i).trans (seam_length q T S s t G₁ i).symm,
    paired_cuff_lengths q T S s t G₀ G₁ (fun i => bits_compl true a₀ a₁ (f (q i))) hst hts⟩

end Bolza.PaperSkeleton.MetricPants.ActualHexagons
