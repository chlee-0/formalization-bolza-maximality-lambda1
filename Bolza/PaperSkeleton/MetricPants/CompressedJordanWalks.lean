/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.LabelledSeamWalk
public import Bolza.PaperSkeleton.MetricPants.SixEdgeJordan
public import Bolza.PaperSkeleton.MetricPants.PlanarCoreCompression
public import Bolza.PaperSkeleton.MetricPants.CommonSeamBands
public import Bolza.PaperSkeleton.MetricPants.SeamCutEdges

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.CompressedJordanWalks

open Set Topology Model Theta TauCeti
open MetricPants.ActualCollars MetricPants.EndComparison MetricPants.CutArcLift
open MetricPants.CutCollarLift MetricPants.CutClosedCollar MetricPants.ClosedCollarWidth
open MetricPants.SeamLiftData MetricPants.ProjectedSeamDisjoint MetricPants.SeamCutEdges
open MetricPants.CommonSeamBands MetricPants.PlanarCoreCompression MetricPants.SixEdgeJordan
open MetricPants.LabelledSeamWalk MetricPants.SignedCuffWalkArc MetricPants.SignedCuffPeriodCut
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b}

def cutToComplex (T : ∀ c : Adjacent A b, InwardLift hz c)
    (R : Width) (hR : R.val < A.width) (e : D.side b ≃ₜ interior pantsRegion)
    (x : Cut A b z) : ℂ :=
  Complex.equivRealProdCLM.symm (planarCompression T R hR e x).val

def jordanWalkTrace (q : Fin 3 ≃ Adjacent A b) (T : ∀ c : Adjacent A b, InwardLift hz c)
    (R : Width) (hR : R.val < A.width) (e : D.side b ≃ₜ interior pantsRegion)
    (S : Fin 3 → SeamLift A b z) (s t : Fin 3 → ℝ) (side : Fin 3 → Bool) : Set ℂ :=
  ⋃ j, range (cutToComplex T R hR e ∘ walkEdge q T S s t side j)

theorem isJordanCurve_jordanWalkTrace
    (q : Fin 3 ≃ Adjacent A b) (T : ∀ c : Adjacent A b, InwardLift hz c)
    (R : Width) (hR : R.val < A.width) (e : D.side b ≃ₜ interior pantsRegion)
    (S : Fin 3 → SeamLift A b z) (s t : Fin 3 → ℝ) (side : Fin 3 → Bool)
    (hst : ∀ i, s i < t i) (hts : ∀ i, t i < s i + 1)
    (hStart : ∀ i, cuffLabel hz (S i).startAxis = q i)
    (hEnd : ∀ i, cuffLabel hz (S i).endAxis = q (i + 1))
    (hs : ∀ i, boundaryAt (T (q i)) (s i) = incoming S i)
    (ht : ∀ i, boundaryAt (T (q i)) (t i) = outgoing S i)
    (he : ∀ i, IsEmbedding (projectedSegment (S i)))
    (hd : Pairwise (fun i j => Disjoint (range (projectedSegment (S i)))
      (range (projectedSegment (S j))))) :
    IsJordanCurve (jordanWalkTrace q T R hR e S s t side) := by
  let F := cutToComplex T R hR e
  have hF : Continuous F := Complex.equivRealProdCLM.symm.continuous.comp
    (continuous_subtypeVal.comp (planarCompression T R hR e).continuous)
  have hFi : Function.Injective F := by
    intro x y h
    have hval : (planarCompression T R hR e x).val = (planarCompression T R hR e y).val :=
      Complex.equivRealProdCLM.symm.injective h
    exact (planarCompression T R hR e).injective (Subtype.ext hval)
  refine isJordanCurve_of_six_edges (F ∘ walkVertex S)
    (fun j => F ∘ walkEdge q T S s t side j)
    (fun j => congrArg F (walkEdge_start q S T s t side hs j))
    (fun j => congrArg F (walkEdge_end q S T s t side ht j))
    (hFi.comp (walkVertex_injective q S hStart hEnd hd))
    (fun j => hFi.comp (walkEdge_injective q S T s t side hst hts he j))
    (fun j => hF.comp (walkEdge_continuous q S T s t side he j)) ?_
  intro i j u v hij h
  exact walkEdge_cross q S T s t side hst hts hStart hEnd hs ht hd hij (hFi h)

/-- At one exact common width, each choice of one of the two arcs at
each signed cuff gives the corresponding six-edge planar Jordan
walk. The two open arcs at each cuff partition that cuff minus its
two feet. The complementary choices are available with the same
width, feet, and seam parametrizations. -/
theorem exists_compressed_jordan_walks
    (q : Fin 3 ≃ Adjacent A b) (T : ∀ c : Adjacent A b, InwardLift hz c)
    (e : D.side b ≃ₜ interior pantsRegion) (S : Fin 3 → SeamLift A b z)
    (he : ∀ i, IsEmbedding (projectedSegment (S i)))
    (hd : Pairwise (fun i j => Disjoint (range (projectedSegment (S i)))
      (range (projectedSegment (S j)))))
    (hStart : ∀ i, cuffLabel hz (S i).startAxis = q i)
    (hEnd : ∀ i, cuffLabel hz (S i).endAxis = q (i + 1)) :
    ∃ (R : Width) (hR : R.val < A.width) (s t : Fin 3 → ℝ),
      (∀ i, s i < t i ∧ t i < s i + 1 ∧
        boundaryAt (T (q i)) (s i) = incoming S i ∧ boundaryAt (T (q i)) (t i) = outgoing S i) ∧
      (∀ i, signedBoundary hz (q i) \ {incoming S i, outgoing S i} =
        cuffWalkArc (T (q i)) (s i) (t i) false '' Ioo (0 : unitInterval) 1 ∪
          cuffWalkArc (T (q i)) (s i) (t i) true '' Ioo (0 : unitInterval) 1) ∧
      (∀ i, Disjoint (cuffWalkArc (T (q i)) (s i) (t i) false '' Ioo (0 : unitInterval) 1)
        (cuffWalkArc (T (q i)) (s i) (t i) true '' Ioo (0 : unitInterval) 1)) ∧
      (∀ (i : Fin 3) (c : Adjacent A b) (u : Icc (0 : ℝ) R.val × UnitAddCircle),
        closedCollar (T c) hR u ∈ range (projectedSegment (S i)) ↔
          (c = q i ∧ collarFoot (T c) R hR u.2 = projectedSegment (S i) 0) ∨
          (c = q (i + 1) ∧ collarFoot (T c) R hR u.2 = projectedSegment (S i) 1)) ∧
      ∀ side : Fin 3 → Bool, IsJordanCurve (jordanWalkTrace q T R hR e S s t side) := by
  obtain ⟨R, hR, hbands⟩ := exists_common_exact_seam_bands q T S he hStart hEnd
  have hfeet (i : Fin 3) := successive_seams_split_cuff (S (i - 1)) (S i) (T (q i))
    (by rw [hEnd (i - 1), sub_add_cancel]) (hStart i) (hd (prev_ne i))
  choose s t hst hts hs ht hu using hfeet
  refine ⟨R, hR, s, t, fun i => ⟨hst i, hts i, hs i, ht i⟩,
    ?_, fun i => cuffWalkArc_open_disjoint (T (q i)) (hst i) (hts i), hbands, ?_⟩
  · intro i
    rw [cuffWalkArc_open_positive (T (q i)) (hst i), cuffWalkArc_open_negative (T (q i)) (hts i)]
    exact hu i
  · intro side
    exact isJordanCurve_jordanWalkTrace q T R hR e S s t side hst hts hStart hEnd hs ht he hd

end Bolza.PaperSkeleton.MetricPants.CompressedJordanWalks
