/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.ActualSideGluingEdges
public import Bolza.PaperSkeleton.MetricPants.ActualSideGluingMotion

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ActualSideGluingAlign

open Set Topology Model Theta HyperbolicPants.Gluing
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Lines HyperbolicPolygons.Coordinates
open ThinPartFanMeasure
open MetricPants.ActualCollars MetricPants.CutCollarLift MetricPants.CutPieceCover
open MetricPants.SeamLiftData MetricPants.SeamLiftTranslate MetricPants.ProjectedSeamDisjoint
open MetricPants.ActualHexagons MetricPants.ActualHexagonsFrontier
open MetricPants.ActualHexagonsWalk MetricPants.ActualHexagonsClosure MetricPants.ActualHexagonsIncidence
open MetricPants.ActualLiftedSeamChambers MetricPants.SeamChamberOrbits
open MetricPants.LabelledSeamWalk MetricPants.AlternatingSixEdges
open MetricPants.ActualSideGluingEdges MetricPants.ActualSideGluingMotion
open ThetaFamily.Reflection ThetaFamily.ReflectionNormal ThetaFamily.DoubleAtlasGeometry
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b}
variable {q : Fin 3 ≃ Adjacent A b} {T : ∀ c : Adjacent A b, InwardLift hz c}
variable {S : Fin 3 → SeamLift A b z} {s t : Fin 3 → ℝ}
variable {side₀ side₁ : Fin 3 → Bool} {Ω₀ Ω₁ : Set ℍ}

/-- Align the lift of the same labelled seam in the two chambers. -/
def seamAlign (G₀ : ChamberHexagon Ω₀ q T S s t side₀)
    (G₁ : ChamberHexagon Ω₁ q T S s t side₁) (i : Fin 3) : PieceStabilizer D b z :=
  G₀.cyclic.located.seamDeck i * (G₁.cyclic.located.seamDeck i)⁻¹

theorem seam_path_align (G₀ : ChamberHexagon Ω₀ q T S s t side₀)
    (G₁ : ChamberHexagon Ω₁ q T S s t side₁) (i : Fin 3) (v : unitInterval) :
    ((seamAlign G₀ G₁ i).val : ℍ ≃ᵢ ℍ) (G₁.cyclic.located.walk.path (seamIndex i) v) =
      G₀.cyclic.located.walk.path (seamIndex i) v := by
  change ((seamAlign G₀ G₁ i).val : ℍ ≃ᵢ ℍ) (G₁.cyclic.located.walk.edge (seamIndex i) v).val =
    (G₀.cyclic.located.walk.edge (seamIndex i) v).val
  rw [G₀.cyclic.located.seam_eq, G₁.cyclic.located.seam_eq]
  let g₀ : ℍ ≃ᵢ ℍ := (G₀.cyclic.located.seamDeck i).val
  let g₁ : ℍ ≃ᵢ ℍ := (G₁.cyclic.located.seamDeck i).val
  change g₀ (g₁.symm (g₁ ((S i).segment v).val)) = g₀ ((S i).segment v).val
  rw [g₁.symm_apply_apply]

/-- In the coordinates of the left copy, the two global motions that
match the seam vertices differ by at most reflection in that seam. -/
theorem seam_motion_dichotomy (G₀ : ChamberHexagon Ω₀ q T S s t side₀)
    (G₁ : ChamberHexagon Ω₁ q T S s t side₁)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m (G₁.hexagon.vertex j) = G₀.hexagon.vertex j)
    (i : Fin 3) :
    let d : ℍ ≃ᵢ ℍ := (seamAlign G₀ G₁ i).val
    d * m.symm = 1 ∨ d * m.symm = reflect (G₀.hexagon.line (seamIndex i)) := by
  let d : ℍ ≃ᵢ ℍ := (seamAlign G₀ G₁ i).val
  let j := seamIndex i
  let L := G₀.hexagon.line j
  have hstart : d (G₁.hexagon.vertex j) = G₀.hexagon.vertex j := by
    rw [G₀.vertex_eq, G₁.vertex_eq]
    exact seam_path_align G₀ G₁ i 0
  have hend : d (G₁.hexagon.vertex (j + 1)) = G₀.hexagon.vertex (j + 1) := by
    rw [G₀.vertex_eq, G₁.vertex_eq, ← G₀.cyclic.located.path_end j,
      ← G₁.cyclic.located.path_end j]
    exact seam_path_align G₀ G₁ i 1
  have hfix (a : Fin 6) (ha : d (G₁.hexagon.vertex a) = G₀.hexagon.vertex a) :
      (d * m.symm) (G₀.hexagon.vertex a) = G₀.hexagon.vertex a := by
    calc
      (d * m.symm) (G₀.hexagon.vertex a) = (d * m.symm) (m (G₁.hexagon.vertex a)) :=
        congrArg (d * m.symm) (hm a).symm
      _ = d (G₁.hexagon.vertex a) := by
        rw [IsometryEquiv.mul_apply, m.symm_apply_apply]
      _ = G₀.hexagon.vertex a := ha
  have hne : G₀.hexagon.vertex j ≠ G₀.hexagon.vertex (j + 1) := by
    intro h
    have hp := G₀.hexagon.length_pos j
    change 0 < dist (G₀.hexagon.vertex j) (G₀.hexagon.vertex (j + 1)) at hp
    rw [h, dist_self] at hp
    exact (lt_irrefl _ hp)
  exact fixing_two_on_line L (d * m.symm) (G₀.hexagon.start_mem j) (G₀.hexagon.end_mem j)
    hne (hfix j hstart) (hfix (j + 1) hend)

theorem seam_motion_agrees (G₀ : ChamberHexagon Ω₀ q T S s t side₀)
    (G₁ : ChamberHexagon Ω₁ q T S s t side₁)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m (G₁.hexagon.vertex j) = G₀.hexagon.vertex j)
    (i : Fin 3) {x : ℍ} (hx : x ∈ G₁.hexagon.side (seamIndex i)) :
    m x = ((seamAlign G₀ G₁ i).val : ℍ ≃ᵢ ℍ) x := by
  let d : ℍ ≃ᵢ ℍ := (seamAlign G₀ G₁ i).val
  have hline : m x ∈ (G₀.hexagon.line (seamIndex i)).carrier :=
    G₀.hexagon.side_subset_line _ ((mem_side_transport G₁.hexagon G₀.hexagon m hm _ x).mpr hx)
  have he : (d * m.symm) (m x) = d x := by
    rw [IsometryEquiv.mul_apply, m.symm_apply_apply]
  rcases seam_motion_dichotomy G₀ G₁ m hm i with h | h
  · change d * m.symm = 1 at h
    rw [h] at he
    exact he
  · change d * m.symm = reflect (G₀.hexagon.line (seamIndex i)) at h
    rw [h, reflect_fixed _ hline] at he
    exact he

theorem chamber_strict_iff (w : ClosedPiece D b z) (hw : w.val ∈ liftedCutDomain S)
    {side : Fin 3 → Bool} (G : ChamberHexagon (chamber S w.val) q T S s t side)
    (hStart : ∀ i, cuffLabel hz (S i).startAxis = q i)
    (hEnd : ∀ i, cuffLabel hz (S i).endAxis = q (i + 1))
    {x : ℍ} : x ∈ chamber S w.val ↔ x ∈ strictOff G.hexagon ∅ := by
  constructor
  · intro hx j _
    have hxR : x ∈ HyperbolicPolygons.Area.region G.hexagon := by
      rw [G.region_eq]
      exact subset_closure hx
    have hle : form (coord x) (G.hexagon.line j).outward ≤ 0 := mem_iInter.mp hxR j
    apply lt_of_le_of_ne hle
    intro he
    have hline : x ∈ (G.hexagon.line j).carrier := he
    rw [G.line_eq j] at hline
    exact avoids S w hw G.cyclic.located hStart hEnd j hx hline
  · intro hx
    by_contra hn
    have hR := mem_region_of_strictOff G.hexagon ∅ hx (by simp)
    have hfront : x ∈ frontier (chamber S w.val) :=
      ⟨G.region_eq ▸ hR, fun hi => hn (interior_subset hi)⟩
    rw [G.cyclic.frontier_eq] at hfront
    obtain ⟨j, hj⟩ := mem_iUnion.mp hfront
    have hside : x ∈ G.hexagon.side j := by
      change x ∈ spoke (G.hexagon.vertex j) (G.hexagon.vertex (j + 1))
      rw [G.vertex_eq, spoke_eq_range]
      exact hj
    exact not_mem_side_of_strict G.hexagon (hx j (notMem_empty _)) hside

/-- The aligned second chamber lies across the seam from the first.
The positive alternative would identify the two open projections. -/
theorem seam_motion_reflected
    (w₀ w₁ : ClosedPiece D b z) (hw₀ : w₀.val ∈ liftedCutDomain S)
    (hw₁ : w₁.val ∈ liftedCutDomain S)
    (G₀ : ChamberHexagon (chamber S w₀.val) q T S s t side₀)
    (G₁ : ChamberHexagon (chamber S w₁.val) q T S s t side₁)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m (G₁.hexagon.vertex j) = G₀.hexagon.vertex j)
    (hStart : ∀ i, cuffLabel hz (S i).startAxis = q i)
    (hEnd : ∀ i, cuffLabel hz (S i).endAxis = q (i + 1))
    (hdis : Disjoint (projects D b z (chamber S w₀.val)) (projects D b z (chamber S w₁.val)))
    (i : Fin 3) :
    ((seamAlign G₀ G₁ i).val : ℍ ≃ᵢ ℍ) = reflect (G₀.hexagon.line (seamIndex i)) * m := by
  let k := seamAlign G₀ G₁ i
  let d : ℍ ≃ᵢ ℍ := k.val
  rcases seam_motion_dichotomy G₀ G₁ m hm i with h | h
  · change d * m.symm = 1 at h
    have hl : m w₁.val ∈ chamber S w₀.val := by
      apply (chamber_strict_iff w₀ hw₀ G₀ hStart hEnd).mpr
      intro j hj
      rw [score_transport G₁.hexagon G₀.hexagon m hm]
      exact ((chamber_strict_iff w₁ hw₁ G₁ hStart hEnd).mp (mem_connectedComponentIn hw₁)) j hj
    have he : d w₁.val = m w₁.val := by
      have ha := congrArg (fun g : ℍ ≃ᵢ ℍ => g (m w₁.val)) h
      rw [IsometryEquiv.mul_apply, m.symm_apply_apply] at ha
      exact ha
    have hleft : project D b z w₁ ∈ projects D b z (chamber S w₀.val) := by
      refine ⟨moveClosed X.val _ k w₁, ?_, cutProject_moveClosed X.val _ k w₁⟩
      change d w₁.val ∈ chamber S w₀.val
      rwa [he]
    exact (disjoint_left.mp hdis hleft ⟨w₁, mem_connectedComponentIn hw₁, rfl⟩).elim
  · change d * m.symm = _ at h
    have hh := congrArg (fun g : ℍ ≃ᵢ ℍ => g * m) h
    change (d * m⁻¹) * m = reflect (G₀.hexagon.line (seamIndex i)) * m at hh
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using hh

end Bolza.PaperSkeleton.MetricPants.ActualSideGluingAlign
