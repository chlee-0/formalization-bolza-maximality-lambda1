/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Descent
public import Bolza.ThetaFamily.DoubleAtlasBall
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.NextStep.PantsAssembly

open scoped NNReal
open Set HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open ThetaFamily.DoubleAtlasBall (pieceInclusion pieceInclusion_isometry)
open ThetaFamily.Double (incl)
open Descent (CuffCompatible descend descend_incl)

variable {H : RightAngledHexagon}

/-!
Glue the two scalar hexagon trials along the three internal seams.
The twist condition on the outer cuffs is only used at the final descent.
-/

private theorem representative (x : Pants H) :
    ∃ (c : Bool) (p : Piece H), pieceInclusion H c p = x := by
  have hx : x ∈ range (left H) ∪ range (right H) := by
    rw [range_left_union_right]
    exact mem_univ _
  rcases hx with ⟨p, hp⟩ | ⟨p, hp⟩
  · exact ⟨false, p, hp⟩
  · exact ⟨true, p, hp⟩

/-- Exact agreement on the seams gives a common value on every quotient fiber. -/
theorem value_exists (F : Bool → Piece H → ℝ)
    (hseam : ∀ p ∈ seamSet H, F false p = F true p) (x : Pants H) :
    ∃ a : ℝ, ∀ (c : Bool) (p : Piece H), pieceInclusion H c p = x → a = F c p := by
  obtain ⟨b, q, rfl⟩ := representative x
  refine ⟨F b q, ?_⟩
  intro c p he
  cases b <;> cases c
  · exact congrArg (F false) ((left_isometry H).injective he.symm)
  · obtain ⟨hq, hs⟩ := (left_eq_right_iff H q p).mp he.symm
    exact (hseam q hs).trans (congrArg (F true) hq)
  · obtain ⟨hp, hs⟩ := (left_eq_right_iff H p q).mp he
    exact ((hseam p hs).trans (congrArg (F true) hp)).symm
  · exact congrArg (F true) ((right_isometry H).injective he.symm)

variable (F : Bool → Piece H → ℝ) (hseam : ∀ p ∈ seamSet H, F false p = F true p)

/-- A common value on every fiber of the two hexagon inclusions. -/
def assemble (x : Pants H) : ℝ := Classical.choose (value_exists F hseam x)

theorem assemble_piece (c : Bool) (p : Piece H) :
    assemble F hseam (pieceInclusion H c p) = F c p :=
  Classical.choose_spec (value_exists F hseam (pieceInclusion H c p)) c p rfl

theorem assemble_unique (f : Pants H → ℝ)
    (hf : ∀ (c : Bool) (p : Piece H), f (pieceInclusion H c p) = F c p) :
    f = assemble F hseam := by
  funext x
  obtain ⟨c, p, rfl⟩ := representative x
  exact (hf c p).trans (assemble_piece F hseam c p).symm

/-- An attained seam crossing pays exactly the sum of the two leg lengths. -/
private theorem across (G : Bool → Piece H → ℝ)
    (hs : ∀ p ∈ seamSet H, G false p = G true p)
    {K : ℝ≥0} (hG : ∀ c, LipschitzWith K (G c)) (p q : Piece H) :
    dist (G false p) (G true q) ≤ (K : ℝ) * dist (left H p) (right H q) := by
  obtain ⟨z, hz⟩ := dist_across H p q
  calc
    dist (G false p) (G true q) ≤
        dist (G false p) (G false z.val) + dist (G false z.val) (G true q) :=
      dist_triangle _ _ _
    _ = dist (G false p) (G false z.val) + dist (G true q) (G true z.val) := by
      rw [hs z.val z.property, dist_comm (G true z.val) (G true q)]
    _ ≤ (K : ℝ) * dist p z.val + (K : ℝ) * dist q z.val :=
      add_le_add ((hG false).dist_le_mul p z.val) ((hG true).dist_le_mul q z.val)
    _ = (K : ℝ) * dist (left H p) (right H q) := by rw [hz, mul_add]

/-- Any common Lipschitz constant on the hexagons works on the whole pants. -/
theorem assemble_lipschitz {K : ℝ≥0} (hF : ∀ c, LipschitzWith K (F c)) :
    LipschitzWith K (assemble F hseam) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  obtain ⟨b, p, rfl⟩ := representative x
  obtain ⟨c, q, rfl⟩ := representative y
  simp only [assemble_piece]
  cases b <;> cases c
  · rw [(pieceInclusion_isometry H false).dist_eq p q]
    exact (hF false).dist_le_mul p q
  · exact across F hseam hF p q
  · rw [dist_comm (F true p), dist_comm (pieceInclusion H true p)]
    exact across F hseam hF q p
  · rw [(pieceInclusion_isometry H true).dist_eq p q]
    exact (hF true).dist_le_mul p q

theorem assemble_lipschitz_iff {K : ℝ≥0} :
    LipschitzWith K (assemble F hseam) ↔ ∀ c, LipschitzWith K (F c) := by
  refine ⟨?_, assemble_lipschitz F hseam⟩
  intro h c
  apply LipschitzWith.of_dist_le_mul
  intro p q
  have hd := h.dist_le_mul (pieceInclusion H c p) (pieceInclusion H c q)
  simp only [assemble_piece, (pieceInclusion_isometry H c).dist_eq p q] at hd
  exact hd

theorem exists_assemble_lipschitz (hF : ∀ c, ∃ K, LipschitzWith K (F c)) :
    ∃ K, LipschitzWith K (assemble F hseam) := by
  obtain ⟨L, hL⟩ := hF false
  obtain ⟨R, hR⟩ := hF true
  refine ⟨max L R, assemble_lipschitz F hseam ?_⟩
  intro c
  cases c
  · exact hL.weaken (le_max_left _ _)
  · exact hR.weaken (le_max_right _ _)

/-- After verifying the cuff folds separately, both copies recover each trial. -/
theorem descend_assemble_piece {t : Fin 3 → ℝ}
    (hc : CuffCompatible t (assemble F hseam)) (b c : Bool) (p : Piece H) :
    descend (assemble F hseam) hc (incl H t b (pieceInclusion H c p)) = F c p :=
  (descend_incl (assemble F hseam) hc b (pieceInclusion H c p)).trans
    (assemble_piece F hseam c p)

#print axioms assemble_piece
#print axioms assemble_unique
#print axioms assemble_lipschitz
#print axioms assemble_lipschitz_iff
#print axioms exists_assemble_lipschitz
#print axioms descend_assemble_piece

end Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.NextStep.PantsAssembly

end
