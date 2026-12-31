/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.Reference
import Bolza.PaperSkeleton.IntegratedChart.LengthLipschitz
import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.NextStep.KleinContraction

/-! Transfer scalar piece estimates through the reference hexagons and
their isometric pants fold. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.ReferenceLipschitz

open Set
open scoped NNReal UpperHalfPlane
open PaperSkeleton.Theta (Triple)
open KYFiniteReplay.Basic (Trial)
open LengthMap (bolza closedSq param sq_compact sq_convex lip_of_contDiffAt)
open HyperbolicPants.Gluing (Pants Piece)
open ReferenceOverlap (onHex onHex_square)
open SquareValue (atSquare value)
open SurfaceTheta.DoubleTrial.KleinDensity (lift project lift_project project_lift)
open SurfaceTheta.DoubleTrial.NextStep

open Classical in
private def kleinValue (u : Triple) (z : Trial) (b : Bool) (p : ℝ × ℝ) : ℝ :=
  if hp : p ∈ bolza.frame.hexagon then
    onHex u z b ⟨lift p (bolza.d_pos hp), (bolza.mem_region _).mpr
      (by rwa [project_lift])⟩
  else 0

private theorem project_mem (p : Piece bolza.native) : project p.val ∈ bolza.frame.hexagon :=
  (bolza.mem_region _).mp p.property

private theorem kleinValue_project (u : Triple) (z : Trial) (b : Bool)
    (p : Piece bolza.native) :
    kleinValue u z b (project p.val) = onHex u z b p := by
  rw [kleinValue, dite_eq_left (project_mem p)]
  congr 1
  exact Subtype.ext (lift_project p.val)

private theorem kleinValue_Z (u : Triple) (z : Trial) (b : Bool) (s : Option (Fin 3))
    {x : ℝ × ℝ} (hx : x ∈ closedSq) : kleinValue u z b (bolza.Z s x) = value u z b s x := by
  rw [← bolza.map_param s ⟨x, hx⟩, ← bolza.project_pointOf (param s ⟨x, hx⟩),
    kleinValue_project, onHex_square]
  cases s <;> rfl

/-- A smooth square value has a Lipschitz bound in the projected trapezoid
coordinates. The inverse estimate uses the full closed trapezoid. -/
theorem trap_bound (u : Triple) (z : Trial) (b : Bool) (i : Fin 3)
    (hsmooth : ∀ x ∈ closedSq, ContDiffAt ℝ 1 (value u z b (some i)) x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ closedSq, ∀ y ∈ closedSq,
      dist (value u z b (some i) x) (value u z b (some i) y) ≤
        C * dist (bolza.Z (some i) x) (bolza.Z (some i) y) := by
  obtain ⟨C, hC, hValue⟩ := lip_of_contDiffAt sq_compact sq_convex hsmooth
  obtain ⟨D, hD, hInv⟩ := bolza.trap_inv i
  refine ⟨C * D, mul_nonneg hC hD, fun x hx y hy => ?_⟩
  simpa only [dist_eq_norm, mul_assoc] using
    (hValue x hx y hy).trans (mul_le_mul_of_nonneg_left (hInv x hx y hy) hC)

/-- Any scalar Lipschitz estimates in the four projected pieces give a
Lipschitz representative of the exact trial on the native pants. -/
theorem exists_reference_lipschitz_of_pieces (u : Triple) (z : Trial)
    (hpiece : ∀ (b : Bool) (s : Option (Fin 3)), ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ closedSq, ∀ y ∈ closedSq, dist (value u z b s x) (value u z b s y) ≤
        C * dist (bolza.Z s x) (bolza.Z s y)) :
    ∃ (f : Pants bolza.native → ℝ) (C : ℝ≥0), Pullback.Reference u z f ∧ LipschitzWith C f := by
  have hex (b : Bool) : ∃ K : ℝ≥0, LipschitzWith K (onHex u z b) := by
    choose C hC hbound using hpiece b
    let K : ℝ≥0 := ⟨∑ s, C s, Finset.sum_nonneg fun s _ => hC s⟩
    have hle (s : Option (Fin 3)) : C s ≤ (K : ℝ) :=
      Finset.single_le_sum (f := C) (fun s _ => hC s) (Finset.mem_univ s)
    have hclosed (s : Option (Fin 3)) : IsClosed (bolza.Z s '' closedSq) :=
      (sq_compact.image (bolza.Z_contDiff s).continuous).isClosed
    have hconvex : Convex ℝ (⋃ s, bolza.Z s '' closedSq) := by
      rw [← bolza.hexagon_iUnion]
      exact bolza.hexagon_convex
    have hlip (s : Option (Fin 3)) :
        LipschitzOnWith K (kleinValue u z b) (bolza.Z s '' closedSq) := by
      refine LipschitzOnWith.of_dist_le_mul ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [kleinValue_Z u z b s hx, kleinValue_Z u z b s hy]
      exact (hbound s x hx y hy).trans (mul_le_mul_of_nonneg_right (hle s) dist_nonneg)
    have h := ClosedCoverLipschitz.finite_cover _ hclosed hconvex hlip
    rw [← bolza.hexagon_iUnion] at h
    refine ⟨K, LipschitzWith.of_dist_le_mul fun p q => ?_⟩
    have hdist := h.dist_le_mul _ (project_mem p) _ (project_mem q)
    rw [kleinValue_project, kleinValue_project] at hdist
    have hpq : dist (project p.val) (project q.val) ≤ dist p q := by
      rw [Subtype.dist_eq]
      simpa only [NNReal.coe_one, one_mul] using
        KleinContraction.project_lipschitz.dist_le_mul p.val q.val
    exact hdist.trans (mul_le_mul_of_nonneg_left hpq K.2)
  obtain ⟨C, hLip⟩ := PantsAssembly.exists_assemble_lipschitz (onHex u z)
    (Reference.onHex_seam u z) hex
  refine ⟨_, C, fun b x => ?_, hLip⟩
  rw [PantsAssembly.assemble_piece, onHex_square]

end Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.ReferenceLipschitz

#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.ReferenceLipschitz.trap_bound
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.ReferenceLipschitz.exists_reference_lipschitz_of_pieces
