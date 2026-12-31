/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasPieceWindow

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleAtlasInterior

open scoped UpperHalfPlane
open Set Metric
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Coordinates
open HyperbolicPants.Gluing
open ThetaFamily.DoubleAtlasGeometry ThetaFamily.DoubleAtlasBall ThetaFamily.CuffCircle
open ThetaFamily.DoubleAtlasPieceWindow

private def model (H : RightAngledHexagon) (b : Bool) (p : Piece H) {r : ℝ}
    (hr : ball p.val r ⊆ strictOff H ∅) :
    ball ((pieceOrientation b) p.val) r → Pants H :=
  fun z => pieceInclusion H b
    ⟨(pieceOrientation b).symm z.val,
      mem_region_of_strictOff H ∅ (hr (show dist ((pieceOrientation b).symm z.val) p.val < r from
        calc
          _ = dist z.val ((pieceOrientation b) p.val) := by
            rw [← (pieceOrientation b).dist_eq, IsometryEquiv.apply_symm_apply]
          _ < r := z.property)) (by simp)⟩

/-- Interior charts, with their actual local pants metric and the chosen
orientation on the two pieces. -/
theorem interior_ball_chart (H : RightAngledHexagon) (b : Bool) (p : Piece H)
    (hp : p.val ∈ strictOff H ∅) :
    ∃ r > 0, ∃ e : ball (pieceInclusion H b p) r ≃ᵢ ball ((pieceOrientation b) p.val) r,
      (∀ q : Piece H, ∀ hq : pieceInclusion H b q ∈ ball (pieceInclusion H b p) r,
        (e ⟨pieceInclusion H b q, hq⟩).val = (pieceOrientation b) q.val) ∧
      ∀ x ∈ ball (pieceInclusion H b p) r, ∀ i, x ∉ range (cuffParam H i) := by
  have hseams : p ∉ seamSet H := by
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    exact not_mem_side_of_strict H (hp (seamIndex j) (notMem_empty _)) hj
  obtain ⟨s, hs, hsingle⟩ := piece_ball_single H b p hseams
  obtain ⟨u, hu, hstrict⟩ := Metric.isOpen_iff.mp (strictOff_open H ∅) _ hp
  let r := min s u
  have hr : 0 < r := lt_min hs hu
  have hsingle' : ball (pieceInclusion H b p) r ⊆ range (pieceInclusion H b) :=
    (ball_subset_ball (min_le_left _ _)).trans hsingle
  have hstrict' : ball p.val r ⊆ strictOff H ∅ :=
    (ball_subset_ball (min_le_right _ _)).trans hstrict
  let f := model H b p hstrict'
  have hf : Isometry f := Isometry.of_dist_eq fun x y => by
    unfold f model
    rw [(pieceInclusion_isometry H b).dist_eq]
    exact (pieceOrientation b).symm.dist_eq x.val y.val
  have hf_apply (q : Piece H) (hq : (pieceOrientation b) q.val ∈
      ball ((pieceOrientation b) p.val) r) :
      f ⟨(pieceOrientation b) q.val, hq⟩ = pieceInclusion H b q := by
    apply congrArg (pieceInclusion H b)
    apply Subtype.ext
    exact (pieceOrientation b).symm_apply_apply q.val
  have hrange : range f = ball (pieceInclusion H b p) r := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      change dist (f z) (pieceInclusion H b p) < r
      let z₀ : ball ((pieceOrientation b) p.val) r := ⟨_, mem_ball_self hr⟩
      rw [← hf_apply p z₀.property, hf.dist_eq]
      exact z.property
    · intro hx
      obtain ⟨q, e⟩ := hsingle' hx
      have hq : (pieceOrientation b) q.val ∈ ball ((pieceOrientation b) p.val) r := by
        change dist ((pieceOrientation b) q.val) ((pieceOrientation b) p.val) < r
        rw [(pieceOrientation b).dist_eq, ← pieceInclusion_dist H b q p, e]
        exact hx
      exact ⟨⟨_, hq⟩, (hf_apply q hq).trans e⟩
  let e := ballIsometry f hf hrange
  refine ⟨r, hr, e.symm, ?_, ?_⟩
  · intro q hq
    have hq' : (pieceOrientation b) q.val ∈ ball ((pieceOrientation b) p.val) r := by
      change dist ((pieceOrientation b) q.val) ((pieceOrientation b) p.val) < r
      rw [(pieceOrientation b).dist_eq, ← pieceInclusion_dist H b q p]
      exact hq
    have he : e ⟨(pieceOrientation b) q.val, hq'⟩ = ⟨pieceInclusion H b q, hq⟩ :=
      Subtype.ext (hf_apply q hq')
    rw [← he, e.symm_apply_apply]
  · intro x hx i
    obtain ⟨q, rfl⟩ := hsingle' hx
    have hq : q.val ∈ ball p.val r := by
      change dist q.val p.val < r
      rw [← pieceInclusion_dist H b q p]
      exact hx
    have h := no_cuff_of_strict H q (fun j => hstrict' hq (cuffIndex j) (notMem_empty _)) i
    cases b
    · exact h.1
    · exact h.2

end Bolza.ThetaFamily.DoubleAtlasInterior
