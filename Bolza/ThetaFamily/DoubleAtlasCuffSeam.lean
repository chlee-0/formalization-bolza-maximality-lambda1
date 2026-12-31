/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasSeamWindow
public import Bolza.ThetaFamily.DoubleAtlasCuffDistance

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleAtlasCuffSeam

open scoped UpperHalfPlane
open Set Metric
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Lines
open HyperbolicPants.Gluing
open ThetaFamily.Reflection
open ThetaFamily.DoubleAtlasGeometry ThetaFamily.DoubleAtlasSeamWindow
open ThetaFamily.DoubleAtlasCuffDistance

/-- At a seam foot, the same unfolding as at an interior seam point
takes a pants ball onto a closed half of the corresponding open disk.
The cuff is the diameter on its supporting line. -/
theorem seam_cuff_half_ball (H : RightAngledHexagon) (i j : Fin 3) (v : Piece H)
    (hv : v.val ∈ (H.line (seamIndex i)).carrier)
    (hvc : v.val ∈ (H.line (cuffIndex j)).carrier)
    (hperp : (H.line (cuffIndex j)).Perpendicular (H.line (seamIndex i)))
    (hstrict : v.val ∈ strictOff H {seamIndex i, cuffIndex j}) :
    ∃ r > 0, ∃ e : ball (left H v) r ≃ᵢ ↥(ball v.val r ∩ (H.line (cuffIndex j)).halfPlane),
      (∀ q : Piece H, ∀ hq : left H q ∈ ball (left H v) r, (e ⟨left H q, hq⟩).val = q.val) ∧
      ∀ q : Piece H, ∀ hq : right H q ∈ ball (left H v) r,
        (e ⟨right H q, hq⟩).val = reflect (H.line (seamIndex i)) q.val := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp (strictOff_open H _) _ hstrict
  let r := R / 3
  have hr : 0 < r := div_pos hR (by norm_num)
  have h₃ : ball v.val (3*r) ⊆ strictOff H {seamIndex i, cuffIndex j} := by
    rw [show 3*r = R by dsimp [r]; ring]
    exact hball
  have hs : ball v.val r ⊆ strictOff H {seamIndex i, cuffIndex j} :=
    (ball_subset_ball (by dsimp [r]; linarith)).trans hball
  let D : SeamWindow H i v r :=
    { dom := ball v.val r ∩ (H.line (cuffIndex j)).halfPlane
      near := inter_subset_left
      left_mem := fun q hq => ⟨hq, mem_iInter.mp q.property (cuffIndex j)⟩
      reflect_mem := fun _ hz => ⟨reflect_mem_ball _ hv hz.1, reflect_perp_halfPlane _ _ hperp hz.2⟩
      region_mem := fun _ hz h => mem_region_of_strictOff H {seamIndex i, cuffIndex j} (hs hz.1) (by
        intro k hk
        rcases mem_insert_iff.mp hk with he | he
        · rw [he]
          exact h
        · rw [mem_singleton_iff.mp he]
          exact hz.2) }
  have hd := seam_cross_dist_at_cuff H i j v hv hperp h₃
  obtain ⟨e, h₁, h₂⟩ := seam_window_chart D hr hv hd
  exact ⟨r, hr, e, h₁, h₂⟩

end Bolza.ThetaFamily.DoubleAtlasCuffSeam
