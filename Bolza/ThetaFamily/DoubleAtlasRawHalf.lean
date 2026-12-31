/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasCuffMetric
public import Bolza.ThetaFamily.DoubleAtlasPieceCoordinates

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleAtlasRawHalf

open scoped UpperHalfPlane
open Set Metric
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Lines
open HyperbolicPants.Gluing
open ThetaFamily.CuffCircle ThetaFamily.DoubleAtlasBall
open ThetaFamily.DoubleAtlasCuffMetric ThetaFamily.DoubleAtlasMarkedHalf
open ThetaFamily.DoubleAtlasPieceCoordinates

/-- A normalized pants chart with a signed arclength formula on some open
interval about its center. -/
structure RawHalf (H : RightAngledHexagon) (j : Fin 3) (G : ℝ → ℍ) (s : ℝ) where
  radius : ℝ
  radius_pos : 0 < radius
  chart : ball (cuffParam H j s) radius ≃ᵢ
    ↥(ball (G s) radius ∩ (H.line (cuffIndex j)).halfPlane)
  local_trace : ∃ η > 0, ∀ a : ℝ, |a-s| < η →
    ∀ h : cuffParam H j a ∈ ball (cuffParam H j s) radius,
      (chart ⟨cuffParam H j a, h⟩).val = G a

variable {H : RightAngledHexagon} {j : Fin 3} {G : ℝ → ℍ} {s : ℝ}

/-- The signed-arclength chart retains the orientation on the two
hexagon pieces in its source. -/
def RawPieces (D : RawHalf H j G s) : Prop :=
  PieceCoordinates H (ball (cuffParam H j s) D.radius) (fun x => (D.chart x).val)

def MarkedPieces {r : ℝ} (D : MarkedHalf H j G s r) : Prop :=
  PieceCoordinates H (ball (cuffParam H j s) r) (fun x => (D.chart x).val)

private theorem chart_center (D : RawHalf H j G s) :
    (D.chart ⟨cuffParam H j s, mem_ball_self D.radius_pos⟩).val = G s := by
  obtain ⟨η, hη, ht⟩ := D.local_trace
  exact ht s (by simpa only [sub_self, abs_zero] using hη) (mem_ball_self D.radius_pos)

private theorem outer_distance (D : RawHalf H j G s) (p : ball (cuffParam H j s) D.radius) :
    dist (D.chart p).val (G s) = dist p.val (cuffParam H j s) := by
  have hd := D.chart.dist_eq p ⟨cuffParam H j s, mem_ball_self D.radius_pos⟩
  change dist (D.chart p).val (D.chart ⟨cuffParam H j s, mem_ball_self D.radius_pos⟩).val =
    dist p.val (cuffParam H j s) at hd
  rwa [chart_center D] at hd

private def smallMap (D : RawHalf H j G s) {r : ℝ} (hr : r ≤ D.radius)
    (p : ball (cuffParam H j s) r) : ℍ :=
  (D.chart ⟨p.val, ball_subset_ball hr p.property⟩).val

private theorem smallMap_isometry (D : RawHalf H j G s) {r : ℝ} (hr : r ≤ D.radius) :
    Isometry (smallMap D hr) := by
  apply Isometry.of_dist_eq
  intro x y
  exact D.chart.dist_eq ⟨x.val, ball_subset_ball hr x.property⟩ ⟨y.val, ball_subset_ball hr y.property⟩

private theorem smallMap_range (D : RawHalf H j G s) {r : ℝ} (hr : r ≤ D.radius) :
    range (smallMap D hr) = ball (G s) r ∩ (H.line (cuffIndex j)).halfPlane := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    let q : ball (cuffParam H j s) D.radius := ⟨p.val, ball_subset_ball hr p.property⟩
    refine ⟨?_, (D.chart q).property.2⟩
    change dist (D.chart q).val (G s) < r
    rw [outer_distance D q]
    exact p.property
  · intro hz
    let y : ↥(ball (G s) D.radius ∩ (H.line (cuffIndex j)).halfPlane) :=
      ⟨z, ball_subset_ball hr hz.1, hz.2⟩
    let q := D.chart.symm y
    have hq : D.chart q = y := D.chart.apply_symm_apply y
    have hp : q.val ∈ ball (cuffParam H j s) r := by
      change dist q.val (cuffParam H j s) < r
      rw [← outer_distance D q, hq]
      exact hz.1
    exact ⟨⟨q.val, hp⟩, congrArg Subtype.val hq⟩

/-- Any sufficiently small radius retains the marked cuff trace and avoids
the other cuffs. This lets the two pants charts use one common radius. -/
theorem rawHalf_marked_pieces (D : RawHalf H j G s) (hL : range G = (H.line (cuffIndex j)).carrier) :
    ∃ δ > 0, ∀ r : ℝ, 0 < r → r ≤ δ →
      ∃ E : MarkedHalf H j G s r, RawPieces D → MarkedPieces E := by
  obtain ⟨η, hη, ht⟩ := D.local_trace
  obtain ⟨ρ, hρ, hdist⟩ := cuff_dist_local H j s
  obtain ⟨σ, hσ, hlift⟩ := cuff_lift_near H j s η hη
  obtain ⟨τ, hτ, hav⟩ := cuff_ball_avoids_others H j s
  refine ⟨min D.radius (min η (min ρ (min σ τ))),
    lt_min D.radius_pos (lt_min hη (lt_min hρ (lt_min hσ hτ))), ?_⟩
  intro r hr hle
  have hR := hle.trans (min_le_left D.radius _)
  have hs := hle.trans (min_le_right D.radius _)
  have hη' := hs.trans (min_le_left η _)
  have hρ' := (hs.trans (min_le_right η _)).trans (min_le_left ρ _)
  have hσ' := ((hs.trans (min_le_right η _)).trans (min_le_right ρ _)).trans (min_le_left σ τ)
  have hτ' := ((hs.trans (min_le_right η _)).trans (min_le_right ρ _)).trans (min_le_right σ τ)
  let E := isometryOfRange (smallMap D hR) (smallMap_isometry D hR) (smallMap_range D hR)
  refine ⟨⟨E, ?_, ?_, ?_⟩, ?_⟩
  · intro a ha
    have hmem : cuffParam H j a ∈ ball (cuffParam H j s) r := by
      change dist (cuffParam H j a) (cuffParam H j s) < r
      rw [hdist a s (ha.trans_le hρ') (by simpa only [sub_self, abs_zero] using hρ)]
      exact ha
    exact ⟨hmem, ht a (ha.trans_le hη') (ball_subset_ball hR hmem)⟩
  · intro u hu
    obtain ⟨a, ha, he⟩ := hlift u (ball_subset_ball hσ' hu)
    subst u
    change (D.chart ⟨cuffParam H j a, ball_subset_ball hR hu⟩).val ∈ _
    rw [ht a ha (ball_subset_ball hR hu), ← hL]
    exact mem_range_self _
  · intro k hk u hmem
    exact hav k hk u (ball_subset_ball hτ' hmem)

  · intro hD b
    obtain ⟨a, ha⟩ := hD b
    exact ⟨a, fun q hq => ha q (ball_subset_ball hR hq)⟩

theorem rawHalf_marked (D : RawHalf H j G s) (hL : range G = (H.line (cuffIndex j)).carrier) :
    ∃ δ > 0, ∀ r : ℝ, 0 < r → r ≤ δ → Nonempty (MarkedHalf H j G s r) := by
  obtain ⟨δ, hδ, h⟩ := rawHalf_marked_pieces D hL
  refine ⟨δ, hδ, fun r hr hle => ?_⟩
  obtain ⟨E, _⟩ := h r hr hle
  exact ⟨E⟩

end Bolza.ThetaFamily.DoubleAtlasRawHalf
