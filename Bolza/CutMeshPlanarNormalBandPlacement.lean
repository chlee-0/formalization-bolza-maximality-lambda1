/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalSecantDisk
public import Bolza.CutMeshPlanarNormalDiskChambers
import Bolza.CutMeshPlanarNormalChordNeighborhoods
import Mathlib.Tactic.Choose

@[expose] public section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalBandPlacement

open Set Metric Topology
open CutMeshPlanarNormalChordLine CutMeshPlanarNormalChordAffine
open CutMeshPlanarNormalSecantDisk CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalChordNeighborhoods

theorem closedBand_compact_convex (p q : ℂ) (r : ℝ) :
    IsCompact (closedBand p q r) ∧ Convex ℝ (closedBand p q r) := by
  have hc : IsClosed {z | |chordSide p q z| ≤ r} :=
    isClosed_le (chordSide_continuous p q).abs continuous_const
  refine ⟨(isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      (isClosed_closedBall.inter hc) inter_subset_left, ?_⟩
  intro x hx y hy a b ha hb hab
  refine ⟨(convex_closedBall (0 : ℂ) 1) hx.1 hy.1 ha hb hab, ?_⟩
  change |chordSide p q (a • x + b • y)| ≤ r
  rw [chordSide_affine_combination p q x y a b hab]
  calc
    |a * chordSide p q x + b * chordSide p q y| ≤
        a * |chordSide p q x| + b * |chordSide p q y| := by
      simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
        abs_add_le (a * chordSide p q x) (b * chordSide p q y)
    _ ≤ a * r + b * r := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
    _ = r := by rw [← add_mul, hab, one_mul]

private theorem exists_band_subset_thickening {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : p ≠ q)
    {ε : ℝ} (hε : 0 < ε) : ∃ r : ℝ, 0 < r ∧ closedBand p q r ⊆ thickening ε (segment ℝ p q) := by
  let U := thickening ε (segment ℝ p q)
  let C := closedBall (0 : ℂ) 1 ∩ Uᶜ
  have hU : IsOpen U := isOpen_thickening
  have hclosed : IsClosed C := isClosed_closedBall.inter hU.isClosed_compl
  have hC : IsCompact C := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    hclosed (fun _ hz => hz.1)
  by_cases hn : C.Nonempty
  · obtain ⟨z, hz, hmin⟩ := hC.exists_isMinOn hn
      (f := fun x => |chordSide p q x|) (chordSide_continuous p q).abs.continuousOn
    have hpos : 0 < |chordSide p q z| := by
      apply abs_pos.mpr
      intro hzero
      have hseg : z ∈ segment ℝ p q := by
        rw [← secant_zeroSet_eq_chord hp hq hpq]
        exact ⟨hz.1, hzero⟩
      exact hz.2 (self_subset_thickening hε _ hseg)
    refine ⟨|chordSide p q z| / 2, half_pos hpos, fun x hx => ?_⟩
    by_contra h
    have hle : |chordSide p q z| ≤ |chordSide p q x| := (isMinOn_iff.mp hmin) x ⟨hx.1, h⟩
    exact (not_le_of_gt (half_lt_self hpos)) (hle.trans hx.2)
  · exact ⟨1, zero_lt_one, fun x hx => by
      by_contra h
      exact hn ⟨x, hx.1, h⟩⟩

/-- Replace a finite disjoint family of secants with disjoint positive-width
closed bands. The secant coordinates are the same ones used for the chambers. -/
theorem exists_disjoint_closed_bands {ι : Type*} [Finite ι] (p q : ι → ℂ)
    (hp : ∀ i, ‖p i‖ = 1) (hq : ∀ i, ‖q i‖ = 1) (hpq : ∀ i, p i ≠ q i)
    (hdis : Pairwise fun i j => Disjoint (segment ℝ (p i) (q i)) (segment ℝ (p j) (q j))) :
    ∃ r : ι → ℝ, (∀ i, 0 < r i) ∧ Pairwise fun i j =>
      Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)) := by
  obtain ⟨ε, hε, hnbd⟩ := exists_disjoint_chord_neighborhoods p q hdis
  choose r hr hsub using fun i => exists_band_subset_thickening (hp i) (hq i) (hpq i) hε
  exact ⟨r, hr, fun i j hij => (hnbd hij).mono (hsub i) (hsub j)⟩

end Bolza.CutMeshPlanarNormalBandPlacement
