/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasCuffNormalize

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.CollarWindows

open Set Metric
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open ThetaFamily.CuffCircle ThetaFamily.DoubleCuffs
open ThetaFamily.DoubleAtlasCuffAxis ThetaFamily.DoubleAtlasCuffNormalize
open ThetaFamily.DoubleAtlasMarkedHalf ThetaFamily.DoubleAtlasRawHalf

/-- Marked half-disks for a pair of cuff axes can use one radius,
with any prescribed positive upper bound. -/
theorem paired_marked_halves {H₀ H₁ : RightAngledHexagon} {j₀ j₁ : Fin 3}
    (A₀ : CuffAxis H₀ j₀) (A₁ : CuffAxis H₁ j₁) (s₀ s₁ R : ℝ) (hR : 0 < R) :
    ∃ r > 0, r ≤ R ∧
      ∃ (D₀ : MarkedHalf H₀ j₀ A₀.G s₀ r) (D₁ : MarkedHalf H₁ j₁ A₁.G s₁ r),
        MarkedPieces D₀ ∧ MarkedPieces D₁ := by
  obtain ⟨ρ₀, hρ₀, h₀⟩ := cuff_marked_half_pieces A₀ s₀
  obtain ⟨ρ₁, hρ₁, h₁⟩ := cuff_marked_half_pieces A₁ s₁
  let r := min R (min ρ₀ ρ₁)
  have hr : 0 < r := lt_min hR (lt_min hρ₀ hρ₁)
  have hρ : r ≤ min ρ₀ ρ₁ := min_le_right _ _
  obtain ⟨D₀, hD₀⟩ := h₀ r hr (hρ.trans (min_le_left _ _))
  obtain ⟨D₁, hD₁⟩ := h₁ r hr (hρ.trans (min_le_right _ _))
  exact ⟨r, hr, min_le_left _ _, D₀, D₁, hD₀, hD₁⟩

/-- Distinct cuffs in the same pants admit disjoint marked half-disks. -/
theorem disjoint_marked_halves {H : RightAngledHexagon} {j k : Fin 3} (hjk : j ≠ k)
    (A₀ : CuffAxis H j) (A₁ : CuffAxis H k) (s₀ s₁ : ℝ) :
    ∃ r > 0, Disjoint (ball (cuffParam H j s₀) r) (ball (cuffParam H k s₁) r) ∧
      ∃ (D₀ : MarkedHalf H j A₀.G s₀ r) (D₁ : MarkedHalf H k A₁.G s₁ r),
        MarkedPieces D₀ ∧ MarkedPieces D₁ := by
  let p := cuffParam H j s₀
  let q := cuffParam H k s₁
  have hpq : p ≠ q := by
    intro he
    exact disjoint_left.mp (cuffParam_disjoint H hjk)
      (show p ∈ range (cuffParam H j) from mem_range_self _) ⟨_, he.symm⟩
  obtain ⟨r, hr, hle, D₀, D₁, h₀, h₁⟩ :=
    paired_marked_halves A₀ A₁ s₀ s₁ (dist p q / 2) (half_pos (dist_pos.mpr hpq))
  refine ⟨r, hr, disjoint_left.mpr ?_, D₀, D₁, h₀, h₁⟩
  intro x hx hy
  have hx' : dist x p < r := hx
  have hy' : dist x q < r := hy
  have htri := dist_triangle_left p q x
  linarith

end Bolza.ThetaFamily.Dumbbell.CollarWindows
