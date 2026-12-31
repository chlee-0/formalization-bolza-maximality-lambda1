/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.HarmonicModel

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.Local

open Model Reference HarmonicModel Set
open scoped Topology

/-- Minimal local moduli topology interface for the qualitative conclusion. -/
def ChartNeighborhood (B : BolzaWitness) (chart : HarmonicChart B)
    (XB : GenusTwo) [TopologicalSpace ModuliPoint] : Prop :=
  ∃ U : Set ModuliPoint, IsOpen U ∧ moduliPoint XB ∈ U ∧
    ∀ Y : GenusTwo, moduliPoint Y ∈ U → moduliPoint Y ≠ moduliPoint XB →
      ∃ F, 0 < wpNorm B F ∧ wpNorm B F ≤ radius ∧
        OrientedIsometric Y.val (chart.member F).val

def StrictLocal (XB : GenusTwo) [TopologicalSpace ModuliPoint] : Prop :=
  ∃ U : Set ModuliPoint, IsOpen U ∧ moduliPoint XB ∈ U ∧
    ∀ Y : GenusTwo, moduliPoint Y ∈ U → moduliPoint Y ≠ moduliPoint XB →
      lambda1 Y.val < lambda1 XB.val

theorem strict_local_of_ball (B : BolzaWitness) (chart : HarmonicChart B)
    (gB : HasGenus (surface B) 2) [TopologicalSpace ModuliPoint]
    (neighborhood : ChartNeighborhood B chart ⟨surface B, gB⟩)
    (ball : BolzaBall B chart) (spectrum : IsometricSpectrum) :
    StrictLocal ⟨surface B, gB⟩ := by
  obtain ⟨U, ho, hm, hcover⟩ := neighborhood
  refine ⟨U, ho, hm, ?_⟩
  intro Y hy hne
  obtain ⟨F, hp, hr, hi⟩ := hcover Y hy hne
  exact (spectrum _ _ (oriented_to_isometric hi)).trans_lt (ball F hp hr)

theorem member_of_same_moduli_point {X Y : GenusTwo}
    (h : moduliPoint X = moduliPoint Y) : OrientedIsometric X.val Y.val := by
  have he : orientedOrbit X = orientedOrbit Y := congrArg Subtype.val h
  have hy : Y ∈ orientedOrbit Y := by
    change OrientedIsometric Y.val Y.val
    exact ⟨@IsometryEquiv.refl Y.val.carrier (intrinsicMetric Y.val).toPseudoEMetricSpace,
      1, fun z => by rw [map_one] <;> rfl⟩
  have hx : Y ∈ orientedOrbit X := he.symm ▸ hy
  exact hx

/-- It suffices for the image of a centred open harmonic norm ball to be
a neighborhood in the supplied moduli topology. The radius here is a norm
on the coefficients, and can be any positive radius within the comparison ball. -/
theorem chart_neighborhood_of_image_mem_nhds (B : BolzaWitness) (chart : HarmonicChart B)
    (XB : GenusTwo) [TopologicalSpace ModuliPoint] {r : ℝ}
    (hr : r ≤ radius) (center : moduliPoint (chart.member 0) = moduliPoint XB)
    (image : (moduliPoint ∘ chart.member) '' {F | wpNorm B F < r} ∈ 𝓝 (moduliPoint XB)) :
    ChartNeighborhood B chart XB := by
  let U := (moduliPoint ∘ chart.member) '' {F | wpNorm B F < r}
  refine ⟨interior U, isOpen_interior, mem_interior_iff_mem_nhds.mpr image, ?_⟩
  intro Y hy hne
  have hY : moduliPoint Y ∈ U := interior_subset hy
  obtain ⟨F, hF, he⟩ := hY
  change moduliPoint (chart.member F) = moduliPoint Y at he
  have hzero : F ≠ 0 := by
    intro h
    apply hne
    rw [h] at he
    exact he.symm.trans center
  have hpos : 0 < wpNorm B F := by
    letI := WPNativeBolzaEvaluation.normedGroup B.systoleInput B.geometry
    exact norm_pos_iff.mpr hzero
  have hF' : wpNorm B F < r := hF
  exact ⟨F, hpos, hF'.le.trans hr, member_of_same_moduli_point he.symm⟩

#print axioms member_of_same_moduli_point
#print axioms strict_local_of_ball
#print axioms chart_neighborhood_of_image_mem_nhds

end Bolza.PaperSkeleton.Local
