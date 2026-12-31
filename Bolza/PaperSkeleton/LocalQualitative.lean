/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.LocalNeighborhood
import Bolza.LocalMaxTop
import Bolza.PaperSkeleton.IsometricSpectrum

/-! Transport a strict comparison on some harmonic coefficient ball to the
supplied moduli topology. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.LocalQualitative

open Model Reference HarmonicModel Local
open LocalMaxTopComponents NativeRegionTwoFamily Set
open scoped Topology

/-- A neighborhood through the given chart at each sufficiently small radius
suffices for the strict local comparison. Choose the radius after obtaining
the qualitative native comparison. -/
theorem strict_local_of_lqual (B : BolzaWitness) (chart : HarmonicChart B)
    (gB : HasGenus (surface B) 2) [TopologicalSpace ModuliPoint]
    (comparison : LocalMaxTop.LQual B.geometry B.cover B.systoleInput)
    {chartRadius : ℝ} (hchartRadius : 0 < chartRadius)
    (agreement : ∀ (F : WPNativeBeltramiComplex.fields B.geometry.rho),
      0 < wpNorm B F → wpNorm B F < chartRadius →
      ∃ (M : RealizedMember B.geometry B.systoleInput F) (o : MemberOrientation B M),
        OrientedIsometric (chart.member F).val (memberSurface B M o))
    (center : moduliPoint (chart.member 0) = moduliPoint ⟨surface B, gB⟩)
    (image : ∀ r : ℝ, 0 < r → r ≤ chartRadius →
      (moduliPoint ∘ chart.member) '' {F | wpNorm B F < r} ∈
        𝓝 (moduliPoint ⟨surface B, gB⟩)) :
    StrictLocal ⟨surface B, gB⟩ := by
  letI := WPNativeBolzaEvaluation.normedGroup B.systoleInput B.geometry
  obtain ⟨R, hR, hcompare⟩ := comparison
  let r := min (R / 2) chartRadius
  have hr : 0 < r := lt_min (half_pos hR) hchartRadius
  have hcap : r ≤ chartRadius := min_le_right _ _
  have hsmall : r ≤ R / 2 := min_le_left _ _
  let U := (moduliPoint ∘ chart.member) '' {F | wpNorm B F < r}
  refine ⟨interior U, isOpen_interior, mem_interior_iff_mem_nhds.mpr (image r hr hcap), ?_⟩
  intro Y hY hne
  obtain ⟨F, hF, he⟩ := (show moduliPoint Y ∈ U from interior_subset hY)
  change moduliPoint (chart.member F) = moduliPoint Y at he
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact hne (he.symm.trans center)
  have hpos : 0 < wpNorm B F := norm_pos_iff.mpr hF0
  have hrad : wpNorm B F < r := hF
  obtain ⟨M, o, ho⟩ := agreement F hpos (hrad.trans_le hcap)
  have hYmember := member_of_same_moduli_point he.symm
  have hRf : wpNorm B F < R := (hrad.trans_le hsmall).trans (half_lt_self hR)
  calc
    lambda1 Y.val = lambda1 (chart.member F).val :=
      _root_.Bolza.PaperSkeleton.IsometricSpectrum.isometricSpectrum _ _ (oriented_to_isometric hYmember)
    _ = lambda1 (memberSurface B M o) :=
      _root_.Bolza.PaperSkeleton.IsometricSpectrum.isometricSpectrum _ _ (oriented_to_isometric ho)
    _ = memberLambda M.cover := member_lambda_eq B M o
    _ < BolzaSpectralInput.lambdaB B.geometry B.cover := (hcompare F hpos hRf).2 M
    _ = lambda1 (surface B) := (lambda_eq B).symm

end Bolza.PaperSkeleton.LocalQualitative

#print axioms Bolza.PaperSkeleton.LocalQualitative.strict_local_of_lqual
