/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.KYGlobal.AnyCut
import Bolza.PaperSkeleton.KYGlobal.NativeSystoleFoot
import Bolza.PaperSkeleton.KYGlobal.SystoleEnergy
import Bolza.PaperSkeleton.SystoleGeodesic

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.KYGlobal.SystoleBound

open Model Geodesics Set
open ThinBalancedCut.Distance (setDistance)

/-- A single short simple geodesic gives the native trial bound on the
whole genus-two surface. -/
theorem lambda1_le_of_short_geodesic (Y : GenusTwo) (c : SimpleGeodesic Y.val)
    (hc : c.length ≤ 273 / 100) : lambda1 Y.val ≤ 383 / 100 := by
  have hdist := NativeSystoleFoot.lipschitz_setDistance
    (X := Y.val) (isCompact_range c.path.continuous) (range_nonempty c.path)
  obtain ⟨hm, hq⟩ := NativeSystoleFoot.quotient_le_of_short_geodesic Y c hc
  exact SystoleEnergy.lambda1_le_of_polar_bound Y.val
    (c.length / (2 * Real.pi)) (div_nonneg c.positive.le (by positivity))
    (setDistance (range c.path)) (fun _ => ENNReal.toReal_nonneg) hdist hm hq

/-- The high S42 spectral level supplies the strict lower cutoff in
the ordered marked window, using the native systole. -/
theorem systole_toReal_gt (Y : GenusTwo) (hlevel : ShortestMatching.level ≤ lambda1 Y.val) :
    (273 / 100 : ℝ) < (systole Y.val).toReal := by
  obtain ⟨c, hc⟩ := SystoleGeodesic.exists_systole_geodesic Y.val
  rw [← hc, ENNReal.toReal_ofReal c.positive.le]
  by_contra! hshort
  have hbound := hlevel.trans (lambda1_le_of_short_geodesic Y c hshort)
  norm_num [ShortestMatching.level] at hbound

end Bolza.PaperSkeleton.KYGlobal.SystoleBound

#print axioms Bolza.PaperSkeleton.KYGlobal.SystoleBound.lambda1_le_of_short_geodesic
#print axioms Bolza.PaperSkeleton.KYGlobal.SystoleBound.systole_toReal_gt
