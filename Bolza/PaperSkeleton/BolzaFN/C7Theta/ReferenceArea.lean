/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BolzaFN.C7Theta.OctagonTileVolume
import Bolza.PaperSkeleton.BolzaFN.C7Theta.OctagonCellVolume
import Bolza.PaperSkeleton.GenusArea
import Bolza.ThinPartCellPartition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.ReferenceArea

open MeasureTheory
open scoped UpperHalfPlane ENNReal
open R2EOctagonBelyiSide.Action (octagonGroup)
open ThinPartEmbeddedCollar (Ambient)
open OctagonTileVolume (domain_volume)
open OctagonCellVolume (cell_volume_eq_domain)

/-- The area is read from the literal arithmetic deck group. -/
theorem area_of_octagon_group (X : Model.Surface) (hGroup : X.group = octagonGroup) :
    Model.area X = 4 * Real.pi := by
  letI compactQuotient : CompactSpace (Ambient X.group) := X.quotient.symm.compactSpace
  rw [GenusArea.area_eq_native X,
    ThinPartCellPartition.cell_total_area X.group X.disjoint UpperHalfPlane.I,
    hGroup, cell_volume_eq_domain, domain_volume, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi / 12)] <;> ring

end Bolza.PaperSkeleton.BolzaFN.C7Theta.ReferenceArea
