/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.YangYau.HerschBase
import Bolza.ThinPartStereographicVolume

@[expose] public section

set_option autoImplicit false

namespace Bolza.PaperSkeleton.YangYau.HerschFibres

open Set
open PaperSkeleton.Model (Surface)
open HerschBase (UnitSphere)

/-- Each finite point fibre is null for the installed metric volume. -/
theorem null_fibres_of_finite (X : Surface) (Φ : X.carrier → UnitSphere)
    (hfinite : ∀ p : UnitSphere, (Φ ⁻¹' {p}).Finite) :
    ∀ p : UnitSphere, Model.volume X (Φ ⁻¹' {p}) = 0 := by
  intro p
  unfold Model.volume
  rw [ThinPartSourceAtlasVolume.atlasVolume_eq X.group X.disjoint X.projection X.quotient
    X.projection_eq X.localDiffeo X.pullback]
  exact ThinPartStereographicVolume.countable_null X.group X.disjoint X.projection X.quotient
    X.projection_eq X.localDiffeo X.pullback _ (hfinite p).countable

end Bolza.PaperSkeleton.YangYau.HerschFibres
