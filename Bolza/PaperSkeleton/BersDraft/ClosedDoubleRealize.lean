/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BersDraft.ClosedDoubleRealizePants
import Bolza.PaperSkeleton.BersDraft.ClosedDoubleRealizeIncidence
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientMarkedThetaRealization
import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.ClosedDoubleGeometry

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.ClosedDoubleRealize

open MetricPants.ActualCollars Incidence
open ClosedDoubleRealizePants ClosedDoubleRealizeIncidence
open HyperellipticQuotientMarkedThetaRealization (markedThetaRealization)

/-- Realize a supplied theta cut by its cuff lengths and an intrinsic closed-double isometry. -/
theorem closedDoubleRealize : SurfaceTheta.DoubleTrial.ClosedDoubleGeometry.ClosedDoubleRealize := by
  rintro X l ⟨d⟩
  let P := pantsDecomposition d
  obtain ⟨A⟩ := collars_exist P
  have hm : ∀ i, Mixed A i := by
    rcases mixed_cases A with hall | ⟨j, hj⟩
    · exact hall
    · obtain ⟨i, hi⟩ := exists_ne j
      exact (hi ((hj i).mp (mixed_of_full_frontier A (pants_frontier d) i))).elim
  obtain ⟨t, f, _⟩ := markedThetaRealization X l P A hm
  exact ⟨t, ⟨f⟩⟩

end Bolza.PaperSkeleton.BersDraft.ClosedDoubleRealize
