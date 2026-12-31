/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Reference

public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.Fiber

/-- The reference surface uses the real atlas of the supplied Bolza metric. -/
theorem reference_area_eq_atlas (B : Reference.BolzaWitness) :
    Model.area (Reference.surface B) =
      (LocalMaximalityCurveModelVolume.realAtlasVolume B.geometry.metric).real Set.univ :=
  rfl

end Bolza.PaperSkeleton.BolzaFN.Fiber
