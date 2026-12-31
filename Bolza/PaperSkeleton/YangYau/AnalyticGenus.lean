/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.YangYau.TopologicalGenus
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.YangYau.AnalyticGenus

open Model
open scoped Manifold UpperHalfPlane

/-- The projection from the connected half-plane makes the supplied carrier connected. -/
theorem carrier_connected (X : Surface) : ConnectedSpace X.carrier := by
  letI : ConnectedSpace ℍ :=
    (ThinPartFermi.homeomorph 1 one_ne_zero).connectedSpace_iff.mp inferInstance
  exact (projection_surjective X).connectedSpace X.localDiffeo.contMDiff.continuous

/-- Once the carrier has its complex atlas, divisor Riemann–Roch uses the
same genus as the native area formula. -/
theorem analytic_genus_eq (X : Surface) [ChartedSpace ℂ X.carrier]
    [IsManifold 𝓘(ℂ) 1 X.carrier] (g : ℕ) (hg : HasGenus X g) :
    letI := carrier_connected X
    TauCeti.RiemannSurface.analyticGenus X.carrier = g := by
  letI := carrier_connected X
  letI := TopologicalGenus.finiteCWType X
  exact (TauCeti.RiemannSurface.analyticGenus_eq_genus (X := X.carrier)).trans
    (TopologicalGenus.genus_eq X g hg)

#print axioms carrier_connected
#print axioms analytic_genus_eq

end Bolza.PaperSkeleton.YangYau.AnalyticGenus
