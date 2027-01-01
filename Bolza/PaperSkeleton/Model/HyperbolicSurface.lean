/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import TauCeti.Geometry.Manifold.Orientation.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity

open Bundle CovariantDerivative Manifold Topology
open scoped ContDiff Manifold

set_option autoImplicit false

namespace Bolza

local notation "Plane" => ℝ × ℝ
local notation "P" => 𝓘(ℝ, Plane)

/-- A closed, connected, oriented hyperbolic surface. -/
structure HyperbolicSurface where
  carrier : Type
  [topology : TopologicalSpace carrier]
  [charts : ChartedSpace Plane carrier]
  [smooth : IsManifold P ∞ carrier]
  [hausdorff : T2Space carrier]
  [compact : CompactSpace carrier]
  [connected : ConnectedSpace carrier]
  [metric : RiemannianBundle (fun x : carrier => TangentSpace P x)]
  [metricSmooth : IsContMDiffRiemannianBundle P ∞ Plane
    (fun x : carrier => TangentSpace P x)]
  curvature : (leviCivitaConnection P carrier).HasConstantSectionalCurvature
    (isMetricCompatible_leviCivitaConnection P) (-1)
  orientation : TauCeti.Manifold.Orientation P carrier (Fin 2)

attribute [instance] HyperbolicSurface.topology HyperbolicSurface.charts
  HyperbolicSurface.smooth HyperbolicSurface.hausdorff HyperbolicSurface.compact
  HyperbolicSurface.connected HyperbolicSurface.metric HyperbolicSurface.metricSmooth

/-- Bundle a supplied smooth hyperbolic metric and orientation. -/
def HyperbolicSurface.of (N : Type) [TopologicalSpace N] [ChartedSpace Plane N]
    [IsManifold P ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    [RiemannianBundle (fun x : N => TangentSpace P x)]
    [IsContMDiffRiemannianBundle P ∞ Plane (fun x : N => TangentSpace P x)]
    (curvature : (leviCivitaConnection P N).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection P) (-1))
    (orientation : TauCeti.Manifold.Orientation P N (Fin 2)) : HyperbolicSurface where
  carrier := N
  curvature := curvature
  orientation := orientation

end Bolza
