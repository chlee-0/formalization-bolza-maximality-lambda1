/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2FMetricTransport.Measurability
public import Bolza.BolzaCoverUniqueness

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.R2FMetricTransport

open Topology GluedCurve
open scoped UpperHalfPlane
open Base Metric Differential Density Measurability

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {Q : OctagonQuotient X} (F : BiholomorphicComparison Q)

/-- The curvature `-1` witness obtained by transporting the established
metric of the native Bolza orbit quotient along the comparison. -/
def geometry (F : BiholomorphicComparison Q) : WPNativeBolzaEvaluation.Geometry where
  rho := rho F
  compatible := rho_compatible F
  positive := rho_positive F
  measurable := rho_measurable F
  metric := transportedMetric F
  assembled := transported_assembled F
  group := group
  disjoint := disjoint
  analytic := analytic
  projection := projection F
  quotient := quotient F
  projection_eq := fun _ => rfl
  localDiffeo := projection_real_model F
  pullback := transported_pullback F
  signBase := UpperHalfPlane.I
  signPositive := sign_positive F UpperHalfPlane.I

theorem geometry_group_eq : (geometry F).group =
    ThinPartUniformizingAction.nativeGroup BolzaQuaternionOrder.lambdaB :=
  rfl

theorem geometry_deck_iff (g : ℍ ≃ᵢ ℍ) :
    g ∈ Base.group ↔ ∀ z, (geometry F).projection (g z) = (geometry F).projection z :=
  ⟨fun hg => BolzaCoverUniqueness.deck_project (geometry F) ⟨g, hg⟩,
    BolzaCoverUniqueness.deck_mem (geometry F) g⟩

theorem geometry_beta_comp :
    R2CCyclicCoverIdentification.betaC ∘ (geometry F).projection =
      Q.beta ∘ Q.orbitHomeomorph ∘ ThinPartEmbeddedCollar.ambientProjection Base.group :=
  funext fun z => congrFun F.beta_comp
    (Q.orbitHomeomorph (ThinPartEmbeddedCollar.ambientProjection Base.group z))

/-- Both Belyi comparison routes give the original R2 proposition. -/
theorem R2_of_biholomorphism (F : BiholomorphicComparison Q) : BolzaCoverUniqueness.R2 :=
  ⟨geometry F, le_rfl⟩

end Bolza.R2FMetricTransport
