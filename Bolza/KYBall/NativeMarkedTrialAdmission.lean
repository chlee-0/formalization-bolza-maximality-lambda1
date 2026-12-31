/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeMarkedTrialC1
import Bolza.KYBall.NativeMarkedTrialOverlapJets
import Bolza.KYBall.OctagonTrialC1Admission

/-! Admit the actual marked trial in the full native H¹ space. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeMarkedTrialAdmission

open GluedCurve MeasureTheory
open scoped ContDiff Manifold UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open ThinPartFermi (Plane)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeMarkedClosedChamber (CenterMark MidpointMark)
open NativeMarkedTrialC1 (trial tileLabel tileLabel_action)
open NativeMarkedTrialTessellation (disjoint_openTiles)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "μ[" G "]" => BolzaSpectralInput.nativeVolume G

variable (G : Geometry) {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))
variable (hc : CenterMark F) (hm : MidpointMark F)

theorem contMDiff_trial (n : Fin 3) : ContMDiff P IR 1 (trial G F hc hm n) := by
  apply NativeMarkedTrialC1.trial_contMDiff G F hc hm n
  intro i j p hp hpi hpj q hq hqp hqi hqj
  by_cases hij : i = j
  · subst j
    rfl
  · exact NativeMarkedTrialOverlapJets.firstDeriv_eq_on_overlap G F hc hm hp hq hqp
      hpi hpj hqi hqj (disjoint_openTiles hij)
      (tileLabel_action G F hc hm i) (tileLabel_action G F hc hm j) n

theorem exists_trial_h1 (A : ThinPartAmbientL2.Cover G.group G.disjoint) :
    ∃ u : Fin 3 → Reference.H1 G A,
      ∀ n, (Reference.value G A (u n) : Space → ℝ) =ᵐ[μ[G]] trial G F hc hm n := by
  choose u hu using fun n => OctagonTrialC1Admission.reference_admission G.group G.disjoint
    (ThinPartIsometryAnalytic.groups_analytic G.group) G A
    (trial G F hc hm n) (contMDiff_trial G F hc hm n)
  exact ⟨u, hu⟩

end Bolza.KYBall.NativeMarkedTrialAdmission

#print axioms Bolza.KYBall.NativeMarkedTrialAdmission.contMDiff_trial
#print axioms Bolza.KYBall.NativeMarkedTrialAdmission.exists_trial_h1
