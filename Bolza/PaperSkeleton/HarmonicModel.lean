/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Reference
public import Bolza.LocalMaxTopComponents

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.HarmonicModel
open Model Reference GluedCurve Bundle MeasureTheory
open WPNativeBolzaEvaluation NativeRegionTwoFamily LocalMaxTopComponents
open scoped Topology Manifold ContDiff UpperHalfPlane MatrixGroups BigOperators

local notation "C" => 𝓘(ℝ, ℂ)

def radius : ℝ := 2483 / 10000

def wpNorm (B : BolzaWitness) (F : WPNativeBeltramiComplex.fields B.geometry.rho) : ℝ :=
  letI := normedGroup B.systoleInput B.geometry
  ‖F‖

def memberMetric (B : BolzaWitness) {F : WPNativeBeltramiComplex.fields B.geometry.rho}
    (M : RealizedMember B.geometry B.systoleInput F) :
    RiemannianBundle (fun p : Space => TangentSpace C p) :=
  LocalMaximalityCurveMetric.bundle (g0 := B.geometry.metric)
    (T3QuadraticDictionary.mu B.geometry (T3NativeWPUnits.normalizedDirection B.geometry
      (M.t • T3Corrector.DT M.xh) (M.t • T3Corrector.DT M.yh)))
    (T3QuadraticDictionary.mu_compatible B.geometry (T3NativeWPUnits.normalizedDirection
      B.geometry (M.t • T3Corrector.DT M.xh) (M.t • T3Corrector.DT M.yh)))
    MeasurableFrame.canonicalCover M.cover.phi
    (T3NativeAnalyticEnergyProofAlias.inputs B.systoleInput B.geometry
      (M.t • T3Corrector.DT M.xh) (M.t • T3Corrector.DT M.yh) M.small).2.2.1

def MemberOrientation (B : BolzaWitness) {F : WPNativeBeltramiComplex.fields B.geometry.rho}
    (M : RealizedMember B.geometry B.systoleInput F) : Prop :=
  ∀ g : M.cover.Γh, ∃ a : SL(2, ℝ),
    ThinPartUniformizingAction.nativeSL2 a = (g : ℍ ≃ᵢ ℍ)

def memberSurface (B : BolzaWitness) {F : WPNativeBeltramiComplex.fields B.geometry.rho}
    (M : RealizedMember B.geometry B.systoleInput F)
    (orientation : MemberOrientation B M) : Surface where
  carrier := Space
  baseMetric := LocalMaximalityCurveModelVolume.baseMetric
  charts := T3AxialBaseline.sourceCharts
  analytic := T3AxialBaseline.sourceManifold
  compact := CurveTopology.compact_space
  measurable := inferInstance
  borelSpace := inferInstance
  metric := LocalMaximalityModelMetric.bundle (gC := memberMetric B M)
  group := M.cover.Γh
  disjoint := M.cover.hh
  projection := M.cover.prh
  quotient := M.cover.eh
  projection_eq := M.cover.eph
  localDiffeo := M.cover.smh
  pullback := LocalMaximalityCurveDensityRegularity.cover_isometry
    (memberMetric B M) M.cover.prh M.cover.smh M.cover.hgh
  orientation := orientation

theorem member_lambda_eq (B : BolzaWitness) {F : WPNativeBeltramiComplex.fields B.geometry.rho}
    (M : RealizedMember B.geometry B.systoleInput F) (o : MemberOrientation B M) :
    lambda1 (memberSurface B M o) = memberLambda M.cover := rfl

/-- The chart family names the physical marked surface X_F. The analytic
endpoint supplies the native deformed metric; marked identification is separate. -/
structure HarmonicChart (B : BolzaWitness) where
  member : WPNativeBeltramiComplex.fields B.geometry.rho → GenusTwo

def MarkedFamilyAgreement (B : BolzaWitness) (chart : HarmonicChart B) : Prop :=
  ∀ (F : WPNativeBeltramiComplex.fields B.geometry.rho)
    (M : RealizedMember B.geometry B.systoleInput F),
    0 < wpNorm B F → wpNorm B F ≤ radius →
    ∃ o : MemberOrientation B M,
      OrientedIsometric (chart.member F).val (memberSurface B M o)

theorem oriented_to_isometric {X Y : Surface} (h : OrientedIsometric X Y) : Isometric X Y :=
  h.elim fun f _ => ⟨f⟩

def BolzaBall (B : BolzaWitness) (chart : HarmonicChart B) : Prop :=
  ∀ F, 0 < wpNorm B F → wpNorm B F ≤ radius →
    lambda1 (chart.member F).val < lambda1 (surface B)

end Bolza.PaperSkeleton.HarmonicModel
