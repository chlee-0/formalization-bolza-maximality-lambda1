/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.SystoleGeodesic.Axis
public import Bolza.PaperSkeleton.SystoleGeodesic.ConjugatedMetric
public import Bolza.PaperSkeleton.SystoleGeodesic.Normalization
public import Bolza.PaperSkeleton.SystoleGeodesic.SurfaceMetric

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.SystoleGeodesic

open Model Geodesics
open ThinPartEmbeddedCollar ThinPartUniformizingAction ThinPartIsometryAnalytic
open ThinPartConjugatedAction ThinPartConjugatedGeometry ThinPartAmbientLengthMetric

/-- A closed surface with its supplied hyperbolic quotient presentation has an
actual simple closed geodesic of length equal to its intrinsic systole. -/
theorem exists_systole_geodesic (X : Surface) :
    ∃ c : SimpleGeodesic X, ENNReal.ofReal c.length = systole X := by
  letI : CompactSpace (Ambient X.group) := X.quotient.symm.compactSpace
  obtain ⟨ell, hell, p, hperiod, hmin⟩ :=
    Normalization.attained_normalized_period X.group X.disjoint X.orientation
  letI : NeZero ell := ⟨ne_of_gt hell⟩
  let Γ := conjugated X.group (nativeSL2 p)
  let h := localDisjoint X.group (nativeSL2 p) X.disjoint
  let ha := groups_analytic X.group
  let haΓ := analyticAction X.group p ha
  let F := quotientHomeomorph X.group (nativeSL2 p)
  letI := emetric X.group X.disjoint ha
  letI := emetric Γ h haΓ
  letI := intrinsicPseudoMetric X
  have hF : Isometry F :=
    ConjugatedMetric.conjugated_quotient_isometry X.group p X.disjoint ha
  have hX : Isometry X.quotient := SurfaceMetric.quotient_isometry X
  exact Axis.exists_of_normalized_axis X Γ h haΓ (F.trans X.quotient)
    (hX.comp hF) ell hperiod hell hmin

end Bolza.PaperSkeleton.SystoleGeodesic
