/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.CutCollarPeriod
public import Bolza.PaperSkeleton.MetricPants.CutSideHomeomorph

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.CutClosedCollar

open Set Topology Model Theta ClosedGeodesicsLoops
open MetricPants.ActualCollars MetricPants.CutArcLift MetricPants.CutPieceCover MetricPants.CutSideHomeomorph
open MetricPants.BoundaryOrbits MetricPants.LiftedSides MetricPants.FermiStrips
open MetricPants.CutCollarLift MetricPants.CutCollarPeriod
open ThinPartFermiQuotient
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b} {q : Adjacent A b}
variable {R : ℝ}

abbrev Cut (A : Collars D) (b : Bool) (z : ℍ) := CutPiece X.val (piece X.val (D.side b) z)

private theorem raw_mem_closure (T : InwardLift hz q) (hR : R < A.width)
    (r : Icc (0 : ℝ) R) (t : ℝ) :
    rawPoint T r.val t ∈ closure (piece X.val (D.side b) z) := by
  rcases r.property.1.eq_or_lt with he | hr
  · rw [← he]
    exact (T.boundary.incident (rawPoint_zero T t)).1
  · exact subset_closure (rawPoint_mem_piece T hr (r.property.2.trans_lt hR) t)

@[no_expose]
def rawClosed (T : InwardLift hz q) (hR : R < A.width) (u : Icc (0 : ℝ) R × ℝ) : Cut A b z :=
  cutProject X.val _ ⟨rawPoint T u.1.val u.2, raw_mem_closure T hR u.1 u.2⟩

theorem rawClosed_continuous (T : InwardLift hz q) (hR : R < A.width) :
    Continuous (rawClosed T hR) :=
  (cutProject_continuous X.val _).comp
    (((rawPoint_continuous T).comp ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)).subtype_mk _)

theorem forget_rawClosed (T : InwardLift hz q) (hR : R < A.width)
    (u : Icc (0 : ℝ) R × ℝ) :
    forgetCut X.val _ (rawClosed T hR u) =
      X.val.projection (chart (A.axis q.val.1) (signedRadius q.val.2 u.1.val, u.2)) := by
  unfold rawClosed
  rw [forgetCut_proj]
  exact projection_invariant X.val T.motion _

theorem rawClosed_positive (T : InwardLift hz q) (hR : R < A.width)
    (u : Icc (0 : ℝ) R × ℝ) (hu : 0 < u.1.val) :
    rawClosed T hR u ∈ cutInterior X.val (piece X.val (D.side b) z) := by
  unfold rawClosed
  exact (projects_into_interior_iff X.val _ _).mpr
    (rawPoint_mem_piece T hu (u.1.property.2.trans_lt hR) u.2)

theorem rawClosed_boundary (T : InwardLift hz q) (hR : R < A.width)
    (u : Icc (0 : ℝ) R × ℝ) (hu : u.1.val = 0) :
    rawClosed T hR u ∈ signedBoundary hz q := by
  unfold rawClosed
  refine (projects_into_signed_boundary_iff hz q _).mpr ⟨T.boundary, T.signed_label, ?_⟩
  change rawPoint T u.1.val u.2 ∈ T.boundary.axis
  rw [hu]
  exact rawPoint_zero T u.2

theorem rawClosed_eq_iff (T : InwardLift hz q) (hR : R < A.width)
    (u v : Icc (0 : ℝ) R × ℝ) :
    rawClosed T hR u = rawClosed T hR v ↔
      (u.1, (u.2 : UnitAddCircle)) = (v.1, (v.2 : UnitAddCircle)) := by
  constructor
  · intro h
    have hproj := congrArg (forgetCut X.val (piece X.val (D.side b) z)) h
    rw [forget_rawClosed T hR u, forget_rawClosed T hR v] at hproj
    have hb (w : Icc (0 : ℝ) R × ℝ) : |signedRadius q.val.2 w.1.val| < A.width := by
      rw [abs_signedRadius q.val.2 w.1.property.1]
      exact w.1.property.2.trans_lt hR
    obtain ⟨n, hn⟩ := projected_fermi_period q.val.1
      (p := (signedRadius q.val.2 u.1.val, u.2)) (p' := (signedRadius q.val.2 v.1.val, v.2))
      (hb u) (hb v) hproj
    have hr : signedRadius q.val.2 v.1.val = signedRadius q.val.2 u.1.val := congrArg Prod.fst hn
    have hrad := (signedRadius_injective q.val.2) hr
    have hang : v.2 = u.2 + (n : ℝ) := congrArg Prod.snd hn
    have he : ThinPartFermiVolume.projection (u.1.val, u.2) =
        ThinPartFermiVolume.projection (v.1.val, v.2) :=
      (plane_projection_eq_iff _ _).mpr ⟨n, Prod.ext hrad hang⟩
    have hangle : (u.2 : UnitAddCircle) = (v.2 : UnitAddCircle) :=
      congrArg (fun p : ℝ × UnitAddCircle => p.2) he
    exact Prod.ext (Subtype.ext hrad.symm) hangle
  · intro h
    have h₁ := congrArg (fun p : Icc (0 : ℝ) R × UnitAddCircle => p.1.val) h
    have h₂ := congrArg (fun p : Icc (0 : ℝ) R × UnitAddCircle => p.2) h
    have he : ThinPartFermiVolume.projection (u.1.val, u.2) =
        ThinPartFermiVolume.projection (v.1.val, v.2) := Prod.ext h₁ h₂
    obtain ⟨n, hn⟩ := (plane_projection_eq_iff _ _).mp he
    have hrad : v.1.val = u.1.val := congrArg Prod.fst hn
    have hang : v.2 = u.2 + (n : ℝ) := congrArg Prod.snd hn
    have hstep := rawPoint_moved T n u.1.val u.2
    unfold rawClosed
    apply (cutProject_eq_iff X.val _ _ _).mpr
    refine ⟨⟨_, cuff_period_stabilizes T n⟩, ?_⟩
    exact hstep.trans (congrArg₂ (rawPoint T) hrad.symm hang.symm)

theorem period_quotient : IsOpenQuotientMap
    (fun u : Icc (0 : ℝ) R × ℝ => (u.1, (u.2 : UnitAddCircle))) :=
  IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk

/-- The signed closed half-collar with radial coordinate reaching the
boundary of the cut, even when the ambient cuff has two copies. -/
@[no_expose]
def closedCollar (T : InwardLift hz q) (hR : R < A.width)
    (p : Icc (0 : ℝ) R × UnitAddCircle) : Cut A b z :=
  rawClosed T hR (period_quotient.surjective p).choose

theorem closedCollar_at (T : InwardLift hz q) (hR : R < A.width)
    (u : Icc (0 : ℝ) R × ℝ) :
    closedCollar T hR (u.1, (u.2 : UnitAddCircle)) = rawClosed T hR u := by
  unfold closedCollar
  exact (rawClosed_eq_iff T hR _ _).mpr (period_quotient.surjective (u.1, (u.2 : UnitAddCircle))).choose_spec

theorem closedCollar_embedding (T : InwardLift hz q) (hR : R < A.width) :
    IsClosedEmbedding (closedCollar T hR) := by
  letI cutT2 : T2Space (Cut A b z) := cutPiece_t2 X.val (piece X.val (D.side b) z)
  have hcomp : (closedCollar T hR) ∘ (fun u : Icc (0 : ℝ) R × ℝ => (u.1, (u.2 : UnitAddCircle))) =
      rawClosed T hR := funext (closedCollar_at T hR)
  have hc : Continuous (closedCollar T hR) :=
    period_quotient.continuous_comp_iff.mp (hcomp.symm ▸ rawClosed_continuous T hR)
  apply hc.isClosedEmbedding
  intro u v he
  obtain ⟨u, rfl⟩ := period_quotient.surjective u
  obtain ⟨v, rfl⟩ := period_quotient.surjective v
  exact (rawClosed_eq_iff T hR u v).mp ((closedCollar_at T hR u).symm.trans
    (he.trans (closedCollar_at T hR v)))

end Bolza.PaperSkeleton.MetricPants.CutClosedCollar
