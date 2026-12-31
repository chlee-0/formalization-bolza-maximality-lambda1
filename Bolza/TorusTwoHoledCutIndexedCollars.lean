/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutIndexedWidth
public import Bolza.TorusTwoHoledCutIndexedCore
import Bolza.PaperSkeleton.MetricPants.LiftedSides
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutIndexedCollars

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.ClosedGeodesicsAxis PaperSkeleton.ClosedGeodesicsLoops
open PaperSkeleton.Straightening.Carriers
open PaperSkeleton.MetricPants.FermiStrips PaperSkeleton.MetricPants.LiftedSides
open TorusTwoHoledCutIndexedAxes TorusTwoHoledCutIndexedWidth TorusTwoHoledCutIndexedCore
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder
open ThinPartFermi (Plane)

variable {n : ℕ} {X : Surface} {c : Fin n → SimpleGeodesic X}

private def scale (r : ℝ) (u : Radial × ℝ) : Plane := ((r / 2) * u.1.val, u.2)

private theorem scale_open {r : ℝ} (hr : 0 < r) : IsOpenMap (scale r) := by
  exact ((Homeomorph.mulLeft₀ (r / 2) (half_pos hr).ne').isOpenMap.prodMap IsOpenMap.id).comp
    (isOpen_Ioo.isOpenMap_subtypeVal.prodMap IsOpenMap.id)

private theorem scale_bound {r : ℝ} (hr : 0 < r) (u : Radial × ℝ) : |(scale r u).1| < r := by
  change |(r / 2) * u.1.val| < r
  rw [abs_mul, abs_of_pos (half_pos hr)]
  have hu : |u.1.val| < 2 := abs_lt.mpr u.1.property
  linarith only [mul_lt_mul_of_pos_left hu (half_pos hr)]

private def raw (A : CuffAxes c) (r : ℝ) (i : Fin n) (u : Radial × ℝ) : X.carrier :=
  X.projection (chart (A.axis i) (scale r u))

private theorem raw_continuous (A : CuffAxes c) (r : ℝ) (i : Fin n) :
    Continuous (raw A r i) :=
  ((projection_continuous X).comp (chart (A.axis i)).continuous).comp
    ((continuous_const.mul (continuous_subtypeVal.comp continuous_fst)).prodMk continuous_snd)

private theorem raw_open (A : CuffAxes c) {r : ℝ} (hr : 0 < r) (i : Fin n) : IsOpenMap (raw A r i) :=
  ((projection_open X).comp (chart (A.axis i)).isOpenMap).comp (scale_open hr)

private theorem raw_eq_iff (A : CuffAxes c)
    (hd : Pairwise (fun i j => Disjoint (range (c i).path) (range (c j).path)))
    {r : ℝ} (hr : 0 < r) (hs : Separated A r) (i : Fin n) (u v : Radial × ℝ) :
    raw A r i u = raw A r i v ↔ angularQuotient u = angularQuotient v := by
  rw [angularQuotient_eq_iff]
  constructor
  · intro h
    obtain ⟨_, n, hn⟩ := projected_chart_fiber A hd hs (scale_bound hr u) (scale_bound hr v) h
    have he : (r / 2) * v.1.val = (r / 2) * u.1.val := congrArg Prod.fst hn
    exact ⟨Subtype.ext (mul_left_cancel₀ (half_pos hr).ne' he.symm), n, congrArg Prod.snd hn⟩
  · rintro ⟨he, n, hn⟩
    have hv : scale r v = ((scale r u).1, (scale r u).2 + (n : ℝ)) :=
      Prod.ext (congrArg (fun s : Radial => (r / 2) * s.val) he.symm) hn
    change X.projection (chart (A.axis i) (scale r u)) = X.projection (chart (A.axis i) (scale r v))
    rw [hv, chart_add_int, projection_invariant]

private theorem cylinder_center_trace (A : CuffAxes c) (r : ℝ) (i : Fin n)
    (F : Radial × UnitAddCircle → X.carrier) (hF : ∀ u, F (angularQuotient u) = raw A r i u) :
    range (fun θ : UnitAddCircle =>
      F (PaperSkeleton.BersDraft.CutTopologyCuffCylinder.center, θ)) = range (c i).path := by
  let s₀ : Radial := PaperSkeleton.BersDraft.CutTopologyCuffCylinder.center
  change range (fun θ : UnitAddCircle => F (s₀, θ)) = range (c i).path
  have hat (t : ℝ) : F (s₀, (t : UnitAddCircle)) = X.projection (axisLift (A.axis i) t) := by
    rw [← chart_axis]
    change F (angularQuotient (s₀, t)) = X.projection (chart (A.axis i) (0, t))
    rw [hF (s₀, t)]
    change X.projection (chart (A.axis i) (r / 2 * 0, t)) = X.projection (chart (A.axis i) (0, t))
    rw [mul_zero]
  rw [← projected_carrier A i, ← axisCarrier_eq_carrier (A.axis i), axisCarrier]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨θ, rfl⟩
    obtain ⟨⟨s, t⟩, he⟩ := angularQuotient_surjective (s₀, θ)
    have hs : s = s₀ := congrArg Prod.fst he
    subst s
    exact ⟨axisLift (A.axis i) t, mem_range_self t, (hat t).symm.trans (congrArg F he)⟩
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨(t : UnitAddCircle), hat t⟩

/-- Raw collars on the supplied disjoint simple geodesics, before choosing
cut pieces. This uses the Fermi-strip separation of the three-cuff proof. -/
theorem exists_collars [NeZero n] (c : Fin n → SimpleGeodesic X)
    (hd : Pairwise (fun i j => Disjoint (range (c i).path) (range (c j).path))) :
    Nonempty (Collars c) := by
  classical
  obtain ⟨A⟩ := exists_cuffAxes c
  obtain ⟨r, hr, hs⟩ := exists_width A hd
  choose F hE hF using fun i : Fin n => exists_cylinder_embedding (raw A r i)
    (raw_continuous A r i) (raw_open A hr i) (raw_eq_iff A hd hr hs i)
  refine ⟨⟨fun i => range (F i), fun i => (hE i).isEmbedding.toHomeomorph,
    fun i => (hE i).isOpen_range, ?_, ?_⟩⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro x ⟨u, hu⟩ ⟨v, hv⟩
    obtain ⟨u, rfl⟩ := angularQuotient_surjective u
    obtain ⟨v, rfl⟩ := angularQuotient_surjective v
    rw [hF i u] at hu
    rw [hF j v] at hv
    exact hij (projected_chart_fiber A hd hs (scale_bound hr u) (scale_bound hr v) (hu.trans hv.symm)).1
  · exact fun i => cylinder_center_trace A r i (F i) (hF i)

end Bolza.TorusTwoHoledCutIndexedCollars
