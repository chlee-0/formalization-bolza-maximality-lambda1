/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.KYGlobal.SystoleFoot
import Bolza.ThinBalancedCut.NearestNormal
import Bolza.CoarseCompactReduction.InjectiveFermiArea
import Bolza.TorusTwoHoledCutIndexedWidth
import Bolza.PaperSkeleton.BersDraft.CutTopologySideArea
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientMetric
import Bolza.PaperSkeleton.GenusArea

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.KYGlobal.NativeSystoleFoot

open MeasureTheory Set
open Model Geodesics ClosedGeodesics ClosedGeodesicsLoops
open BersDraft.Hyperelliptic (intrinsicEDist)
open BersDraft.HyperellipticQuotientMetric (intrinsicEDist_ne_top)
open TorusTwoHoledCutIndexedAxes TorusTwoHoledCutIndexedWidth
open MetricPants.FermiStrips (chart chart_carrier chart_add_int)
open ThinBalancedCut.Distance ThinBalancedCut.SurfaceArea ThinBalancedCut.NearestNormal
open ThinBalancedCut.CuffGeometry (exists_deck_of_projection_eq)
open ThinPartAmbientCharts (branch branch_symm localDisjoint_free)
open ThinPartUniformizingAction (nativeSL2)
open SurfaceTheta.DoubleTrial.Integrals.Quotient (centeredMass)
open scoped UpperHalfPlane MatrixGroups ENNReal

/-- Distance to a nonempty compact set is 1-Lipschitz in the native metric. -/
theorem lipschitz_setDistance {X : Surface} {S : Set X.carrier}
    (hc : IsCompact S) (hn : S.Nonempty) :
    letI := intrinsicPseudoMetric X
    LipschitzWith 1 (setDistance S) := by
  letI := intrinsicPseudoMetric X
  intro x y
  change edist (setDistance S x) (setDistance S y) ≤ (1 : ℝ≥0∞) * intrinsicEDist X x y
  rw [one_mul, edist_dist, Real.dist_eq, ENNReal.ofReal_le_iff_le_toReal (intrinsicEDist_ne_top X x y)]
  apply abs_le.mpr
  have h₁ := setDistance_le_add hc hn x y
  have h₂ := setDistance_le_add hc hn y x
  change setDistance S x ≤ setDistance S y + (intrinsicEDist X x y).toReal at h₁
  change setDistance S y ≤ setDistance S x + (intrinsicEDist X y x).toReal at h₂
  have hcomm : intrinsicEDist X y x = intrinsicEDist X x y :=
    (intrinsicPseudoMetric X).edist_comm y x
  rw [hcomm] at h₂
  exact ⟨by linarith, by linarith⟩

/-- The primitive cuff axis supplies the signed normal coordinates and
native area for any single simple closed geodesic. -/
theorem axis_of_cuff {X : Surface} (c : SimpleGeodesic X)
    (C : CuffAxes (fun _ : Fin 1 => c)) :
    SystoleFoot.Axis (Model.volume X) (setDistance (range c.path)) (range c.path) X.projection
      (nativeSL2 (C.axis 0).matrix) (translationLength X (C.element 0)) := by
  let a := C.axis 0
  let ell := translationLength X (C.element 0)
  let m := a.matrix
  have hpos : 0 < ell := a.positive
  have hcompact : IsCompact (range c.path) := isCompact_range c.path.continuous
  have hnonempty : (range c.path).Nonempty := range_nonempty _
  have haxis : range (fun t : ℝ => normalMap X ell m (0, t)) = range c.path := by
    rw [← TorusTwoHoledCutIndexedAxes.projected_carrier C 0]
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨chart a (0, t), TorusTwoHoledCutIndexedAxes.axis_at C 0 t, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨⟨r, t⟩, rfl⟩ := (chart a).surjective w
      have hr : r = 0 := (chart_carrier a (r, t)).mp hw
      subst r
      exact ⟨t, rfl⟩
  have hin (t : ℝ) : normalMap X ell m (0, t) ∈ range c.path := by
    rw [← haxis]
    exact mem_range_self t
  have hdisj : Pairwise (fun i j : Fin 1 => Disjoint (range c.path) (range c.path)) :=
    fun i j hij => (hij (Subsingleton.elim i j)).elim
  obtain ⟨ρ, hρ, hsep⟩ := exists_width C hdisj
  have hperiod (r : ℝ) : Function.Periodic (fun t => normalMap X ell m (r, t)) 1 := by
    intro t
    change X.projection (chart a (r, t + 1)) = X.projection (chart a (r, t))
    simpa only [Int.cast_one, zpow_one, projection_invariant] using
      congrArg X.projection (chart_add_int a r t 1)
  refine
    { pos := hpos
      measurable_d := setDistance_measurable _
      measurable_map := normalMap_measurable X ell m hpos
      nonneg := fun _ => ENNReal.toReal_nonneg
      bounded := ?_
      on_axis := hin
      le_lift := fun z w hw => setDistance_le_lift_dist z w hw
      nearest := exists_nearest_lift_in_set hcompact hnonempty
      deck := ?_
      simple := ?_
      cover := ?_
      collar := ?_
      area := fun Q hQ hQinj => CoarseCompactReduction.InjectiveFermiArea.measure_image X m hpos Q hQ hQinj
      patches := ?_ }
  · letI := intrinsicPseudoMetric X
    have hcont : Continuous (setDistance (range c.path)) :=
      (lipschitz_setDistance hcompact hnonempty).continuous
    obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
    exact ⟨D, fun y => (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hD y (mem_univ y))⟩
  · intro z w he
    obtain ⟨k, hk⟩ := exists_deck_of_projection_eq X z w he
    refine ⟨k, hk, projection_invariant X k, ?_⟩
    intro v hv u
    have he : k = 1 := localDisjoint_free X.group X.disjoint k v hv
    simp [he]
  · intro t ht u hu he
    obtain ⟨_, n, hn⟩ := projected_chart_fiber C hdisj hsep
      (i := 0) (j := 0) (u := (0, t)) (v := (0, u))
      (by simpa using hρ) (by simpa using hρ) he
    have htu : u = t + (n : ℝ) := congrArg Prod.snd hn
    have hhi : (n : ℝ) < 1 := by linarith [ht.1, hu.2]
    have hlo : (-1 : ℝ) < (n : ℝ) := by linarith [ht.2, hu.1]
    have hp : n < 1 := by exact_mod_cast hhi
    have hm : (-1 : ℤ) < n := by exact_mod_cast hlo
    have hzero : n = 0 := by omega
    simpa only [hzero, Int.cast_zero, add_zero] using htu.symm
  · intro y
    obtain ⟨z, rfl⟩ := projection_surjective X y
    obtain ⟨w, hw, hd⟩ := exists_nearest_lift_in_set hcompact hnonempty z
    rw [← haxis] at hw
    obtain ⟨s, hs⟩ := hw
    obtain ⟨r, t, hproj, hr⟩ := normal_of_nearest_axis_lift ell hpos.ne' m z w s hs hin hd
    obtain ⟨u, hu, he⟩ := (hperiod r).exists_mem_Ico₀ (zero_lt_one : (0 : ℝ) < 1) t
    exact ⟨r, u, hu, he.symm.trans hproj, hr⟩
  · refine ⟨ρ, hρ, fun u v hu hv he => ?_⟩
    obtain ⟨_, n, hn⟩ := projected_chart_fiber C hdisj hsep (i := 0) (j := 0) hu hv he
    exact (congrArg Prod.fst hn).symm
  · obtain ⟨z, hz⟩ := ThinBalancedCut.SurfaceArea.NullTrace.countable_branches X
    let B := fun n => chart a ⁻¹' (branch X.group X.disjoint (z n)).target
    refine ⟨B, fun n => (chart a).continuous.measurable
      (branch X.group X.disjoint (z n)).open_target.measurableSet, ?_, ?_⟩
    · rw [show (⋃ n, B n) = chart a ⁻¹' (⋃ n, (branch X.group X.disjoint (z n)).target) by
        simp only [B, preimage_iUnion], hz, preimage_univ]
    · intro n p hp q hq he
      apply (chart a).injective
      apply (branch X.group X.disjoint (z n)).symm.injOn hp hq
      rw [branch_symm]
      change X.projection (chart a p) = X.projection (chart a q) at he
      exact X.quotient.injective ((X.projection_eq (chart a p)).trans
        (he.trans (X.projection_eq (chart a q)).symm))

/-- The centered trial mass and the upper bound for its energy density
use the native measure of the given genus-two surface. -/
theorem quotient_le_of_short_geodesic (Y : GenusTwo) (c : SimpleGeodesic Y.val)
    (hlen : c.length ≤ 273 / 100) :
    let d := setDistance (range c.path)
    let ν := Model.volume Y.val
    let a := c.length / (2 * Real.pi)
    0 < centeredMass ν (fun y => SystoleRay.G a (d y)) ∧
      (∫ y, SystoleRay.H a (d y) ∂ν) / centeredMass ν (fun y => SystoleRay.G a (d y)) ≤ 383 / 100 := by
  obtain ⟨C⟩ := exists_cuffAxes (fun _ : Fin 1 => c)
  letI : IsFiniteMeasure (Model.volume Y.val) :=
    ⟨lt_top_iff_ne_top.mpr (BersDraft.CutTopologySideArea.native_volume_ne_top Y.val univ)⟩
  have hv : (Model.volume Y.val).real univ = 4 * Real.pi := by
    change area Y.val = _
    rw [GenusArea.area_of_genus Y.val 2 Y.property]
    norm_num
  simpa only [← C.length 0] using
    (axis_of_cuff c C).quotient_le (by rwa [← C.length 0]) hv

end Bolza.PaperSkeleton.KYGlobal.NativeSystoleFoot

#print axioms Bolza.PaperSkeleton.KYGlobal.NativeSystoleFoot.lipschitz_setDistance
#print axioms Bolza.PaperSkeleton.KYGlobal.NativeSystoleFoot.axis_of_cuff
#print axioms Bolza.PaperSkeleton.KYGlobal.NativeSystoleFoot.quotient_le_of_short_geodesic
