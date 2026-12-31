/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.OctagonFirstSheetFromMarks
import Bolza.KYBall.OctagonTriangleReadout
import Bolza.KYBall.OctagonTrialBoundary
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.Identification

/-! The closed arithmetic triangle and its marked spherical image. The
side and vertex identifications use the oriented fundamental double.

The marked order and the Klein face equations follow the KY comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeMarkedClosedChamber

open Set Topology GluedCurve Metric
open scoped UpperHalfPlane MatrixGroups BigOperators
open TauCeti.UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open R2EOctagonBelyiSide.SectorReflection (mirror mirror_mirror)
open R2EOctagonBelyiSide.Action (pOct r rotation)
open R2EOctagonBelyiSide.Points (center midpoint)
open SpectralTrace.BolzaTriangleGeometry (acute_eight acute_three orientedFundamentalPolygon
  nativeProjective_apply nativeProjective_project)
open SpectralTrace.BolzaTriangleGeometryMirrors (polygon oblique_mirror_comp_axis)
open SpectralTrace.BolzaTriangleGeometryNormalizer (orientedGroup)
open SpectralTrace.BolzaTriangleGeometrySignature (double_tessellation orientedFundamentalPolygon_eq_union)
open SpectralTrace.BolzaTriangleGeometryOrbifold (orbitProjection orbitProjection_eq_iff)
open OctagonTriangleInteriors (reflectedRegion)
open OctagonMarkedInterior (point)
open ThinPartCoordinateChambers (V chamber radiusSq)
open ThinPartFermi (Plane)

local notation "Q" => polygon.doubleTriangle acute_eight acute_three
local notation "σ" => polygon.doubleTriangleSidePairing acute_eight acute_three
local notation "ρ" => geodesicReflection (polygon.sideGeodesic 0)
local notation "coord" => SphereGeneratorAction.coordinates
local notation "C" => ThinPartPromotedSheets.charts NativeChamberFirstSheet.firstInclusion
  NativeChamberFirstSheet.firstInclusion_openEmbedding 0

private theorem mirror_eq_axis (z : ℍ) : mirror z = imaginaryAxisReflection z := by
  apply UpperHalfPlane.ext_re_im
  · exact (imaginaryAxisReflection_re z).symm
  · exact (imaginaryAxisReflection_im z).symm

theorem closure_reflectedRegion_eq : closure reflectedRegion = mirror '' polygon.carrier := by
  have h : (imaginaryAxisReflection : ℍ → ℍ) = mirror :=
    funext fun z => (mirror_eq_axis z).symm
  have hregion : KleinOctagonMirrors.region = interior polygon.carrier := by
    rw [SpectralTrace.BolzaTriangleGeometryChamber.chamber.carrier_toConvexPolygon]
    exact KleinOctagonMirrorInterior.region_eq_interior
  change closure (mirror '' KleinOctagonMirrors.region) = _
  rw [← h]
  change closure (imaginaryAxisReflection.toHomeomorph '' KleinOctagonMirrors.region) =
    imaginaryAxisReflection.toHomeomorph '' polygon.carrier
  rw [← imaginaryAxisReflection.toHomeomorph.image_closure, hregion, polygon.closure_interior_carrier]

private theorem sideZero_apply (z : ℍ) : ρ z = (↑(r⁻¹) : ℍ ≃ᵢ ℍ) (mirror z) := by
  have h :
      geodesicReflectionComp (polygon.sideGeodesic 0) 1 • imaginaryAxisReflection z = ρ z := by
    rw [geodesicReflectionComp_smul, geodesicReflection_one,
      imaginaryAxisReflection_imaginaryAxisReflection]
  rw [← h, oblique_mirror_comp_axis, ← nativeProjective_apply, nativeProjective_project]
  change ThinPartUniformizingAction.nativeSL2 R2AOctagonGenerators.MatrixBase.R⁻¹
    (imaginaryAxisReflection z) = _
  rw [map_inv, Subgroup.coe_inv]
  congr 1
  exact (mirror_eq_axis z).symm

private theorem orbit_mirror_eq_sideZero (z : ℍ) :
    orbitProjection (mirror z) = orbitProjection (ρ z) := by
  let turn : orientedGroup := ⟨rotation, Subgroup.subset_closure (by simp)⟩
  exact (orbitProjection_eq_iff _ _).mpr ⟨turn⁻¹, (sideZero_apply z).symm⟩

private theorem paired_side_forward {i : Fin 4} {j : Fin 3} {z : ℍ}
    (hline : (Q).sideGeodesic i = polygon.sideGeodesic j)
    (hpair : (σ).map i = geodesicReflectionComp (polygon.sideGeodesic 0) (polygon.sideGeodesic j))
    (hz : z ∈ (Q).side i) : (σ).map i • z = ρ z := by
  have hmem := (Q).side_subset_range_sideGeodesic i hz
  rw [hline] at hmem
  rw [hpair, geodesicReflectionComp_smul, (geodesicReflection_apply_eq_self_iff _ _).mpr hmem]

private theorem paired_side_two {z : ℍ} (hz : z ∈ (Q).side 2) : (σ).map 2 • z = ρ z := by
  refine paired_side_forward (j := 1) ?_ ?_ hz
  · simp [ConvexPolygon.sideGeodesic_def]
  · simp [ConvexPolygon.doubleTriangleSidePairing_map]

private theorem paired_side_three {z : ℍ} (hz : z ∈ (Q).side 3) : (σ).map 3 • z = ρ z := by
  refine paired_side_forward (j := 2) ?_ ?_ hz
  · simp [ConvexPolygon.sideGeodesic_def]
  · simp [ConvexPolygon.doubleTriangleSidePairing_map]

private theorem paired_side_reverse {i : Fin 4} {z : ℍ} (hz : z ∈ (Q).side i)
    (hforward : ∀ w ∈ (Q).side ((σ).pair i), (σ).map ((σ).pair i) • w = ρ w) :
    (σ).map i • z = ρ z := by
  have h := hforward _ ((σ).map_smul_mem_side hz)
  rw [(σ).map_pair, inv_smul_smul] at h
  calc
    _ = ρ (ρ ((σ).map i • z)) := (geodesicReflection_geodesicReflection _ _).symm
    _ = ρ z := congrArg ρ h.symm

private theorem paired_side_reflection {i : Fin 4} {z : ℍ} (hz : z ∈ (Q).side i) :
    (σ).map i • z = ρ z := by
  fin_cases i
  · exact paired_side_reverse hz (fun _ hw => paired_side_three hw)
  · exact paired_side_reverse hz (fun _ hw => paired_side_two hw)
  · exact paired_side_two hz
  · exact paired_side_three hz

private theorem vertex_cycle_reflection {j k : Fin 4} {z w : ℍ}
    (hz : (Q).vertex j = .inl z) (hw : (Q).vertex k = .inl w) (hk : k ∈ (σ).cycle j) :
    w = z ∨ w = ρ z := by
  have hcycle := ConvexPolygon.doubleTriangleSidePairing_sameCycle_iff.mp
    (((σ).mem_cycle_iff_sameCycle j k).mp hk)
  fin_cases j <;> fin_cases k <;> norm_num [Matrix.cons_val] at hcycle
  all_goals first
    | exact Or.inl (Sum.inl.inj (hw.symm.trans hz))
    | right
      first
      | change extGeodesicReflection (polygon.sideGeodesic 0) (polygon.vertex 2) = .inl z at hz
        change polygon.vertex 2 = .inl w at hw
        rw [hw, extGeodesicReflection_inl, Sum.inl.injEq] at hz
        rw [← hz, geodesicReflection_geodesicReflection]
      | change polygon.vertex 2 = .inl z at hz
        change extGeodesicReflection (polygon.sideGeodesic 0) (polygon.vertex 2) = .inl w at hw
        rw [hz, extGeodesicReflection_inl, Sum.inl.injEq] at hw
        exact hw.symm

/-- Equal orbits on the closed fundamental double can differ only by the
reflection in its common side. The vertex-cycle case includes the stabilizers. -/
theorem double_orbit_eq_or_reflection {z w : ℍ}
    (hz : z ∈ orientedFundamentalPolygon) (hw : w ∈ orientedFundamentalPolygon)
    (h : orbitProjection z = orbitProjection w) : w = z ∨ w = ρ z := by
  have horb : w ∈ MulAction.orbit polygon.triangleGroup z := Quotient.exact h.symm
  rcases ((σ).mem_orbit_iff_of_mem_carrier
    (ConvexPolygon.doubleTriangleSidePairing_map_mem_triangleGroup (P := polygon))
    double_tessellation.2 hz hw).mp horb with he | ⟨i, hi, he⟩ | ⟨j, k, hj, hk, hcyc⟩
  · exact Or.inl he
  · exact Or.inr (he.symm.trans (paired_side_reflection hi))
  · exact vertex_cycle_reflection hj hk hcyc

private theorem sideZero_fixed_of_both {z : ℍ} (hz : z ∈ polygon.carrier)
    (hρz : ρ z ∈ polygon.carrier) : ρ z = z := by
  have h₁ := polygon.carrier_subset_closure_leftHalfPlane 0 hz
  have h₂ := polygon.carrier_subset_closure_leftHalfPlane 0 hρz
  rw [mem_closure_leftHalfPlane_iff] at h₁ h₂
  rw [geodesicReflection_apply, inv_smul_smul, imaginaryAxisReflection_re] at h₂
  apply (geodesicReflection_apply_eq_self_iff _ _).mpr
  rw [mem_range_geodesicLine_iff]
  linarith only [h₁, h₂]

theorem orbit_injOn_closed_reflected : InjOn orbitProjection (closure reflectedRegion) := by
  rw [closure_reflectedRegion_eq]
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
  have hz' : ρ z ∈ orientedFundamentalPolygon := by
    rw [orientedFundamentalPolygon_eq_union]
    exact Or.inr ⟨z, hz, rfl⟩
  have hw' : ρ w ∈ orientedFundamentalPolygon := by
    rw [orientedFundamentalPolygon_eq_union]
    exact Or.inr ⟨w, hw, rfl⟩
  have he := (orbit_mirror_eq_sideZero z).symm.trans (h.trans (orbit_mirror_eq_sideZero w))
  apply congrArg mirror
  rcases double_orbit_eq_or_reflection hz' hw' he with he | he
  · exact (ρ).injective he.symm
  · rw [geodesicReflection_geodesicReflection] at he
    have hfix := sideZero_fixed_of_both hw (he.symm ▸ hz)
    exact he.symm.trans hfix

/-- The physical marked coordinates distinguish all points of this one closed triangle. -/
theorem coordinates_injOn_closed_reflected (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) :
    InjOn (SphereGeneratorAction.coordinates ∘ OctagonMarkedInterior.point G F)
      (closure OctagonTriangleInteriors.reflectedRegion) :=
  fun _ hz _ hw h => orbit_injOn_closed_reflected hz hw
    (OctagonMarkedInterior.orbit_eq_of_coordinates G F h)

/-- The closed chamber in the signed spherical coordinate order (Z,X,Y). -/
def sphericalChamber : Set V := {x | x ∈ OctagonTrialFold.closedChamber ∧ radiusSq x = 1}

private def openSphere : Set V := {x | x ∈ chamber ∧ radiusSq x = 1}

private theorem radiusSq_continuous : Continuous radiusSq := by
  change Continuous (fun x : V => ∑ i : Fin 3, x i ^ 2)
  simp only [Fin.sum_univ_three]
  fun_prop

private theorem normSq_reordered (v : SphereMarking.Ambient) :
    radiusSq ![v 2, v 0, v 1] = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [radiusSq, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

private theorem coordinates_unit (p : Space) : radiusSq (coord p) = 1 := by
  rw [SphereGeneratorAction.coordinates, normSq_reordered,
    mem_sphere_zero_iff_norm.mp (SphereMarking.surface p).property, one_pow]

private theorem exists_coordinates_of_unit {x : V} (hx : radiusSq x = 1) :
    ∃ p : Space, coord p = x := by
  let v : SphereMarking.Ambient := WithLp.toLp 2 ![x 1, x 2, x 0]
  have hv : radiusSq ![v 2, v 0, v 1] = radiusSq x := congrArg radiusSq (by
    funext i
    fin_cases i <;> rfl)
  have hn : ‖v‖ = 1 := by
    rw [normSq_reordered, hx] at hv
    nlinarith [norm_nonneg v]
  let q : SphereMarking.Sphere := ⟨v, mem_sphere_zero_iff_norm.mpr hn⟩
  obtain ⟨p, hp⟩ := SpectralTrace.BolzaTriangleGeometrySphereAction.branch_surjective
    (SphereMarking.lineHomeomorph.symm q)
  refine ⟨p, ?_⟩
  have hs : SphereMarking.surface p = q := by
    rw [SphereMarking.surface, hp, Homeomorph.apply_symm_apply]
  rw [SphereGeneratorAction.coordinates, hs]
  funext i
  fin_cases i <;> rfl

private theorem exists_first_sheet_coordinates {x : V} (hx : x ∈ openSphere) :
    ∃ y : (C).source, coord (y : Space) = x := by
  obtain ⟨p, hp⟩ := exists_coordinates_of_unit hx.2
  have hc : coord p ∈ chamber := hp.symm ▸ hx.1
  rcases GluedCurve.point_cases p with ⟨a, rfl⟩ | rfl
  · rw [NativeChamberFirstSheet.first_coordinates] at hc
    let u : ℂ := a.val.1
    have hu : u ∈ ThinPartChamberTopology.domain :=
      (NativeChamberFirstSheet.domain_chamber u).mpr hc
    let w := ThinPartRealModel.coordinates u
    have hw : w ∈ (C).target := by
      rw [ThinPartPromotedSheets.charts_target]
      exact mem_image_of_mem _ hu
    refine ⟨⟨(C).symm w, (C).map_target hw⟩, ?_⟩
    change coord ((C).symm w) = x
    rw [← hp, ThinPartPromotedSheets.charts_inverse, ContinuousLinearEquiv.symm_apply_apply]
    let b := ThinPartChamberSheets.parameter false u
    change coord (inclusion false (NativeChamberSheetChart.toCurve b)) =
      coord (inclusion false a)
    rw [NativeChamberFirstSheet.first_coordinates, NativeChamberFirstSheet.first_coordinates]
    have hparameter := ThinPartChamberSheets.parameter_val false u hu
    have hb := congrArg (fun q : ℂ × ℂ => q.1) hparameter
    have hb' : b.val.1 = u := hb
    change ![BranchTrial.sphereZ b.val.1, BranchTrial.sphereX b.val.1, BranchTrial.sphereY b.val.1] = _
    rw [hb']
  · exact (NativeChamberFirstSheet.infinity_not_chamber hc).elim

variable (G : Geometry) {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))

abbrev CenterMark : Prop :=
  BranchProjection.branch (F.homeomorph (pOct center)) = ((0 : ℂ) : OnePoint ℂ)

abbrev MidpointMark : Prop :=
  BranchProjection.branch (F.homeomorph (pOct midpoint)) = ((1 : ℂ) : OnePoint ℂ)

private theorem coordinates_continuous : Continuous (coord ∘ point G F) :=
  (continuous_pi VectorTrial.coordinate_continuous).comp (OctagonMarkedInterior.point_continuous G F)

private theorem image_open_eq (hc : CenterMark F) (hm : MidpointMark F) :
    (coord ∘ point G F) '' reflectedRegion = openSphere := by
  obtain ⟨a, ha, hsign⟩ := OctagonReflectedAnchor.exists_anchor G F hm
  have hmark := (ThinPartCoordinateChambers.chamber_iff _).mpr hsign
  have hmap := OctagonMarkedSheet.mapsTo_marked_chamber G F hc hm ha hmark
  obtain ⟨e, _, hcoord, H, hH⟩ :=
    OctagonFirstSheetFromMarks.exists_developing_homeomorph G F hc hm
  apply subset_antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨hmap hz, coordinates_unit _⟩
  · intro x hx
    obtain ⟨y, hy⟩ := exists_first_sheet_coordinates hx
    obtain ⟨z, rfl⟩ := H.surjective y
    refine ⟨z.val, z.property, ?_⟩
    rw [Function.comp_apply, ← hcoord z.val, ← hH z]
    exact hy

private def normalize (x : V) : V := (Real.sqrt (radiusSq x))⁻¹ • x

private theorem normalize_unit {x : V} (hx : 0 < radiusSq x) : radiusSq (normalize x) = 1 := by
  have hn := Real.sqrt_pos.mpr hx
  change (∑ i : Fin 3, ((Real.sqrt (radiusSq x))⁻¹ * x i) ^ 2) = 1
  simp only [mul_pow, ← Finset.mul_sum, inv_pow, Real.sq_sqrt hx.le]
  change (radiusSq x)⁻¹ * radiusSq x = 1
  exact inv_mul_cancel₀ hx.ne'

private theorem normalize_continuousAt {x : V} (hx : radiusSq x = 1) :
    ContinuousAt normalize x := by
  exact (((Real.continuous_sqrt.comp radiusSq_continuous).continuousAt).inv₀
    (by simp [hx])).smul continuousAt_id

private theorem radiusSq_pos_of_pos {x : V} {i : Fin 3} (h : 0 < x i) :
    0 < radiusSq x := by
  unfold radiusSq
  exact lt_of_lt_of_le (sq_pos_of_pos h)
    (Finset.single_le_sum (f := fun j : Fin 3 => x j ^ 2)
      (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))

private theorem normalized_perturbation_closure {x : V} (hx : radiusSq x = 1) (v : V)
    {S : Set V} (hperturb : ∀ t : ℝ, 0 < t → normalize (x + t • v) ∈ S) :
    x ∈ closure S := by
  let path (t : ℝ) := x + t • v
  have hpath : Continuous path := by unfold path; fun_prop
  have hzero : path 0 = x := by simp [path]
  have hn : ContinuousAt normalize (path 0) :=
    normalize_continuousAt (hzero.symm ▸ hx)
  have hcont : ContinuousWithinAt (normalize ∘ path) (Ioi (0 : ℝ)) (0 : ℝ) :=
    (hn.comp hpath.continuousAt).continuousWithinAt
  have hbase : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by
    simpa only [closure_Ioi] using (Set.mem_Ici.mpr (le_refl (0 : ℝ)))
  have hmaps : MapsTo (normalize ∘ path) (Ioi (0 : ℝ)) S :=
    fun t ht => hperturb t ht
  have hlim := hcont.mem_closure hbase hmaps
  simpa only [Function.comp_apply, hzero, normalize, hx, Real.sqrt_one, inv_one, one_smul] using hlim

private theorem closure_openSphere : closure openSphere = sphericalChamber := by
  apply subset_antisymm
  · apply closure_minimal
    · intro x hx
      exact ⟨⟨fun i => (hx.1.1 i).le, hx.1.2.antitone⟩, hx.2⟩
    · exact OctagonTrialFold.closedChamber_isClosed.inter
        (isClosed_eq radiusSq_continuous continuous_const)
  · intro x hx
    let v : V := ![3, 2, 1]
    apply normalized_perturbation_closure hx.2 v
    intro t ht
    let y := x + t • v
    have hy₂ : 0 < y 2 := by
      change 0 < x 2 + t * 1
      linarith [hx.1.1 2]
    have hy₁₂ : y 2 < y 1 := by
      change x 2 + t * 1 < x 1 + t * 2
      linarith [hx.1.2 (show (1 : Fin 3) ≤ 2 by norm_num)]
    have hy₀₁ : y 1 < y 0 := by
      change x 1 + t * 2 < x 0 + t * 3
      linarith [hx.1.2 (show (0 : Fin 3) ≤ 1 by norm_num)]
    have hr := radiusSq_pos_of_pos hy₂
    have hs := inv_pos.mpr (Real.sqrt_pos.mpr hr)
    refine ⟨(ThinPartCoordinateChambers.chamber_iff _).mpr ?_, normalize_unit hr⟩
    exact ⟨mul_pos hs hy₂, mul_lt_mul_of_pos_left hy₁₂ hs, mul_lt_mul_of_pos_left hy₀₁ hs⟩

theorem coordinates_image_closed (hc : CenterMark F) (hm : MidpointMark F) :
    (coord ∘ point G F) '' closure reflectedRegion = sphericalChamber := by
  rw [image_closure_of_isCompact OctagonReflectedClosure.closure_compact
    (coordinates_continuous G F).continuousOn, image_open_eq G F hc hm, closure_openSphere]

/-- The compact restriction of the literal marked coordinate map is a
homeomorphism, including the three mirrors and all their endpoints. -/
def closedHomeomorph (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N))
    (hc : CenterMark F) (hm : MidpointMark F) :
    (closure reflectedRegion) ≃ₜ sphericalChamber := by
  letI chamberCompact : CompactSpace (closure reflectedRegion) :=
    isCompact_iff_compactSpace.mp OctagonReflectedClosure.closure_compact
  have hi := coordinates_image_closed G F hc hm
  have hb : BijOn (coord ∘ point G F) (closure reflectedRegion) sphericalChamber :=
    ⟨image_subset_iff.mp hi.le, coordinates_injOn_closed_reflected G F, hi.ge⟩
  let e : (closure reflectedRegion) ≃ sphericalChamber :=
    Set.BijOn.equiv (coord ∘ point G F) hb
  have hcont : Continuous (e : closure reflectedRegion → sphericalChamber) :=
    (coordinates_continuous G F).continuousOn.mapsToRestrict hb.mapsTo
  exact Continuous.homeoOfEquivCompactToT2 (f := e) hcont

theorem closedHomeomorph_apply (hc : CenterMark F) (hm : MidpointMark F)
    (z : closure reflectedRegion) :
    (closedHomeomorph G F hc hm z : V) = coord (point G F z.val) := rfl

/-- Inverse readout into the same vertex-axis Klein coordinates as the
open branch. It is defined at the boundary as well. -/
def closedReadout (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N))
    (hc : CenterMark F) (hm : MidpointMark F) (x : sphericalChamber) : Plane :=
  KleinOctagonMirrors.coordinates (mirror ((closedHomeomorph G F hc hm).symm x).val)

private theorem readout_d_pos (hc : CenterMark F) (hm : MidpointMark F)
    (x : sphericalChamber) :
    0 < PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity.d (closedReadout G F hc hm x) := by
  let z := mirror ((closedHomeomorph G F hc hm).symm x).val
  have h := PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity.project_d_pos z
  let p := PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity.project z
  change 0 < 1 - p.2 * p.2 - p.1 * p.1
  change 0 < 1 - p.1 * p.1 - p.2 * p.2 at h
  linarith only [h]

theorem closedReadout_continuous (hc : CenterMark F) (hm : MidpointMark F) :
    Continuous (closedReadout G F hc hm) := by
  have hK : Continuous KleinOctagonMirrors.coordinates := by
    have hn := Complex.continuous_normSq.comp UpperHalfPlane.continuous_coe
    have hd : Continuous (fun z : ℍ => Complex.normSq (z : ℂ) + 1) :=
      hn.add continuous_const
    have hden (z : ℍ) : Complex.normSq (z : ℂ) + 1 ≠ 0 :=
      (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg (z : ℂ)) zero_lt_one).ne'
    have h₁ : Continuous (fun z : ℍ => (Complex.normSq (z : ℂ) - 1) /
        (Complex.normSq (z : ℂ) + 1)) := (hn.sub continuous_const).div hd hden
    have h₂ : Continuous (fun z : ℍ => 2 * z.re / (Complex.normSq (z : ℂ) + 1)) :=
      (continuous_const.mul UpperHalfPlane.continuous_re).div hd hden
    exact (h₁.prodMk h₂).congr fun z => (KleinOctagonMirrors.coordinates_eq z).symm
  have hM : Continuous mirror :=
    imaginaryAxisReflection.continuous.congr fun z => (mirror_eq_axis z).symm
  exact hK.comp (hM.comp (continuous_subtypeVal.comp (closedHomeomorph G F hc hm).symm.continuous))

private theorem reflectedLift_mem {p : Plane} (hp : p ∈ KleinOctagonSquare.triangle) :
    OctagonKleinCayley.reflectedLift p (KleinOctagonMirrorBijection.triangle_d_pos hp) ∈
      reflectedRegion := by
  apply (OctagonTriangleInteriors.mem_reflectedRegion_iff _).mpr
  apply (KleinOctagonMirrors.mem_region_iff _).mpr
  rwa [OctagonKleinCayley.coordinates_reflectedLift]

/-- The closed readout returns the literal parameter on the open first sheet. -/
theorem closedReadout_open (hc : CenterMark F) (hm : MidpointMark F)
    (e : ℍ ≃ᵢ ℍ) (he : ∀ z, coord (point G F (e z)) = coord (point G F z))
    (H : reflectedRegion ≃ₜ (C).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = point G F (e z))
    {p : Plane} (hp : p ∈ KleinOctagonSquare.triangle) (x : sphericalChamber)
    (hx : x.val = coord ((C).symm (OctagonTriangleReadout.readout H p))) :
    closedReadout G F hc hm x = p := by
  let z : closure reflectedRegion :=
    ⟨OctagonKleinCayley.reflectedLift p (KleinOctagonMirrorBijection.triangle_d_pos hp),
      subset_closure (reflectedLift_mem hp)⟩
  have hz : closedHomeomorph G F hc hm z = x := by
    apply Subtype.ext
    rw [closedHomeomorph_apply, hx, OctagonTriangleReadout.inverse_readout G F e H hH hp, he]
  rw [closedReadout, ← hz, Homeomorph.symm_apply_apply]
  exact OctagonKleinCayley.coordinates_reflectedLift p
    (KleinOctagonMirrorBijection.triangle_d_pos hp)

/-- The three arithmetic walls map to the three marked spherical faces. -/
theorem coordinates_faces (hc : CenterMark F) (hm : MidpointMark F) (z : ℍ) :
    (z.re = 0 → coord (point G F z) 2 = 0) ∧
    (2 * z.re = -(Real.sqrt 2 - 1) * (Complex.normSq (z : ℂ) - 1) →
      coord (point G F z) 1 = coord (point G F z) 2) ∧
    (Complex.normSq (z : ℂ) = R2AOctagonGenerators.MatrixBase.u →
      coord (point G F z) 0 = coord (point G F z) 1) :=
  ⟨OctagonMarkedMirrorFaces.y_zero G F hm, OctagonMarkedMirrorFaces.x_eq_y G F hm,
    OctagonMarkedMirrorFaces.z_eq_x G F hc hm⟩

private def gap (i : Fin 3) (x : V) : ℝ := ![x 0 - x 1, x 1 - x 2, x 2] i

private theorem closedChamber_of_gap_nonneg (x : V) (h : ∀ i, 0 ≤ gap i x) :
    x ∈ OctagonTrialFold.closedChamber := by
  have h₀ : x 1 ≤ x 0 := sub_nonneg.mp (h 0 : 0 ≤ x 0 - x 1)
  have h₁ : x 2 ≤ x 1 := sub_nonneg.mp (h 1 : 0 ≤ x 1 - x 2)
  have h₂ : 0 ≤ x 2 := h 2
  constructor
  · intro i
    fin_cases i
    · exact h₂.trans (h₁.trans h₀)
    · exact h₂.trans h₁
    · exact h₂
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij <;>
      first | exact le_rfl | exact h₀ | exact h₁ | exact h₁.trans h₀

private theorem gap_nonneg {x : V} (hx : x ∈ sphericalChamber) (i : Fin 3) :
    0 ≤ gap i x := by
  fin_cases i
  · exact sub_nonneg.mpr (hx.1.2 (show (0 : Fin 3) ≤ 1 by norm_num))
  · exact sub_nonneg.mpr (hx.1.2 (show (1 : Fin 3) ≤ 2 by norm_num))
  · exact hx.1.1 2

private theorem top_pos {x : V} (hx : x ∈ sphericalChamber) : 0 < x 0 := by
  refine lt_of_le_of_ne (hx.1.1 0) fun h => ?_
  have h₁ : x 1 = 0 := le_antisymm
    ((hx.1.2 (show (0 : Fin 3) ≤ 1 by norm_num)).trans_eq h.symm) (hx.1.1 1)
  have h₂ : x 2 = 0 := le_antisymm
    ((hx.1.2 (show (0 : Fin 3) ≤ 2 by norm_num)).trans_eq h.symm) (hx.1.1 2)
  have hu := hx.2
  simp [radiusSq, Fin.sum_univ_three, h₁, h₂, ← h] at hu

private theorem gap_normalize (i : Fin 3) (x : V) :
    gap i (normalize x) = (Real.sqrt (radiusSq x))⁻¹ * gap i x := by
  fin_cases i <;> simp [gap, normalize, Matrix.cons_val, Pi.smul_apply, smul_eq_mul, mul_sub]

private theorem gap_add_smul (i : Fin 3) (x v : V) (t : ℝ) :
    gap i (x + t • v) = gap i x + t * gap i v := by
  fin_cases i <;> simp [gap, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

private def singleFace (i : Fin 3) : Set V :=
  {x | x ∈ sphericalChamber ∧ gap i x = 0 ∧ ∀ j, j ≠ i → 0 < gap j x}

private theorem mem_closure_singleFace {i : Fin 3} {x : V}
    (hx : x ∈ sphericalChamber) (hi : gap i x = 0) : x ∈ closure (singleFace i) := by
  let g (j : Fin 3) : ℝ := if j = i then 0 else 1
  let v : V := ![g 0 + g 1 + g 2, g 1 + g 2, g 2]
  have hv (j : Fin 3) : gap j v = g j := by
    fin_cases j <;> simp [v, gap, Matrix.cons_val] <;> ring
  have hg (j : Fin 3) : 0 ≤ g j := by unfold g; split <;> norm_num
  apply normalized_perturbation_closure hx.2 v
  intro t ht
  let y := x + t • v
  have htop : 0 < y 0 := by
    change 0 < x 0 + t * (g 0 + g 1 + g 2)
    exact add_pos_of_pos_of_nonneg (top_pos hx) (mul_nonneg ht.le
      (add_nonneg (add_nonneg (hg 0) (hg 1)) (hg 2)))
  have hr := radiusSq_pos_of_pos htop
  have hs := inv_pos.mpr (Real.sqrt_pos.mpr hr)
  have he (j : Fin 3) :
      gap j (normalize y) = (Real.sqrt (radiusSq y))⁻¹ * (gap j x + t * g j) := by
    rw [gap_normalize, gap_add_smul, hv]
  refine ⟨⟨closedChamber_of_gap_nonneg _ ?_, normalize_unit hr⟩, ?_, ?_⟩
  · intro j
    rw [he]
    exact mul_nonneg hs.le (add_nonneg (gap_nonneg hx j) (mul_nonneg ht.le (hg j)))
  · rw [he, hi]
    simp [g]
  · intro j hj
    rw [he, show g j = 1 by simp [g, hj], mul_one]
    exact mul_pos hs (add_pos_of_nonneg_of_pos (gap_nonneg hx j) ht)

local notation "u" => R2AOctagonGenerators.MatrixBase.u

private def arithmeticWall (i : Fin 3) : Set ℍ :=
  ![{z : ℍ | Complex.normSq (z : ℂ) = u},
    {z : ℍ | 2 * z.re = -(Real.sqrt 2 - 1) * (Complex.normSq (z : ℂ) - 1)},
    {z : ℍ | z.re = 0}] i

private theorem arithmeticWall_closed (i : Fin 3) : IsClosed (arithmeticWall i) := by
  have hn : Continuous (fun z : ℍ => Complex.normSq (z : ℂ)) :=
    Complex.continuous_normSq.comp UpperHalfPlane.continuous_coe
  fin_cases i
  · exact isClosed_eq hn continuous_const
  · exact isClosed_eq (continuous_const.mul UpperHalfPlane.continuous_re)
      (continuous_const.mul (hn.sub continuous_const))
  · exact isClosed_eq UpperHalfPlane.continuous_re continuous_const

private theorem gap_eq_of_wall (hc : CenterMark F) (hm : MidpointMark F)
    {z : ℍ} {i : Fin 3} (hz : z ∈ arithmeticWall i) : gap i (coord (point G F z)) = 0 := by
  obtain ⟨hy, hxy, hzx⟩ := coordinates_faces G F hc hm z
  fin_cases i
  · exact sub_eq_zero.mpr (hzx hz)
  · exact sub_eq_zero.mpr (hxy hz)
  · exact hy hz

private theorem singleFace_subset_image (hc : CenterMark F) (hm : MidpointMark F) (i : Fin 3) :
    singleFace i ⊆ (coord ∘ point G F) '' (closure reflectedRegion ∩ arithmeticWall i) := by
  intro x hx
  have him : x ∈ (coord ∘ point G F) '' closure reflectedRegion := by
    rw [coordinates_image_closed G F hc hm]
    exact hx.1
  obtain ⟨z, hz, rfl⟩ := him
  have ho : z ∉ reflectedRegion := by
    intro h
    have ho' : (coord ∘ point G F) z ∈ openSphere := by
      rw [← image_open_eq G F hc hm]
      exact mem_image_of_mem _ h
    have hpos : 0 < gap i ((coord ∘ point G F) z) := by
      have ⟨hy, hxy, hzx⟩ := (ThinPartCoordinateChambers.chamber_iff _).mp ho'.1
      fin_cases i
      · exact sub_pos.mpr hzx
      · exact sub_pos.mpr hxy
      · exact hy
    exact hpos.ne' hx.2.1
  obtain ⟨j, hj⟩ : ∃ j, z ∈ arithmeticWall j := by
    rcases OctagonReflectedClosure.wall_of_mem_closure hz ho with hy | hxy | hzx
    · exact ⟨2, hy⟩
    · exact ⟨1, hxy⟩
    · exact ⟨0, hzx⟩
  have he : j = i := by
    by_contra hn
    exact (hx.2.2 j hn).ne' (gap_eq_of_wall G F hc hm hj)
  exact ⟨z, ⟨hz, he ▸ hj⟩, rfl⟩

private theorem inverse_on_wall (hc : CenterMark F) (hm : MidpointMark F)
    (x : sphericalChamber) (i : Fin 3) (hx : gap i x.val = 0) :
    ((closedHomeomorph G F hc hm).symm x).val ∈ arithmeticWall i := by
  let K := (coord ∘ point G F) '' (closure reflectedRegion ∩ arithmeticWall i)
  have hK : IsClosed K :=
    ((OctagonReflectedClosure.closure_compact.inter_right (arithmeticWall_closed i)).image
      (coordinates_continuous G F)).isClosed
  have hxK : x.val ∈ K :=
    closure_minimal (singleFace_subset_image G F hc hm i) hK (mem_closure_singleFace x.property hx)
  obtain ⟨z, ⟨hz, hw⟩, he⟩ := hxK
  have hz' : closedHomeomorph G F hc hm ⟨z, hz⟩ = x := by
    apply Subtype.ext
    rw [closedHomeomorph_apply]
    exact he
  rw [← hz', Homeomorph.symm_apply_apply]
  exact hw

/-- The closed inverse sends each spherical face, including its vertices,
to the corresponding line of the vertex-axis Klein triangle. -/
theorem closedReadout_faces (hc : CenterMark F) (hm : MidpointMark F) (x : sphericalChamber) :
    (x.val 0 = x.val 1 → (closedReadout G F hc hm x).1 = Real.sqrt KleinOctagonSquare.chi) ∧
    (x.val 1 = x.val 2 → (closedReadout G F hc hm x).2 =
      KleinOctagonSquare.chi * (closedReadout G F hc hm x).1) ∧
    (x.val 2 = 0 → (closedReadout G F hc hm x).2 = 0) := by
  let z := ((closedHomeomorph G F hc hm).symm x).val
  have hn : Complex.normSq (mirror z : ℂ) = Complex.normSq (z : ℂ) := by
    simp only [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
      R2EOctagonBelyiSide.SectorReflection.mirror_re, R2EOctagonBelyiSide.SectorReflection.mirror_im]
    ring
  let p := KleinOctagonMirrors.coordinates (mirror z)
  change (x.val 0 = x.val 1 → p.1 = Real.sqrt KleinOctagonSquare.chi) ∧
    (x.val 1 = x.val 2 → p.2 = KleinOctagonSquare.chi * p.1) ∧
    (x.val 2 = 0 → p.2 = 0)
  simp only [p, KleinOctagonMirrors.coordinates_eq, hn,
    R2EOctagonBelyiSide.SectorReflection.mirror_re]
  constructor
  · intro he
    have hw : Complex.normSq (z : ℂ) = u :=
      inverse_on_wall G F hc hm x 0 (sub_eq_zero.mpr he)
    change (Complex.normSq (z : ℂ) - 1) / (Complex.normSq (z : ℂ) + 1) = _
    rw [hw, KleinOctagonMirrors.edge_abscissa]
  constructor
  · intro he
    have hw : 2 * z.re = -(Real.sqrt 2 - 1) * (Complex.normSq (z : ℂ) - 1) :=
      inverse_on_wall G F hc hm x 1 (sub_eq_zero.mpr he)
    change 2 * -z.re / (Complex.normSq (z : ℂ) + 1) =
      KleinOctagonSquare.chi * ((Complex.normSq (z : ℂ) - 1) / (Complex.normSq (z : ℂ) + 1))
    rw [mul_neg, hw, neg_mul, neg_neg, mul_div_assoc] <;> rfl
  · intro he
    have hw : z.re = 0 := inverse_on_wall G F hc hm x 2 he
    change 2 * -z.re / (Complex.normSq (z : ℂ) + 1) = 0
    rw [hw, neg_zero, mul_zero, zero_div]

private def trialChart (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N))
    (hc : CenterMark F) (hm : MidpointMark F) (x : V) : Plane := by
  classical
  exact if h : x ∈ sphericalChamber then closedReadout G F hc hm ⟨x, h⟩ else 0

/-- The literal trial column has closed values in order (Z,X,Y).
The fallback in the ambient space is only outside the unit chamber. -/
def closedSeed (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N))
    (hc : CenterMark F) (hm : MidpointMark F) (x : V) : V :=
  fun i => OctagonTrialColumns.column (trialChart G F hc hm x) (i + 2)

theorem closedSeed_apply (hc : CenterMark F) (hm : MidpointMark F) (x : sphericalChamber)
    (i : Fin 3) :
    closedSeed G F hc hm x.val i = OctagonTrialColumns.column (closedReadout G F hc hm x) (i + 2) := by
  simp only [closedSeed, trialChart, dif_pos x.property]

theorem closedSeed_open (hc : CenterMark F) (hm : MidpointMark F)
    (e : ℍ ≃ᵢ ℍ) (he : ∀ z, coord (point G F (e z)) = coord (point G F z))
    (H : reflectedRegion ≃ₜ (C).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = point G F (e z))
    {p : Plane} (hp : p ∈ KleinOctagonSquare.triangle) :
    let x := coord ((C).symm (OctagonTriangleReadout.readout H p))
    closedSeed G F hc hm x =
      OctagonTriangleReadout.openSeed H (fun q i => OctagonTrialColumns.column q (i + 2)) x := by
  let x := coord ((C).symm (OctagonTriangleReadout.readout H p))
  have hx : x ∈ sphericalChamber := by
    rw [← coordinates_image_closed G F hc hm]
    refine ⟨_, subset_closure (reflectedLift_mem hp), ?_⟩
    change _ = coord ((C).symm (OctagonTriangleReadout.readout H p))
    rw [OctagonTriangleReadout.inverse_readout G F e H hH hp, he] <;> rfl
  change closedSeed G F hc hm x = _
  funext i
  calc
    closedSeed G F hc hm x i =
        OctagonTrialColumns.column (closedReadout G F hc hm ⟨x, hx⟩) (i + 2) :=
      closedSeed_apply G F hc hm ⟨x, hx⟩ i
    _ = OctagonTrialColumns.column p (i + 2) :=
      congrArg (fun q => OctagonTrialColumns.column q (i + 2))
        (closedReadout_open G F hc hm e he H hH hp ⟨x, hx⟩ rfl)
    _ = OctagonTriangleReadout.openSeed H
        (fun q j => OctagonTrialColumns.column q (j + 2)) x i :=
      (congrFun (OctagonTriangleReadout.openSeed_readout H
        (fun q j => OctagonTrialColumns.column q (j + 2)) hp) i).symm

theorem closedSeed_boundaryValues (hc : CenterMark F) (hm : MidpointMark F) :
    OctagonTrialFold.BoundaryValues (closedSeed G F hc hm) := by
  apply OctagonTrialBoundary.boundaryValues_of_chart (trialChart G F hc hm)
  · intro x hx hu
    simpa only [trialChart, dif_pos (show x ∈ sphericalChamber from ⟨hx, hu⟩)] using
      readout_d_pos G F hc hm ⟨x, hx, hu⟩
  · intro x hx hu h
    simpa only [trialChart, dif_pos (show x ∈ sphericalChamber from ⟨hx, hu⟩)] using
      (closedReadout_faces G F hc hm ⟨x, hx, hu⟩).1 h
  · intro x hx hu h
    simpa only [trialChart, dif_pos (show x ∈ sphericalChamber from ⟨hx, hu⟩)] using
      (closedReadout_faces G F hc hm ⟨x, hx, hu⟩).2.1 h
  · intro x hx hu h
    simpa only [trialChart, dif_pos (show x ∈ sphericalChamber from ⟨hx, hu⟩)] using
      (closedReadout_faces G F hc hm ⟨x, hx, hu⟩).2.2 h

/-- The actual marked sphere coordinates distinguish the signed labels.
One unit point in the first label's open tile forces that label. -/
theorem label_eq_of_coordinate_actions {g k : ThinPartCoordinateChambers.Label}
    (h : ∀ p : Space, ThinPartCoordinateChambers.motion g (coord p) =
      ThinPartCoordinateChambers.motion k (coord p)) : g = k := by
  obtain ⟨x, hx, hu⟩ := ThinPartCoordinateChambers.tile_unit_nonempty g
  obtain ⟨p, rfl⟩ := exists_coordinates_of_unit hu
  have hk : ThinPartCoordinateChambers.motion k (coord p) ∈ chamber := by
    rw [← h p]
    exact hx
  exact ThinPartCoordinateChambers.chamber_unique _ g k hx hk

/-- Equality on all marked developing points determines the same label
because the analytic cover and its marking isometry are surjective. -/
theorem label_eq_of_marked_actions (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) {g k : ThinPartCoordinateChambers.Label}
    (h : ∀ z : ℍ, ThinPartCoordinateChambers.motion g (coord (point G F z)) =
      ThinPartCoordinateChambers.motion k (coord (point G F z))) : g = k := by
  apply label_eq_of_coordinate_actions
  intro p
  obtain ⟨z, rfl⟩ := T3NativeWPCover.surjective G p
  obtain ⟨w, hw⟩ := (OctagonMarkedDeveloping.comparisonIsometry G F).surjective z
  simpa only [point, hw] using h w

end Bolza.KYBall.NativeMarkedClosedChamber

#print axioms Bolza.KYBall.NativeMarkedClosedChamber.label_eq_of_coordinate_actions
#print axioms Bolza.KYBall.NativeMarkedClosedChamber.label_eq_of_marked_actions
