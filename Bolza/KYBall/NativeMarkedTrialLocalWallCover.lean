/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeMarkedTrialKleinCover
import Bolza.KYBall.NativeMarkedTrialSideRigidity

/-!
Local geometry of the actual marked Klein tiles for the weak trial equation.

The pullback of a Klein affine sign under a tile isometry is an affine sign
in the original Klein plane. This uses the distance pairing on the actual
hyperboloid, with three fixed hyperboloid vectors to read off the coefficients.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeMarkedTrialLocalWallCover

open Filter Set Topology
open scoped UpperHalfPlane
open ThinPartFermi (Plane)
open KleinOctagonSquare (chi)
open KleinOctagonMirrors (coordinates)
open NativeKleinPatch (disk disk_open coordinates_mem_disk upperPoint_coordinates)
open NativeKleinMetric (upperPoint coordinates_upperPoint)
open OctagonTriangleInteriors (reflectedRegion)
open NativeMarkedTrialSideRigidity (Face referenceFace)
open NativeMarkedTrialTessellation (TileIndex tile tileIsometry)
open NativeMarkedTrialKleinCover (kleinTile kleinOpenTile kleinTile_closed kleinOpenTile_open
  closure_kleinOpenTile kleinTiles_cover kleinTiles_finite_near)

open HyperbolicPolygons.Coordinates (Vec coord form form_coord coord_time_pos coord_point)

/-- The affine function is positive on the inward side of its zero line. -/
structure Wall where
  a : ℝ
  b : ℝ
  c : ℝ

def Wall.value (w : Wall) (p : Plane) : ℝ := w.a * p.1 + w.b * p.2 + w.c

private theorem Wall.continuous_value (w : Wall) : Continuous w.value :=
  ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).add
    continuous_const

/-- The axis, midpoint circle and oblique mirror in the reflected Klein coordinates. -/
def referenceWall : Face → Wall
  | .axis => ⟨0, -1, 0⟩
  | .circular => ⟨-1, 0, Real.sqrt chi⟩
  | .oblique => ⟨chi, 1, 0⟩

/-- The three exceptions are the pairwise intersections of the exact reference walls. -/
def referenceVertices : Set Plane :=
  {(0, 0), (Real.sqrt chi, 0), (Real.sqrt chi, -(chi * Real.sqrt chi))}

private theorem chi_pos : 0 < chi := by
  unfold chi
  exact sub_pos.mpr ((Real.lt_sqrt (by norm_num)).mpr (by norm_num))

private theorem chi_lt_half : chi < 1 / 2 := by
  have hs : Real.sqrt 2 < (3 : ℝ) / 2 :=
    (sq_lt_sq₀ (Real.sqrt_nonneg 2) (by norm_num)).mp (by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num)
  unfold chi
  linarith only [hs]

private theorem coordinates_mirror (z : ℍ) :
    coordinates (R2EOctagonBelyiSide.SectorReflection.mirror z) =
      ((coordinates z).1, -(coordinates z).2) := by
  have hn : Complex.normSq (R2EOctagonBelyiSide.SectorReflection.mirror z : ℂ) =
      Complex.normSq (z : ℂ) := by
    simp only [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
      R2EOctagonBelyiSide.SectorReflection.mirror_re,
      R2EOctagonBelyiSide.SectorReflection.mirror_im]
    ring
  rw [KleinOctagonMirrors.coordinates_eq (R2EOctagonBelyiSide.SectorReflection.mirror z),
    KleinOctagonMirrors.coordinates_eq z, hn,
    R2EOctagonBelyiSide.SectorReflection.mirror_re]
  simp only [mul_neg, neg_div]

theorem mem_reflectedRegion_iff (z : ℍ) :
    z ∈ reflectedRegion ↔ ∀ f, 0 < (referenceWall f).value (coordinates z) := by
  rw [OctagonTriangleInteriors.mem_reflectedRegion_iff, KleinOctagonMirrors.mem_region_iff,
    coordinates_mirror]
  change (0 < (coordinates z).1 ∧ (coordinates z).1 < Real.sqrt chi ∧
    0 < -(coordinates z).2 ∧ -(coordinates z).2 < chi * (coordinates z).1) ↔ _
  constructor
  · intro h f
    cases f <;> dsimp [referenceWall, Wall.value] <;> linarith only [h.2.1, h.2.2.1, h.2.2.2]
  · intro h
    have ha := h .axis
    have hc := h .circular
    have ho := h .oblique
    dsimp [referenceWall, Wall.value] at ha hc ho
    have hx : 0 < chi * (coordinates z).1 := by linarith only [ha, ho]
    exact ⟨(mul_pos_iff_of_pos_left chi_pos).mp hx, by linarith only [hc],
      by linarith only [ha], by linarith only [ho]⟩

private theorem weak_reference_in_disk {p : Plane}
    (hp : ∀ f, 0 ≤ (referenceWall f).value p) : p ∈ disk := by
  have ha := hp .axis
  have hc := hp .circular
  have ho := hp .oblique
  dsimp [referenceWall, Wall.value] at ha hc ho
  have hx : 0 ≤ chi * p.1 := by linarith only [ha, ho]
  have hx₀ : 0 ≤ p.1 := (mul_nonneg_iff_of_pos_left chi_pos).mp hx
  have hx₁ : p.1 ≤ Real.sqrt chi := by linarith only [hc]
  have hy₀ : 0 ≤ -p.2 := by linarith only [ha]
  have hy₁ : -p.2 ≤ p.1 :=
    (show -p.2 ≤ chi * p.1 by linarith only [ho]).trans
      (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (show chi ≤ 1 by linarith only [chi_lt_half]) hx₀)
  have hx₂ : p.1 ^ 2 ≤ chi := by
    rw [← Real.sq_sqrt chi_pos.le]
    exact (sq_le_sq₀ hx₀ (Real.sqrt_nonneg _)).mpr hx₁
  have hy₂ := (sq_le_sq₀ hy₀ hx₀).mpr hy₁
  change 0 < 1 - p.1 * p.1 - p.2 * p.2
  nlinarith only [hx₂, hy₂, chi_lt_half]

private theorem strict_reference_nonempty :
    ∃ p : Plane, ∀ f, 0 < (referenceWall f).value p := by
  let s := Real.sqrt chi
  have hs : 0 < s := Real.sqrt_pos.mpr chi_pos
  have hcs : 0 < chi * s := mul_pos chi_pos hs
  refine ⟨(s / 2, -(chi * s / 4)), fun f => ?_⟩
  cases f <;> dsimp [referenceWall, Wall.value] <;> linarith only [hs, hcs]

private theorem mem_image_reflectedRegion {p : Plane} :
    p ∈ coordinates '' reflectedRegion ↔ ∀ f, 0 < (referenceWall f).value p := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (mem_reflectedRegion_iff z).mp hz
  · intro hp
    have hd := weak_reference_in_disk (fun f => (hp f).le)
    have he := coordinates_upperPoint hd
    exact ⟨upperPoint p, (mem_reflectedRegion_iff _).mpr (by rwa [he]), he⟩

private theorem exists_pos_mem_nhds {T : Set ℝ} (hT : T ∈ 𝓝 (0 : ℝ)) :
    ∃ t ∈ T, 0 < t := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hT
  refine ⟨r / 2, hsub ?_, half_pos hr⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
  linarith only [hr]

private theorem closure_image_reflectedRegion :
    closure (coordinates '' reflectedRegion) = {p | ∀ f, 0 ≤ (referenceWall f).value p} := by
  apply Subset.antisymm
  · intro p hp f
    exact closure_minimal (fun q hq => ((mem_image_reflectedRegion.mp hq) f).le)
      (isClosed_le continuous_const (referenceWall f).continuous_value) hp
  · intro p hp
    obtain ⟨q, hq⟩ := strict_reference_nonempty
    apply mem_closure_iff_nhds.mpr
    intro N hN
    let path (t : ℝ) : Plane := (1 - t) • p + t • q
    have hcont : Continuous path := by
      dsimp only [path]
      fun_prop
    have hzero : path 0 = p := by simp [path]
    have hN' : N ∈ 𝓝 (path 0) := by rwa [hzero]
    have hpre : path ⁻¹' N ∈ 𝓝 (0 : ℝ) := hcont.continuousAt hN'
    obtain ⟨t, ht, ht₀⟩ := exists_pos_mem_nhds
      (Filter.inter_mem hpre (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
    refine ⟨path t, ht.1, mem_image_reflectedRegion.mpr fun f => ?_⟩
    have he : (referenceWall f).value (path t) =
        (1 - t) * (referenceWall f).value p + t * (referenceWall f).value q := by
      simp only [Wall.value, path, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      ring
    rw [he]
    have ht₁ : t < 1 := ht.2
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht₁.le) (hp f))
      (mul_pos ht₀ (hq f))

theorem mem_reflectedClosure_iff (z : ℍ) :
    z ∈ closure reflectedRegion ↔ ∀ f, 0 ≤ (referenceWall f).value (coordinates z) := by
  have h := image_closure_of_isCompact OctagonReflectedClosure.closure_compact
    NativeKleinPatch.coordinates_continuous.continuousOn
  rw [closure_image_reflectedRegion] at h
  constructor
  · intro hz
    have hz' : coordinates z ∈ coordinates '' closure reflectedRegion := ⟨z, hz, rfl⟩
    rw [h] at hz'
    exact hz'
  · intro hz
    have hz' : coordinates z ∈ coordinates '' closure reflectedRegion := by
      rw [h]
      exact hz
    obtain ⟨v, hv, he⟩ := hz'
    have hvz := congrArg upperPoint he
    rw [upperPoint_coordinates, upperPoint_coordinates] at hvz
    exact hvz ▸ hv

private theorem reference_value_scale (f : Face) (z : ℍ) :
    (Complex.normSq (z : ℂ) + 1) * (referenceWall f).value (coordinates z) =
      match f with
      | .axis => -(2 * z.re)
      | .circular =>
        (Real.sqrt chi - 1) * Complex.normSq (z : ℂ) + Real.sqrt chi + 1
      | .oblique => chi * (Complex.normSq (z : ℂ) - 1) + 2 * z.re := by
  have hn : 0 < Complex.normSq (z : ℂ) + 1 :=
    add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) zero_lt_one
  rw [KleinOctagonMirrors.coordinates_eq]
  cases f <;> dsimp [referenceWall, Wall.value] <;> field_simp [hn.ne'] <;> ring

/-- The zero lines are the very same faces used by the side-rigidity proof. -/
theorem mem_referenceFace_iff (f : Face) (z : ℍ) :
    z ∈ referenceFace f ↔ z ∈ closure reflectedRegion ∧
      (referenceWall f).value (coordinates z) = 0 := by
  let n := Complex.normSq (z : ℂ)
  have hn : 0 < n + 1 := add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) zero_lt_one
  have hzero : (referenceWall f).value (coordinates z) = 0 ↔
      (n + 1) * (referenceWall f).value (coordinates z) = 0 := by
    rw [mul_eq_zero, or_iff_right hn.ne']
  unfold referenceFace
  change (z ∈ closure reflectedRegion ∧ _) ↔ (z ∈ closure reflectedRegion ∧ _)
  rw [hzero, reference_value_scale]
  apply and_congr_right
  intro _
  cases f with
  | axis =>
      change z.re = 0 ↔ -(2 * z.re) = 0
      constructor <;> intro h <;> linarith only [h]
  | circular =>
      let u := R2AOctagonGenerators.MatrixBase.u
      change n = u ↔ (Real.sqrt chi - 1) * n + Real.sqrt chi + 1 = 0
      have hu : 0 < u + 1 := by linarith only [R2EOctagonBelyiSide.Points.one_lt_u]
      rw [← KleinOctagonMirrors.edge_abscissa]
      have he : (((u - 1) / (u + 1)) - 1) * n + (u - 1) / (u + 1) + 1 =
          (2 * (u - n)) / (u + 1) := by field_simp [hu.ne'] <;> ring
      rw [he, div_eq_zero_iff, or_iff_left hu.ne']
      constructor <;> intro h <;> linarith only [h]
  | oblique =>
      change 2 * z.re = -chi * (n - 1) ↔ chi * (n - 1) + 2 * z.re = 0
      constructor <;> intro h <;> linarith only [h]

private theorem mem_referenceVertices_of_two_walls {p : Plane} {f g : Face} (hne : f ≠ g)
    (hf : (referenceWall f).value p = 0) (hg : (referenceWall g).value p = 0) :
    p ∈ referenceVertices := by
  have axis_oblique (ha : (referenceWall .axis).value p = 0)
      (ho : (referenceWall .oblique).value p = 0) : p ∈ referenceVertices := by
    dsimp [referenceWall, Wall.value] at ha ho
    have hy : p.2 = 0 := by linarith only [ha]
    have hx : chi * p.1 = 0 := by linarith only [ho, hy]
    exact Or.inl (Prod.ext ((mul_eq_zero.mp hx).resolve_left chi_pos.ne') hy)
  have axis_circular (ha : (referenceWall .axis).value p = 0)
      (hc : (referenceWall .circular).value p = 0) : p ∈ referenceVertices := by
    dsimp [referenceWall, Wall.value] at ha hc
    exact Or.inr (Or.inl (Prod.ext (by linarith only [hc]) (by linarith only [ha])))
  have circular_oblique (hc : (referenceWall .circular).value p = 0)
      (ho : (referenceWall .oblique).value p = 0) : p ∈ referenceVertices := by
    dsimp [referenceWall, Wall.value] at hc ho
    have hx : p.1 = Real.sqrt chi := by linarith only [hc]
    rw [hx] at ho
    exact Or.inr (Or.inr (Prod.ext hx (by linarith only [ho])))
  cases f <;> cases g
  all_goals first
    | exact (hne rfl).elim
    | exact axis_oblique hf hg
    | exact axis_oblique hg hf
    | exact axis_circular hf hg
    | exact axis_circular hg hf
    | exact circular_oblique hf hg
    | exact circular_oblique hg hf

/-- These are exactly the intersections of two distinct reference lines. -/
theorem mem_referenceVertices_iff (p : Plane) :
    p ∈ referenceVertices ↔
      ∃ f g : Face, f ≠ g ∧ (referenceWall f).value p = 0 ∧
        (referenceWall g).value p = 0 := by
  constructor
  · intro hp
    change p = (0, 0) ∨ p = (Real.sqrt chi, 0) ∨
      p = (Real.sqrt chi, -(chi * Real.sqrt chi)) at hp
    rcases hp with h | h | h
    · subst p
      refine ⟨.axis, .oblique, ?_, ?_, ?_⟩
      · intro he
        cases he
      · simp [referenceWall, Wall.value]
      · simp [referenceWall, Wall.value]
    · subst p
      refine ⟨.axis, .circular, ?_, ?_, ?_⟩
      · intro he
        cases he
      · simp [referenceWall, Wall.value]
      · simp [referenceWall, Wall.value]
    · subst p
      refine ⟨.circular, .oblique, ?_, ?_, ?_⟩
      · intro he
        cases he
      · simp [referenceWall, Wall.value]
      · simp [referenceWall, Wall.value]
  · rintro ⟨f, g, hne, hf, hg⟩
    exact mem_referenceVertices_of_two_walls hne hf hg

/-- The actual images of the three reference vertices for the indexed tile. -/
def kleinVertices (i : TileIndex) : Set Plane :=
  coordinates '' (tileIsometry i '' (upperPoint '' referenceVertices))

private theorem referenceVertices_weak {p : Plane} (hp : p ∈ referenceVertices) :
    ∀ f, 0 ≤ (referenceWall f).value p := by
  change p = (0, 0) ∨ p = (Real.sqrt chi, 0) ∨
    p = (Real.sqrt chi, -(chi * Real.sqrt chi)) at hp
  have hc := mul_nonneg chi_pos.le (Real.sqrt_nonneg chi)
  intro f
  rcases hp with h | h | h <;> subst p <;> cases f <;>
    simp [referenceWall, Wall.value, hc, Real.sqrt_nonneg]

/-- Each listed vertex belongs to the corresponding actual closed tile. -/
theorem kleinVertices_subset (i : TileIndex) : kleinVertices i ⊆ kleinTile i := by
  rintro _ ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
  have hv' := referenceVertices_weak hv
  have hz : upperPoint v ∈ closure reflectedRegion := by
    rw [mem_reflectedClosure_iff, coordinates_upperPoint (weak_reference_in_disk hv')]
    exact hv'
  exact ⟨tileIsometry i (upperPoint v), ⟨upperPoint v, hz, rfl⟩, rfl⟩

private theorem mem_moved_iff (J : ℍ ≃ᵢ ℍ) (S : Set ℍ) {p : Plane} (hp : p ∈ disk) :
    p ∈ coordinates '' (J '' S) ↔ J.symm (upperPoint p) ∈ S := by
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simpa only [upperPoint_coordinates, IsometryEquiv.symm_apply_apply] using hv
  · intro h
    exact ⟨upperPoint p, ⟨J.symm (upperPoint p), h, J.apply_symm_apply _⟩,
      coordinates_upperPoint hp⟩

private theorem eq_zero_of_not_open {z : ℍ} (hz : z ∈ closure reflectedRegion)
    (ho : z ∉ reflectedRegion) (hv : coordinates z ∉ referenceVertices) :
    ∃ f : Face, (referenceWall f).value (coordinates z) = 0 ∧
      ∀ g : Face, g ≠ f → 0 < (referenceWall g).value (coordinates z) := by
  classical
  have hweak := (mem_reflectedClosure_iff z).mp hz
  rw [mem_reflectedRegion_iff, not_forall] at ho
  obtain ⟨f, hf⟩ := ho
  have he := le_antisymm (le_of_not_gt hf) (hweak f)
  exact ⟨f, he, fun g hne => lt_of_le_of_ne (hweak g)
    (fun hh => hv (mem_referenceVertices_of_two_walls hne hh.symm he))⟩

/-- In a small ball in the disk, no closed tile appears unless it contains the center. -/
theorem only_incident_near {p : Plane} (hp : p ∈ disk) :
    ∃ r > 0, Metric.ball p r ⊆ disk ∧
      ∀ i, (kleinTile i ∩ Metric.ball p r).Nonempty ↔ p ∈ kleinTile i := by
  obtain ⟨S, hS, hfin⟩ := kleinTiles_finite_near hp
  let K := {i | (kleinTile i ∩ S).Nonempty}
  let J := {i | p ∈ kleinTile i}
  let outside := ⋃ i ∈ K \ J, kleinTile i
  have houtside : IsClosed outside :=
    (hfin.subset (show K \ J ⊆ K from sdiff_subset)).isClosed_biUnion
      (fun i _ => kleinTile_closed i)
  have hpo : p ∈ outsideᶜ := by
    intro he
    obtain ⟨i, hi⟩ := mem_iUnion.mp he
    obtain ⟨hiKJ, hip⟩ := mem_iUnion.mp hi
    exact hiKJ.2 hip
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (disk_open.mem_nhds hp)
      (Filter.inter_mem hS (houtside.isOpen_compl.mem_nhds hpo)))
  refine ⟨r, hr, fun _ hq => (hsub hq).1, fun i => ⟨?_, ?_⟩⟩
  · rintro ⟨q, hqi, hq⟩
    by_contra hn
    exact (hsub hq).2.2
      (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨⟨⟨q, hqi, (hsub hq).2.1⟩, hn⟩, hqi⟩⟩)
  · intro hi
    exact ⟨p, hi, Metric.mem_ball_self hr⟩

private def Wall.normal (w : Wall) : Vec := (w.b, w.a, -w.c)

private def Wall.fromNormal (v : Vec) : Wall := ⟨v.2.1, v.1, -v.2.2⟩

private theorem time_mul_value (z : ℍ) (w : Wall) :
    (coord z).2.2 * w.value (coordinates z) = form (coord z) w.normal := by
  change (coord z).2.2 *
      (w.a * ((coord z).2.1 / (coord z).2.2) +
      w.b * ((coord z).1 / (coord z).2.2) + w.c) = _
  dsimp only [Wall.normal, form]
  field_simp [(coord_time_pos z).ne'] <;> ring

private def anchor0 : ℍ :=
  HyperbolicPolygons.Coordinates.point (0, 0, 1) (by norm_num [form]) (by norm_num)

private def anchorX : ℍ :=
  HyperbolicPolygons.Coordinates.point (0, 3 / 4, 5 / 4) (by norm_num [form]) (by norm_num)

private def anchorY : ℍ :=
  HyperbolicPolygons.Coordinates.point (3 / 4, 0, 5 / 4) (by norm_num [form]) (by norm_num)

private theorem normal_expansion (w : Wall) :
    w.normal = (4 * w.a / 3) • coord anchorX + (4 * w.b / 3) • coord anchorY +
      (-w.c - 5 * (w.a + w.b) / 3) • coord anchor0 := by
  simp only [anchor0, anchorX, anchorY, coord_point]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [Wall.normal, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> ring

/-- Transport uses the three distance pairings against a spanning family of
hyperboloid vectors. The positive time factors preserve all three signs. -/
def Wall.move (w : Wall) (J : ℍ ≃ᵢ ℍ) : Wall :=
  Wall.fromNormal ((4 * w.a / 3) • coord (J anchorX) + (4 * w.b / 3) • coord (J anchorY) +
    (-w.c - 5 * (w.a + w.b) / 3) • coord (J anchor0))

theorem Wall.move_value (w : Wall) (J : ℍ ≃ᵢ ℍ) (z : ℍ) :
    (coord (J z)).2.2 * (w.move J).value (coordinates (J z)) =
      (coord z).2.2 * w.value (coordinates z) := by
  rw [time_mul_value (J z) (w.move J), time_mul_value z w]
  have hn (v : Vec) : (Wall.fromNormal v).normal = v := by
    exact Prod.ext rfl (Prod.ext rfl (neg_neg _))
  have hpair (u : ℍ) : form (coord (J z)) (coord (J u)) = form (coord z) (coord u) := by
    rw [form_coord, form_coord, J.dist_eq]
  unfold Wall.move
  rw [hn]
  calc
    _ = (4 * w.a / 3) * form (coord z) (coord anchorX) +
        (4 * w.b / 3) * form (coord z) (coord anchorY) +
        (-w.c - 5 * (w.a + w.b) / 3) * form (coord z) (coord anchor0) := by
      simp only [HyperbolicPolygons.Coordinates.form_add_right,
        HyperbolicPolygons.Coordinates.form_smul_right, hpair]
    _ = _ := by
      conv_rhs => rw [normal_expansion w]
      simp only [HyperbolicPolygons.Coordinates.form_add_right,
        HyperbolicPolygons.Coordinates.form_smul_right]

/-- The three transported walls are literal affine functions in the marked plane. -/
def tileWall (i : TileIndex) (f : Face) : Wall := (referenceWall f).move (tileIsometry i)

private theorem tileWall_scale (i : TileIndex) (f : Face) {p : Plane} (hp : p ∈ disk) :
    (coord (upperPoint p)).2.2 * (tileWall i f).value p =
      (coord ((tileIsometry i).symm (upperPoint p))).2.2 *
        (referenceWall f).value (coordinates ((tileIsometry i).symm (upperPoint p))) := by
  have h := (referenceWall f).move_value (tileIsometry i)
    ((tileIsometry i).symm (upperPoint p))
  rwa [IsometryEquiv.apply_symm_apply, coordinates_upperPoint hp] at h

theorem mem_kleinOpenTile_iff (i : TileIndex) {p : Plane} (hp : p ∈ disk) :
    p ∈ kleinOpenTile i ↔ ∀ f, 0 < (tileWall i f).value p := by
  rw [kleinOpenTile, mem_moved_iff _ _ hp, mem_reflectedRegion_iff]
  apply forall_congr'
  intro f
  calc
    _ ↔ 0 < (coord ((tileIsometry i).symm (upperPoint p))).2.2 *
        (referenceWall f).value (coordinates ((tileIsometry i).symm (upperPoint p))) :=
      (mul_pos_iff_of_pos_left (coord_time_pos _)).symm
    _ ↔ 0 < (coord (upperPoint p)).2.2 * (tileWall i f).value p := by
      rw [tileWall_scale i f hp]
    _ ↔ _ := mul_pos_iff_of_pos_left (coord_time_pos _)

theorem mem_kleinTile_iff (i : TileIndex) {p : Plane} (hp : p ∈ disk) :
    p ∈ kleinTile i ↔ ∀ f, 0 ≤ (tileWall i f).value p := by
  rw [kleinTile, tile, mem_moved_iff _ _ hp, mem_reflectedClosure_iff]
  apply forall_congr'
  intro f
  calc
    _ ↔ 0 ≤ (coord ((tileIsometry i).symm (upperPoint p))).2.2 *
        (referenceWall f).value (coordinates ((tileIsometry i).symm (upperPoint p))) :=
      (mul_nonneg_iff_of_pos_left (coord_time_pos _)).symm
    _ ↔ 0 ≤ (coord (upperPoint p)).2.2 * (tileWall i f).value p := by
      rw [tileWall_scale i f hp]
    _ ↔ _ := mul_nonneg_iff_of_pos_left (coord_time_pos _)

private theorem tileWall_zero (i : TileIndex) (f : Face) {p : Plane} (hp : p ∈ disk)
    (h : (tileWall i f).value p = 0) :
    (referenceWall f).value (coordinates ((tileIsometry i).symm (upperPoint p))) = 0 := by
  have he := tileWall_scale i f hp
  rw [h, mul_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (coord_time_pos _).ne'

/-- The ambient zero line restricted to a closed tile reads back to its exact reference face. -/
theorem mem_tileFace_iff (i : TileIndex) (f : Face) {p : Plane} (hp : p ∈ disk) :
    (tileIsometry i).symm (upperPoint p) ∈ referenceFace f ↔
      p ∈ kleinTile i ∧ (tileWall i f).value p = 0 := by
  rw [mem_referenceFace_iff, kleinTile, tile, mem_moved_iff _ _ hp]
  apply and_congr_right
  intro _
  constructor
  · intro h
    have he := tileWall_scale i f hp
    rw [h, mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (coord_time_pos _).ne'
  · exact tileWall_zero i f hp

private theorem tileWall_nonconstant (i : TileIndex) (f : Face) {p : Plane}
    (h : (tileWall i f).value p = 0) : (tileWall i f).a ≠ 0 ∨ (tileWall i f).b ≠ 0 := by
  obtain ⟨q, hq⟩ := strict_reference_nonempty
  obtain ⟨z, hz, _⟩ := mem_image_reflectedRegion.mpr hq
  let v := coordinates (tileIsometry i z)
  have hv : v ∈ kleinOpenTile i := ⟨tileIsometry i z, ⟨z, hz, rfl⟩, rfl⟩
  have hpos := (mem_kleinOpenTile_iff i (coordinates_mem_disk (tileIsometry i z))).mp hv f
  by_contra! hc
  simp only [Wall.value, hc.1, hc.2, zero_mul, add_zero, zero_add] at h hpos
  exact hpos.ne' h

private theorem small_ball_other_faces (i : TileIndex) (f : Face) {p : Plane} (hp : p ∈ disk)
    (h : ∀ g : Face, g ≠ f → 0 < (tileWall i g).value p) :
    ∃ r > 0, Metric.ball p r ⊆ disk ∧
      ∀ q ∈ Metric.ball p r, ∀ g : Face, g ≠ f → 0 < (tileWall i g).value q := by
  classical
  let S (g : Face) := {q | g ≠ f → 0 < (tileWall i g).value q}
  have hS (g : Face) : S g ∈ 𝓝 p := by
    by_cases he : g = f
    · simp [S, he]
    · have hh : {q : Plane | 0 < (tileWall i g).value q} ∈ 𝓝 p :=
        (isOpen_lt continuous_const (tileWall i g).continuous_value).mem_nhds (h g he)
      simpa [S, he] using hh
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (disk_open.mem_nhds hp)
      (Filter.inter_mem (hS .axis) (Filter.inter_mem (hS .circular) (hS .oblique))))
  refine ⟨r, hr, fun _ hq => (hsub hq).1, fun q hq g => ?_⟩
  have hq' := (hsub hq).2
  cases g
  · exact hq'.1
  · exact hq'.2.1
  · exact hq'.2.2

/-- A nonvertex point of a closed tile is interior or lies on a single
straight wall in the ambient marked Klein plane. Both the closed and the
open tile are identified on the same disk neighborhood. -/
theorem tile_interior_or_wall (i : TileIndex) {p : Plane} (hi : p ∈ kleinTile i)
    (hv : p ∉ kleinVertices i) :
    p ∈ kleinOpenTile i ∨
      ∃ f : Face, ∃ r > 0, Metric.ball p r ⊆ disk ∧
        (tileWall i f).value p = 0 ∧ ((tileWall i f).a ≠ 0 ∨ (tileWall i f).b ≠ 0) ∧
        ∀ q ∈ Metric.ball p r,
          (q ∈ kleinTile i ↔ 0 ≤ (tileWall i f).value q) ∧
          (q ∈ kleinOpenTile i ↔ 0 < (tileWall i f).value q) := by
  classical
  have hp : p ∈ disk := by
    obtain ⟨z, _, rfl⟩ := hi
    exact coordinates_mem_disk z
  by_cases ho : p ∈ kleinOpenTile i
  · exact Or.inl ho
  right
  let z := (tileIsometry i).symm (upperPoint p)
  have hz : z ∈ closure reflectedRegion := (mem_moved_iff _ _ hp).mp hi
  have hzo : z ∉ reflectedRegion := fun h => ho ((mem_moved_iff _ _ hp).mpr h)
  have hzv : coordinates z ∉ referenceVertices := by
    intro h
    exact hv ((mem_moved_iff _ _ hp).mpr ⟨coordinates z, h, upperPoint_coordinates z⟩)
  obtain ⟨f, hf, hother⟩ := eq_zero_of_not_open hz hzo hzv
  have hzero : (tileWall i f).value p = 0 := by
    have he := tileWall_scale i f hp
    change (coord (upperPoint p)).2.2 * (tileWall i f).value p =
      (coord z).2.2 * (referenceWall f).value (coordinates z) at he
    rw [hf, mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (coord_time_pos _).ne'
  have hstrict (g : Face) (hne : g ≠ f) : 0 < (tileWall i g).value p :=
    lt_of_le_of_ne ((mem_kleinTile_iff i hp).mp hi g)
      (fun he => (hother g hne).ne' (tileWall_zero i g hp he.symm))
  obtain ⟨r, hr, hd, hq⟩ := small_ball_other_faces i f hp hstrict
  refine ⟨f, r, hr, hd, hzero, tileWall_nonconstant i f hzero, fun q hqr => ?_⟩
  rw [mem_kleinTile_iff i (hd hqr), mem_kleinOpenTile_iff i (hd hqr)]
  exact ⟨⟨fun h => h f, fun h g => by
    by_cases he : g = f
    · exact he.symm ▸ h
    · exact (hq q hqr g he).le⟩, ⟨fun h => h f, fun h g => by
    by_cases he : g = f
    · exact he.symm ▸ h
    · exact hq q hqr g he⟩⟩

private def Wall.direction (w : Wall) (v : Plane) : ℝ := w.a * v.1 + w.b * v.2

private theorem value_along (w : Wall) (p v : Plane) (t : ℝ) (hp : w.value p = 0) :
    w.value (p + t • v) = t * w.direction v := by
  simp only [Wall.value, Wall.direction, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hp ⊢
  linear_combination hp

private theorem exists_step_in_ball (p v : Plane) {r : ℝ} (hr : 0 < r) :
    ∃ t : ℝ, 0 < t ∧ p + t • v ∈ Metric.ball p r := by
  have hc : Continuous (fun t : ℝ => p + t • v) := by fun_prop
  have h₀ : Metric.ball p r ∈ 𝓝 (p + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using Metric.ball_mem_nhds p hr
  have h : (fun t : ℝ => p + t • v) ⁻¹' Metric.ball p r ∈ 𝓝 (0 : ℝ) :=
    hc.continuousAt h₀
  obtain ⟨t, ht, ht₀⟩ := exists_pos_mem_nhds h
  exact ⟨t, ht₀, ht⟩

private theorem norm_sq_pos (w : Wall) (hw : w.a ≠ 0 ∨ w.b ≠ 0) :
    0 < w.a ^ 2 + w.b ^ 2 := by
  rcases hw with ha | hb
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb)

private theorem exists_negative_in_ball (w : Wall) {p : Plane} (hp : w.value p = 0)
    (hw : w.a ≠ 0 ∨ w.b ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∃ q ∈ Metric.ball p r, w.value q < 0 := by
  obtain ⟨t, ht, hq⟩ := exists_step_in_ball p (-w.a, -w.b) hr
  refine ⟨_, hq, ?_⟩
  rw [value_along _ _ _ _ hp]
  apply mul_neg_of_pos_of_neg ht
  dsimp [Wall.direction]
  nlinarith only [norm_sq_pos w hw]

private theorem det_zero_of_disjoint_sides (w v : Wall) {p : Plane}
    (hwp : w.value p = 0) (hvp : v.value p = 0) {r : ℝ} (hr : 0 < r)
    (hdisj : ∀ q ∈ Metric.ball p r, 0 < w.value q → ¬ 0 < v.value q) :
    w.a * v.b - w.b * v.a = 0 := by
  by_contra hn
  let D := w.a * v.b - w.b * v.a
  let d : Plane := ((v.b - w.b) / D, (w.a - v.a) / D)
  have hw : w.direction d = 1 := by
    dsimp [Wall.direction, d]
    field_simp [show D ≠ 0 from hn] <;> dsimp [D] <;> ring
  have hv : v.direction d = 1 := by
    dsimp [Wall.direction, d]
    field_simp [show D ≠ 0 from hn] <;> dsimp [D] <;> ring
  obtain ⟨t, ht, hq⟩ := exists_step_in_ball p d hr
  exact hdisj _ hq (by rwa [value_along _ _ _ _ hwp, hw, mul_one])
    (by rwa [value_along _ _ _ _ hvp, hv, mul_one])

private theorem proportional_of_det_zero (w v : Wall) {p : Plane}
    (hwp : w.value p = 0) (hvp : v.value p = 0)
    (hw : w.a ≠ 0 ∨ w.b ≠ 0) (hD : w.a * v.b - w.b * v.a = 0) :
    ∃ m : ℝ, v.a = m * w.a ∧ v.b = m * w.b ∧ ∀ q, v.value q = m * w.value q := by
  let d := w.a ^ 2 + w.b ^ 2
  let m := (v.a * w.a + v.b * w.b) / d
  have hd : d ≠ 0 := (norm_sq_pos w hw).ne'
  have hm : m * d = v.a * w.a + v.b * w.b := div_mul_cancel₀ _ hd
  have ha : m * w.a = v.a := by
    apply mul_right_cancel₀ hd
    calc
      m * w.a * d = w.a * (v.a * w.a + v.b * w.b) := by linear_combination w.a * hm
      _ = v.a * d := by dsimp [d]; linear_combination w.b * hD
  have hb : m * w.b = v.b := by
    apply mul_right_cancel₀ hd
    calc
      m * w.b * d = w.b * (v.a * w.a + v.b * w.b) := by linear_combination w.b * hm
      _ = v.b * d := by dsimp [d]; linear_combination -w.a * hD
  have hc : v.c = m * w.c := by
    unfold Wall.value at hwp hvp
    rw [← ha, ← hb] at hvp
    linear_combination hvp - m * hwp
  exact ⟨m, ha.symm, hb.symm, fun q => by simp only [Wall.value, ← ha, ← hb, hc]; ring⟩

private theorem opposite_of_disjoint_sides (w v : Wall) {p : Plane}
    (hwp : w.value p = 0) (hvp : v.value p = 0)
    (hw : w.a ≠ 0 ∨ w.b ≠ 0) (hv : v.a ≠ 0 ∨ v.b ≠ 0) {r : ℝ} (hr : 0 < r)
    (hdisj : ∀ q ∈ Metric.ball p r, 0 < w.value q → ¬ 0 < v.value q) :
    ∃ m < 0, ∀ q, v.value q = m * w.value q := by
  obtain ⟨m, ha, hb, he⟩ := proportional_of_det_zero w v hwp hvp hw
    (det_zero_of_disjoint_sides w v hwp hvp hr hdisj)
  refine ⟨m, ?_, he⟩
  by_contra! hn
  rcases hn.lt_or_eq with hpos | hzero
  · obtain ⟨t, ht, hq⟩ := exists_step_in_ball p (w.a, w.b) hr
    have hp : 0 < w.value (p + t • (w.a, w.b)) := by
      rw [value_along _ _ _ _ hwp]
      apply mul_pos ht
      dsimp [Wall.direction]
      nlinarith only [norm_sq_pos w hw]
    exact hdisj _ hq hp (by rw [he]; exact mul_pos hpos hp)
  · rw [← hzero, zero_mul] at ha hb
    exact hv.elim (fun h => h ha) (fun h => h hb)

private theorem same_tile_of_open_closed
    (hdisj : Pairwise fun i j => Disjoint (kleinOpenTile i) (kleinOpenTile j))
    {i j : TileIndex} {p : Plane} (hi : p ∈ kleinOpenTile i) (hj : p ∈ kleinTile j) :
    i = j := by
  by_contra hne
  have hc : p ∈ closure (kleinOpenTile j) := (closure_kleinOpenTile j).symm ▸ hj
  obtain ⟨q, hqi, hqj⟩ := mem_closure_iff_nhds.mp hc _
    ((kleinOpenTile_open i).mem_nhds hi)
  exact Set.disjoint_left.mp (hdisj hne) hqi hqj

private theorem mem_opposite_signs {m x y : ℝ} (hm : m < 0) (he : y = m * x) :
    (0 ≤ y ↔ x ≤ 0) ∧ (0 < y ↔ x < 0) := by
  have hy : y = (-m) * (-x) := by rw [he]; ring
  rw [hy, mul_nonneg_iff_of_pos_left (neg_pos.mpr hm),
    mul_pos_iff_of_pos_left (neg_pos.mpr hm), neg_nonneg, neg_pos]
  exact ⟨Iff.rfl, Iff.rfl⟩

private theorem pairwise_kleinOpenTile_of_upstream
    (hdisj : ∀ {i j : TileIndex}, i ≠ j →
      Disjoint (tileIsometry i '' reflectedRegion) (tileIsometry j '' reflectedRegion)) :
    Pairwise fun i j => Disjoint (kleinOpenTile i) (kleinOpenTile j) := by
  intro i j hne
  apply Set.disjoint_left.mpr
  rintro _ ⟨z, hz, hez⟩ ⟨v, hv, hev⟩
  have he : z = v := by
    simpa only [upperPoint_coordinates] using congrArg upperPoint (hez.trans hev.symm)
  exact Set.disjoint_left.mp (hdisj hne) hz (he.symm ▸ hv)

/-- Away from all incident vertices, the marked disk is locally an open
tile or two actual closed half-tiles with the same straight boundary.
The upstream premise is disjointness of the open tile images in the upper half-plane. -/
theorem interior_or_opposite_tiles_of_upstream
    (hdisjUpstream : ∀ {i j : TileIndex}, i ≠ j →
      Disjoint (tileIsometry i '' reflectedRegion) (tileIsometry j '' reflectedRegion))
    {p : Plane} (hp : p ∈ disk)
    (hv : ∀ i, p ∈ kleinTile i → p ∉ kleinVertices i) :
    (∃ i : TileIndex, ∃ r > 0, Metric.ball p r ⊆ kleinOpenTile i ∩ disk) ∨
    ∃ i j : TileIndex, i ≠ j ∧ ∃ f : Face, ∃ r > 0,
      Metric.ball p r ⊆ disk ∧ (tileWall i f).value p = 0 ∧
      ((tileWall i f).a ≠ 0 ∨ (tileWall i f).b ≠ 0) ∧
      ∀ q ∈ Metric.ball p r,
        (q ∈ kleinTile i ↔ 0 ≤ (tileWall i f).value q) ∧
        (q ∈ kleinOpenTile i ↔ 0 < (tileWall i f).value q) ∧
        (q ∈ kleinTile j ↔ (tileWall i f).value q ≤ 0) ∧
        (q ∈ kleinOpenTile j ↔ (tileWall i f).value q < 0) := by
  have hdisj := pairwise_kleinOpenTile_of_upstream hdisjUpstream
  obtain ⟨i, hi⟩ := mem_iUnion.mp (kleinTiles_cover hp)
  rcases tile_interior_or_wall i hi (hv i hi) with hoi | ⟨f, r, hr, _, hzero, hn, hlocal⟩
  · obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp
      (((kleinOpenTile_open i).inter disk_open).mem_nhds ⟨hoi, hp⟩)
    exact Or.inl ⟨i, δ, hδ, hsub⟩
  right
  obtain ⟨s, hs, hsd, hinc⟩ := only_incident_near hp
  obtain ⟨q, hq, hneg⟩ := exists_negative_in_ball (tileWall i f) hzero hn (lt_min hr hs)
  have hqr : q ∈ Metric.ball p r := Metric.ball_subset_ball (min_le_left _ _) hq
  have hqs : q ∈ Metric.ball p s := Metric.ball_subset_ball (min_le_right _ _) hq
  obtain ⟨j, hqj⟩ := mem_iUnion.mp (kleinTiles_cover (hsd hqs))
  have hne : i ≠ j := fun he => hneg.not_ge ((hlocal q hqr).1.mp (he.symm ▸ hqj))
  have hj := (hinc j).mp ⟨q, hqj, hqs⟩
  rcases tile_interior_or_wall j hj (hv j hj) with hoj | ⟨g, t, ht, htd, hgz, hgn, hlocj⟩
  · exact (hne (same_tile_of_open_closed hdisj hoj hi).symm).elim
  have hsubi : Metric.ball p (min r t) ⊆ Metric.ball p r :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hsubj : Metric.ball p (min r t) ⊆ Metric.ball p t :=
    Metric.ball_subset_ball (min_le_right _ _)
  have hsep (x : Plane) (hx : x ∈ Metric.ball p (min r t))
      (hix : 0 < (tileWall i f).value x) (hjx : 0 < (tileWall j g).value x) : False :=
    Set.disjoint_left.mp (hdisj hne)
      ((hlocal x (hsubi hx)).2.mpr hix) ((hlocj x (hsubj hx)).2.mpr hjx)
  obtain ⟨m, hm, he⟩ := opposite_of_disjoint_sides _ _ hzero hgz hn hgn (lt_min hr ht) hsep
  refine ⟨i, j, hne, f, min r t, lt_min hr ht, hsubj.trans htd, hzero, hn, fun x hx => ?_⟩
  have hleft := hlocal x (hsubi hx)
  have hright := hlocj x (hsubj hx)
  have hsign := mem_opposite_signs hm (he x)
  exact ⟨hleft.1, hleft.2, hright.1.trans hsign.1, hright.2.trans hsign.2⟩

end Bolza.KYBall.NativeMarkedTrialLocalWallCover
