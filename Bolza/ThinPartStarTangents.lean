/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartJunctionStars

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartStarTangents
open Topology Set Metric MeasureTheory
open scoped UpperHalfPlane
open ThinPartFermi (Plane)
open ThinPartNativeHalfspaces ThinPartJunctionStars ThinPartAngularFan
open ThinPartAmbientCharts ThinPartEmbeddedCollar

/-- Literal original-coordinate directional derivative of an actual distance cut at z. -/
def tangentCut (z a b : ℍ) (v : Plane) : ℝ :=
  ThinPartJunctionNormals.dot (ThinPartJunctionNormals.normal a b)
    (ThinPartTangentFan.coordinateTangent z v)

/-- Actual variable part of the affine distance cut as a continuous linear map. -/
def cutLinear (a b : ℍ) : Plane →L[ℝ] ℝ :=
  (ThinPartJunctionNormals.normal a b).1 • ContinuousLinearMap.fst ℝ ℝ ℝ+
    (ThinPartJunctionNormals.normal a b).2 • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem cutLinear_apply (a b : ℍ) (v : Plane) :
    cutLinear a b v=ThinPartJunctionNormals.dot (ThinPartJunctionNormals.normal a b) v := by rfl

theorem cut_hasFDerivAt (a b : ℍ) (P : Plane) :
    HasFDerivAt (cut a b) (cutLinear a b) P := by
  have hf := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := P)
  have hs := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := P)
  convert (((hs.sub (hf.const_mul (2*a.re))).add_const (a.re^2+a.im^2)).const_mul b.im).sub
    (((hs.sub (hf.const_mul (2*b.re))).add_const (b.re^2+b.im^2)).const_mul a.im) using 1
  · ext v
    dsimp [cut]
    ring
  · apply ContinuousLinearMap.ext
    intro v
    simp [cutLinear,ThinPartJunctionNormals.normal]
    ring

/-- Full original-coordinate Frechet differential of the actual distance-cut function. -/
def tangentFunctional (z a b : ℍ) : Plane →L[ℝ] ℝ :=
  (cutLinear a b).comp (ThinPartTangentFan.coordinateDifferential z)

theorem tangentFunctional_apply (z a b : ℍ) (v : Plane) :
    tangentFunctional z a b v=tangentCut z a b v := by rfl

theorem original_cut_hasFDerivAt (z a b : ℍ) :
    HasFDerivAt (fun v : Plane => cut a b (v.1,v.1^2+v.2^2))
      (tangentFunctional z a b) (z.re,z.im) := by
  simpa only [coordinates,Function.comp_def,tangentFunctional] using
    (cut_hasFDerivAt a b (coordinates z)).comp (z.re,z.im)
      (ThinPartTangentFan.coordinates_real_hasFDerivAt z)

/-- At an actual tied center, the cut on a coordinate ray is exactly its derivative times the parameter. -/
theorem cut_ray (z a b : ℍ) (hz : dist z a=dist z b) (v : Plane) (t : ℝ) :
    cut a b (coordinates z+t • ThinPartTangentFan.coordinateTangent z v)=t*tangentCut z a b v := by
  have hh := ThinPartJunctionNormals.cut_difference a b (coordinates z)
    (coordinates z+t • ThinPartTangentFan.coordinateTangent z v)
  rw [(distance_eq_iff_cut z a b).mp hz] at hh
  dsimp [tangentCut,ThinPartJunctionNormals.dot] at hh ⊢
  linear_combination hh

/-- Scalar score whose finite minimum is exactly the active first-order distance comparison. -/
def score (z a : ℍ) (v : Plane) : ℝ :=
  ((ThinPartTangentFan.coordinateTangent z v).2-2*a.re*(ThinPartTangentFan.coordinateTangent z v).1)/a.im

theorem tangentCut_score (z a b : ℍ) (v : Plane) :
    tangentCut z a b v=a.im*b.im*(score z a v-score z b v) := by
  dsimp [tangentCut,score,ThinPartJunctionNormals.dot,ThinPartJunctionNormals.normal]
  field_simp [a.im_ne_zero,b.im_ne_zero]
  ring

theorem tangentCut_nonpos (z a b : ℍ) (v : Plane) :
    tangentCut z a b v≤0 ↔ score z a v≤score z b v := by
  rw [tangentCut_score]
  constructor
  · intro hh
    by_contra hn
    have hp := mul_pos (mul_pos a.im_pos b.im_pos) (sub_pos.mpr (lt_of_not_ge hn))
    linarith
  · intro hh
    exact mul_nonpos_of_nonneg_of_nonpos (mul_pos a.im_pos b.im_pos).le (sub_nonpos.mpr hh)

/-- Actual common-point tangent cone determined by every center in the full finite star. -/
def cone (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x z : ℍ) (g : star Γ x z) : Set Plane :=
  {v | ∀ k∈star Γ x z,tangentCut z ((g.val : ℍ ≃ᵢ ℍ) x) ((k : ℍ ≃ᵢ ℍ) x) v≤0}

theorem cones_cover (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x z : ℍ) (v : Plane) :
    ∃ g : star Γ x z,v∈cone Γ x z g := by
  obtain ⟨g,hg,hm⟩ := Set.exists_min_image (star Γ x z) (fun g : Γ => score z ((g : ℍ ≃ᵢ ℍ) x) v)
    (star_finite Γ h x z) (star_nonempty Γ h x z)
  exact ⟨⟨g,hg⟩,fun k hk => (tangentCut_nonpos z _ _ v).mpr (hm k hk)⟩

theorem cone_closed (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x z : ℍ) (g : star Γ x z) :
    IsClosed (cone Γ x z g) := by
  have he : cone Γ x z g=⋂ k : star Γ x z,
      {v | tangentFunctional z ((g.val : ℍ ≃ᵢ ℍ) x) ((k.val : ℍ ≃ᵢ ℍ) x) v≤0} := by
    ext v
    simp only [cone,mem_setOf_eq,mem_iInter,tangentFunctional_apply,Subtype.forall]
  rw [he]
  exact isClosed_iInter (fun k => isClosed_le (tangentFunctional z _ _).continuous continuous_const)

/-- The full local actual cells agree exactly with the derived common-point tangent cones on positive coordinate rays. -/
theorem cone_local_cells (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x z : ℍ) :
    ∃ ε : ℝ,0<ε ∧ ∀ u∈ball z ε,∀ g : star Γ x z,∀ v : Plane,∀ t : ℝ,0<t →
      coordinates u=coordinates z+t • ThinPartTangentFan.coordinateTangent z v →
      (u∈translatedCell Γ x g.val ↔ v∈cone Γ x z g) := by
  obtain ⟨ε,hε,hs⟩ := star_local_cuts Γ h x z
  refine ⟨ε,hε,?_⟩
  intro u hu g v t ht he
  rw [hs u hu g g.property]
  change (∀ k∈star Γ x z,cut _ _ (coordinates u)≤0) ↔ _
  rw [he]
  unfold cone
  simp only [mem_setOf_eq]
  apply forall_congr'
  intro k
  apply forall_congr'
  intro hk
  rw [cut_ray z _ _ (star_centers_tied Γ x z g k g.property hk) v t]
  constructor
  · intro hh
    by_contra hn
    have hp := mul_pos ht (lt_of_not_ge hn)
    linarith
  · exact fun hh => mul_nonpos_of_nonneg_of_nonpos ht.le hh

/-- Literal two real coefficients of an actual common-point cut differential. -/
def coefficients (z a b : ℍ) : Plane :=
  ((ThinPartJunctionNormals.normal a b).1+2*z.re*(ThinPartJunctionNormals.normal a b).2,
    2*z.im*(ThinPartJunctionNormals.normal a b).2)

theorem tangentCut_coefficients (z a b : ℍ) (v : Plane) :
    tangentCut z a b v=(coefficients z a b).1*v.1+(coefficients z a b).2*v.2 := by
  dsimp [tangentCut,coefficients,ThinPartJunctionNormals.normal,ThinPartJunctionNormals.dot,
    ThinPartTangentFan.coordinateTangent]
  ring

theorem coefficients_ne (z a b : ℍ) (hab : a≠b) : coefficients z a b≠0 := by
  intro he
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  have him : b.im=a.im := by
    change 2*z.im*(b.im-a.im)=0 at h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (ne_of_gt (mul_pos (by norm_num) z.im_pos)))
  have hre : b.re=a.re := by
    change 2*(a.im*b.re-b.im*a.re)+2*z.re*(b.im-a.im)=0 at h1
    rw [him] at h1
    have ht : 2*a.im*(b.re-a.re)=0 := by linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (ne_of_gt (mul_pos (by norm_num) a.im_pos)))
  exact hab (UpperHalfPlane.ext (Complex.ext hre him)).symm

/-- Distinct star tangent cones can meet only in the actual nonzero cut's tangent line. -/
theorem cone_intersection_line (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x z : ℍ) (g k : star Γ x z) :
    cone Γ x z g ∩ cone Γ x z k ⊆
      {v | tangentCut z ((g.val : ℍ ≃ᵢ ℍ) x) ((k.val : ℍ ≃ᵢ ℍ) x) v=0} := by
  rintro v ⟨hg,hk⟩
  have h1 := hg k k.property
  have h2 := hk g g.property
  rw [tangentCut_nonpos] at h1 h2
  change tangentCut z _ _ v=0
  rw [tangentCut_score,sub_eq_zero.mpr (le_antisymm h1 h2),mul_zero]

/-- A nonzero actual plane linear equation meets the unit circle in at most one antipodal pair. -/
theorem unit_linear_antipodal (A B : ℝ) (hAB : (A,B)≠(0:Plane)) (v w : Plane)
    (hv : v.1^2+v.2^2=1) (hw : w.1^2+w.2^2=1)
    (hvl : A*v.1+B*v.2=0) (hwl : A*w.1+B*w.2=0) : v=w ∨ v= -w := by
  by_cases hB : B=0
  · have hA : A≠0 := by intro hA; exact hAB (Prod.ext hA hB)
    have hv0 : v.1=0 := (mul_eq_zero.mp (by simpa only [hB,zero_mul,add_zero] using hvl)).resolve_left hA
    have hw0 : w.1=0 := (mul_eq_zero.mp (by simpa only [hB,zero_mul,add_zero] using hwl)).resolve_left hA
    have hs : v.2^2=w.2^2 := by nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he|he
    · exact Or.inl (Prod.ext (by rw [hv0,hw0]) he)
    · exact Or.inr (Prod.ext (by simp only [Prod.fst_neg,hv0,hw0,neg_zero]) he)
  · have hw1 : w.1≠0 := by
      intro hw0
      have hw2 : w.2=0 := (mul_eq_zero.mp (by simpa only [hw0,mul_zero,zero_add] using hwl)).resolve_left hB
      rw [hw0,hw2] at hw
      norm_num at hw
    have he : v=(v.1/w.1) • w := by
      apply Prod.ext
      · change v.1=(v.1/w.1)*w.1
        field_simp
      · change v.2=(v.1/w.1)*w.2
        rw [div_mul_eq_mul_div]
        apply (eq_div_iff hw1).mpr
        have ht : B*(v.2*w.1-v.1*w.2)=0 := by linear_combination w.1*hvl-v.1*hwl
        exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hB)
    have hs : (v.1/w.1)^2=1 := by
      have ht : (v.1/w.1)^2*(w.1^2+w.2^2)=1 := by
        rw [he] at hv
        dsimp at hv
        nlinarith only [hv]
      rwa [hw,mul_one] at ht
    rcases sq_eq_one_iff.mp hs with ha|ha
    · exact Or.inl (by rw [he,ha,one_smul])
    · exact Or.inr (by rw [he,ha,neg_one_smul])

def unitLine (z a b : ℍ) : Set Plane :=
  {v | v.1^2+v.2^2=1 ∧ tangentCut z a b v=0}

/-- The actual distinct-anchor cut has only finitely many unit tangent directions. -/
theorem unitLine_finite (z a b : ℍ) (hab : a≠b) : (unitLine z a b).Finite := by
  classical
  by_cases hS : (unitLine z a b).Nonempty
  · obtain ⟨w,hw⟩ := hS
    apply ((Set.finite_singleton (-w)).insert w).subset
    intro v hv
    have he := unit_linear_antipodal (coefficients z a b).1 (coefficients z a b).2
      (coefficients_ne z a b hab) v w hv.1 hw.1
      (by simpa only [tangentCut_coefficients] using hv.2)
      (by simpa only [tangentCut_coefficients] using hw.2)
    exact he
  · have he : unitLine z a b=∅ := by
      ext v
      exact ⟨fun hv => False.elim (hS ⟨v,hv⟩),fun h => False.elim h⟩
    rw [he]
    exact finite_empty

/-- Angular sector of the actual common-point full-star cone. -/
def angles (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x z : ℍ) (g : star Γ x z) : Set Real.Angle :=
  circleDirection ⁻¹' cone Γ x z g

theorem angles_closed (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x z : ℍ) (g : star Γ x z) :
    IsClosed (angles Γ x z g) := (cone_closed Γ x z g).preimage circleDirection_continuous

theorem angular_cover (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x z : ℍ) :
    (univ : Set Real.Angle)=⋃ g : star Γ x z,angles Γ x z g := by
  ext θ
  simp only [mem_univ,true_iff,mem_iUnion]
  exact cones_cover Γ h x z (circleDirection θ)

/-- Distinct actual star sectors intersect in finitely many actual angular tangent directions. -/
theorem angular_overlap_finite (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    (x z : ℍ) (g k : star Γ x z) (hne : g≠k) :
    (angles Γ x z g ∩ angles Γ x z k).Finite := by
  have ha : (g.val : ℍ ≃ᵢ ℍ) x≠(k.val : ℍ ≃ᵢ ℍ) x := by
    intro he
    exact hne (Subtype.ext (ThinPartBisectorIntersections.orbit_injective Γ h x he))
  apply ((unitLine_finite z _ _ ha).preimage circleDirection_injective.injOn).subset
  rintro θ ⟨hg,hk⟩
  exact ⟨circleDirection_unit θ,cone_intersection_line Γ x z g k ⟨hg,hk⟩⟩

theorem angular_overlap_null (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    (x z : ℍ) (g k : star Γ x z) (hne : g≠k) :
    (volume : Measure Real.Angle) (angles Γ x z g ∩ angles Γ x z k)=0 :=
  (angular_overlap_finite Γ h x z g k hne).measure_zero volume

/-- The full actual common-point star angular partition has total Haar mass exactly 2*pi. -/
theorem star_angular_measure (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x z : ℍ) :
    ENNReal.ofReal (2*Real.pi)=∑' g : star Γ x z,(volume : Measure Real.Angle) (angles Γ x z g) := by
  letI : Finite (star Γ x z) := (star_finite Γ h x z).to_subtype
  have hp : Pairwise (fun g k : star Γ x z => AEDisjoint (volume : Measure Real.Angle)
      (angles Γ x z g) (angles Γ x z k)) := by
    intro g k hne
    exact angular_overlap_null Γ h x z g k hne
  have hu : (volume : Measure Real.Angle) univ=ENNReal.ofReal (2*Real.pi) :=
    @AddCircle.measure_univ (2*Real.pi) ⟨Real.two_pi_pos⟩
  rw [← hu,angular_cover Γ h x z]
  exact measure_iUnion₀ hp (fun g => (angles_closed Γ x z g).measurableSet.nullMeasurableSet)

/-- The actual coordinate homeomorphism realizes every sufficiently short positive coordinate ray. -/
theorem coordinate_ray_near (z : ℍ) (v : Plane) (r : ℝ) (hr : 0<r) :
    ∃ δ : ℝ,0<δ ∧ ∀ t : ℝ,0≤t → t≤δ →
      ∃ u∈ball z r,coordinates u=coordinates z+t • ThinPartTangentFan.coordinateTangent z v := by
  have ho := ThinPartCellRadial.coordinates_openMap (ball z r) isOpen_ball
  have hf : Continuous (fun t : ℝ => coordinates z+t • ThinPartTangentFan.coordinateTangent z v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h0 : (0 : ℝ)∈(fun t : ℝ => coordinates z+t • ThinPartTangentFan.coordinateTangent z v) ⁻¹'
      (coordinates '' ball z r) := by
    simp only [mem_preimage,zero_smul,add_zero]
    exact ⟨z,mem_ball_self hr,rfl⟩
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp (ho.preimage hf) 0 h0
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro t ht ht'
  have htδ : t∈ball (0 : ℝ) δ := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht]
    linarith
  exact hball htδ

/-- Every direction in an actual star cone has a whole arbitrarily short realized ray in its actual cell. -/
theorem cone_realization (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x z : ℍ)
    (g : star Γ x z) (v : Plane) (hv : v∈cone Γ x z g) (r : ℝ) (hr : 0<r) :
    ∃ δ : ℝ,0<δ ∧ ∀ t : ℝ,0<t → t≤δ → ∃ u∈translatedCell Γ x g.val,
      u∈ball z r ∧ coordinates u=coordinates z+t • ThinPartTangentFan.coordinateTangent z v := by
  obtain ⟨ε,hε,hlocal⟩ := cone_local_cells Γ h x z
  obtain ⟨δ,hδ,hray⟩ := coordinate_ray_near z v (min r ε) (lt_min hr hε)
  refine ⟨δ,hδ,?_⟩
  intro t ht ht'
  obtain ⟨u,hu,he⟩ := hray t ht.le ht'
  have hue : u∈ball z ε := by exact lt_of_lt_of_le (show dist u z<min r ε from hu) (min_le_right _ _)
  have hur : u∈ball z r := by exact lt_of_lt_of_le (show dist u z<min r ε from hu) (min_le_left _ _)
  exact ⟨u,(hlocal u hue g v t ht he).mpr hv,hur,he⟩

/-- The common-point differential cone is equivalent to actual whole short-ray feasibility. -/
theorem cone_iff_realized_rays (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (x z : ℍ)
    (g : star Γ x z) (v : Plane) : v∈cone Γ x z g ↔
      ∀ r : ℝ,0<r → ∃ δ : ℝ,0<δ ∧ ∀ t : ℝ,0<t → t≤δ → ∃ u∈translatedCell Γ x g.val,
        u∈ball z r ∧ coordinates u=coordinates z+t • ThinPartTangentFan.coordinateTangent z v := by
  constructor
  · exact fun hv r hr => cone_realization Γ h x z g v hv r hr
  · intro hrays
    obtain ⟨ε,hε,hlocal⟩ := cone_local_cells Γ h x z
    obtain ⟨δ,hδ,hray⟩ := hrays ε hε
    obtain ⟨u,hu,hub,he⟩ := hray δ hδ le_rfl
    exact (hlocal u hub g v δ hδ he).mp hu

/-- Literal real components of the realized actual coordinate ray near its original point. -/
def realRay (z : ℍ) (v : Plane) (t : ℝ) : Plane :=
  (z.re+t*v.1,Real.sqrt (z.im^2+2*t*z.im*v.2-t^2*v.1^2))

theorem realRay_zero (z : ℍ) (v : Plane) : realRay z v 0=(z.re,z.im) := by
  simp [realRay,Real.sqrt_sq z.im_pos.le]

/-- The realized rays have the specified actual original tangent velocity, not just a formal coordinate label. -/
theorem realRay_hasDerivAt (z : ℍ) (v : Plane) : HasDerivAt (realRay z v) v 0 := by
  have hid := hasDerivAt_id (0 : ℝ)
  have hp : HasDerivAt (fun t : ℝ => z.im^2+2*t*z.im*v.2-t^2*v.1^2) (2*z.im*v.2) 0 := by
    have hp0 := ((hasDerivAt_const (0 : ℝ) (z.im^2)).add
      (((hid.const_mul 2).mul_const z.im).mul_const v.2)).sub ((hid.pow 2).mul_const (v.1^2))
    change HasDerivAt (fun t : ℝ => z.im^2+2*t*z.im*v.2-t^2*v.1^2) _ 0 at hp0
    convert hp0 using 1 <;> norm_num
  have hs := hp.sqrt (by simpa using (ne_of_gt (sq_pos_of_pos z.im_pos)))
  have hs' : HasDerivAt (fun t : ℝ => Real.sqrt (z.im^2+2*t*z.im*v.2-t^2*v.1^2)) v.2 0 := by
    convert hs using 1
    simp only [mul_zero,zero_mul,add_zero,sub_zero,zero_pow (by norm_num : (2:ℕ)≠0),Real.sqrt_sq z.im_pos.le]
    field_simp [z.im_ne_zero]
  have hf : HasDerivAt (fun t : ℝ => z.re+t*v.1) v.1 0 := by
    have hf0 := (hasDerivAt_const (0 : ℝ) z.re).add (hid.mul_const v.1)
    change HasDerivAt (fun t : ℝ => z.re+t*v.1) _ 0 at hf0
    convert hf0 using 1 <;> norm_num
  have hd := (hf.hasFDerivAt.prodMk hs'.hasFDerivAt).hasDerivAt
  unfold realRay
  simpa using hd

/-- Every admitted positive-height point of the coordinate ray has exactly these original real components. -/
theorem coordinate_ray_real (z u : ℍ) (v : Plane) (t : ℝ)
    (he : coordinates u=coordinates z+t • ThinPartTangentFan.coordinateTangent z v) :
    (u.re,u.im)=realRay z v t := by
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  change u.re=z.re+t*v.1 at h1
  change u.re^2+u.im^2=z.re^2+z.im^2+t*(2*z.re*v.1+2*z.im*v.2) at h2
  apply Prod.ext h1
  change u.im=Real.sqrt _
  have hsq : z.im^2+2*t*z.im*v.2-t^2*v.1^2=u.im^2 := by rw [h1] at h2; nlinarith
  rw [hsq,Real.sqrt_sq u.im_pos.le]

theorem tangentCut_smul (z a b : ℍ) (t : ℝ) (v : Plane) :
    tangentCut z a b (t • v)=t*tangentCut z a b v := by
  dsimp [tangentCut,ThinPartJunctionNormals.dot,ThinPartTangentFan.coordinateTangent]
  ring

/-- Positive scalar normalization preserves the actual feasible tangent cone. -/
theorem cone_smul_iff (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x z : ℍ) (g : star Γ x z)
    (t : ℝ) (ht : 0<t) (v : Plane) : t • v∈cone Γ x z g ↔ v∈cone Γ x z g := by
  unfold cone
  simp only [mem_setOf_eq]
  apply forall_congr'
  intro k
  apply forall_congr'
  intro hk
  rw [tangentCut_smul]
  constructor
  · intro hh
    by_contra hn
    have hp := mul_pos ht (lt_of_not_ge hn)
    linarith
  · exact fun hh => mul_nonpos_of_nonneg_of_nonpos ht.le hh

/-- The angular parametrization is the original hyperbolic unit tangent circle after its positive height scaling. -/
theorem angular_metric_unit (z : ℍ) (θ : Real.Angle) :
    ThinPartFermi.upperMetric z (z.im • circleDirection θ) (z.im • circleDirection θ)=1 := by
  dsimp [ThinPartFermi.upperMetric]
  have hu := circleDirection_unit θ
  field_simp [z.im_ne_zero]
  nlinarith [hu]

/-- Original-metric pairings of the normalized circle directions are their actual angular cosines. -/
theorem angular_metric_pairing (z : ℍ) (θ ψ : Real.Angle) :
    ThinPartFermi.upperMetric z (z.im • circleDirection θ) (z.im • circleDirection ψ)=(θ-ψ).cos := by
  dsimp [ThinPartFermi.upperMetric,circleDirection]
  rw [sub_eq_add_neg,Real.Angle.cos_add,Real.Angle.cos_neg,Real.Angle.sin_neg]
  field_simp [z.im_ne_zero]
  ring

/-- The measured star sector is exactly membership of the actual original-metric unit directions. -/
theorem angles_metric_membership (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x z : ℍ) (g : star Γ x z) (θ : Real.Angle) :
    θ∈angles Γ x z g ↔ z.im • circleDirection θ∈cone Γ x z g :=
  (cone_smul_iff Γ x z g z.im z.im_pos (circleDirection θ)).symm

end Bolza.ThinPartStarTangents
