/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartJunctionCorners

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartStarTransport
open Topology Set Filter MeasureTheory
open scoped UpperHalfPlane ContDiff Manifold
open ThinPartFermi
open ThinPartNativeHalfspaces ThinPartStarTangents ThinPartIsometryAnalytic
open ThinPartFermiCovering ThinPartJunctionStars ThinPartAmbientCharts ThinPartEmbeddedCollar
local notation "C" => 𝓘(ℝ, ℂ)
local notation "P" => 𝓘(ℝ, Plane)
local notation "R" => 𝓘(ℝ, ℝ)

/-- Actual difference of the two literal cosh-distance probes. -/
def difference (a b z : ℍ) : ℝ := probe a (z : ℂ)-probe b (z : ℂ)

theorem difference_analytic (a b : ℍ) : ContMDiff C R ω (difference a b) := by
  intro z
  exact ((probe_contDiffAt a (z : ℂ) z.im_pos).sub
    (probe_contDiffAt b (z : ℂ) z.im_pos)).contMDiffAt.comp z (coe_analytic z)

theorem difference_isometry (g : ℍ ≃ᵢ ℍ) (a b z : ℍ) :
    difference (g a) (g b) (g z)=difference a b z := by
  simp only [difference,probe_coe,g.dist_eq]

/-- The same actual scalar function written in the original real coordinates. -/
def planeDifference (a b : ℍ) (v : Plane) : ℝ :=
  cut a b (v.1,v.1^2+v.2^2)/(2*v.2*a.im*b.im)

theorem planeDifference_eq (a b z : ℍ) :
    planeDifference a b (z.re,z.im)=difference a b z := by
  dsimp [planeDifference,difference,probe,cut]
  field_simp [z.im_ne_zero,a.im_ne_zero,b.im_ne_zero]
  ring

/-- At tied actual anchors the derivative of the positive height factor disappears. -/
theorem planeDifference_hasFDerivAt (z a b : ℍ) (hz : dist z a=dist z b) :
    HasFDerivAt (planeDifference a b)
      ((2*z.im*a.im*b.im)⁻¹ • tangentFunctional z a b) (z.re,z.im) := by
  have hd := (((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (z.re,z.im))).const_mul 2).mul_const a.im).mul_const b.im
  have hn : 2*z.im*a.im*b.im≠0 := by positivity
  have hc := (distance_eq_iff_cut z a b).mp hz
  have hh := (original_cut_hasFDerivAt z a b).mul ((hasFDerivAt_inv hn).comp (z.re,z.im) hd)
  convert hh using 1
  · funext v
    simp only [planeDifference,div_eq_mul_inv,Pi.mul_apply,Function.comp_apply]
  · apply ContinuousLinearMap.ext
    intro v
    change cut a b (z.re,z.re^2+z.im^2)=0 at hc
    simp [hc,IsSMulApply.smul_apply,IsSubApply.sub_apply,smul_eq_mul]

/-- The scalar manifold derivative uses the actual original real tangent components. -/
theorem difference_mfderiv (z a b : ℍ) (hz : dist z a=dist z b) (v : TangentSpace C z) :
    mfderiv C R (difference a b) z v=
      tangentCut z a b (realTangent z v)/(2*z.im*a.im*b.im) := by
  have hd := planeDifference_hasFDerivAt z a b hz
  have hh := mfderiv_comp_apply_of_eq z hd.differentiableAt.mdifferentiableAt
    (realCoordinates_analytic.mdifferentiable (by simp) z) rfl v
  rw [mfderiv_eq_fderiv,hd.fderiv,← realTangent_apply] at hh
  have he : (fun u : ℍ => planeDifference a b (ThinPartFermiVolume.realCoordinates u))=difference a b := by
    funext u
    exact planeDifference_eq a b u
  change mfderiv C R (fun u : ℍ => planeDifference a b (ThinPartFermiVolume.realCoordinates u)) z v=_ at hh
  rw [he] at hh
  change mfderiv C R (difference a b) z v=(2*z.im*a.im*b.im)⁻¹*tangentCut z a b (realTangent z v) at hh
  simpa only [div_eq_mul_inv,mul_comm] using hh

/-- The actual isometry differential in the original real tangent trivializations. -/
def tangent (g : ℍ ≃ᵢ ℍ) (z : ℍ) : Plane →L[ℝ] Plane :=
  (realTangent (g z)).toContinuousLinearMap.comp
    ((mfderiv C C g z).comp (realTangent z).symm.toContinuousLinearMap)

theorem tangent_apply (g : ℍ ≃ᵢ ℍ) (z : ℍ) (v : Plane) :
    tangent g z v=realTangent (g z) (mfderiv C C g z ((realTangent z).symm v)) := by rfl

/-- Actual tied-cut differentials transport with their literal positive height denominators. -/
theorem tangentCut_transport (g : ℍ ≃ᵢ ℍ) (z a b : ℍ) (hz : dist z a=dist z b) (v : Plane) :
    tangentCut (g z) (g a) (g b) (tangent g z v)/(2*(g z).im*(g a).im*(g b).im)=
      tangentCut z a b v/(2*z.im*a.im*b.im) := by
  have hz' : dist (g z) (g a)=dist (g z) (g b) := by simpa only [g.dist_eq] using hz
  have hh := mfderiv_comp_apply_of_eq z
    ((difference_analytic (g a) (g b)).mdifferentiable (by simp) (g z))
    ((isometry_analytic g).mdifferentiable (by simp) z) rfl ((realTangent z).symm v)
  have he : (fun u : ℍ => difference (g a) (g b) (g u))=difference a b :=
    funext (difference_isometry g a b)
  change mfderiv C R (fun u : ℍ => difference (g a) (g b) (g u)) z ((realTangent z).symm v)=_ at hh
  rw [he] at hh
  have h1 := difference_mfderiv (g z) (g a) (g b) hz'
    (mfderiv C C g z ((realTangent z).symm v))
  have h2 := difference_mfderiv z a b hz ((realTangent z).symm v)
  have heq := h1.symm.trans (hh.symm.trans h2)
  simpa only [tangent_apply,ContinuousLinearEquiv.apply_symm_apply] using heq

/-- The transported actual tangent cut has exactly the original feasible sign. -/
theorem tangentCut_transport_nonpos (g : ℍ ≃ᵢ ℍ) (z a b : ℍ)
    (hz : dist z a=dist z b) (v : Plane) :
    tangentCut (g z) (g a) (g b) (tangent g z v)≤0 ↔ tangentCut z a b v≤0 := by
  have hh := tangentCut_transport g z a b hz v
  have hp : 0<2*(g z).im*(g a).im*(g b).im := by positivity
  have hq : 0<2*z.im*a.im*b.im := by positivity
  have hsign (A B : ℝ) (hB : 0<B) : A/B≤0 ↔ A≤0 := by
    simpa only [zero_mul] using (div_le_iff₀ hB : A/B≤0 ↔ A≤0*B)
  rw [← hsign _ _ hp,hh,hsign _ _ hq]

/-- Full actual bilinear metric preservation in original real components. -/
theorem tangent_metric (g : ℍ ≃ᵢ ℍ) (z : ℍ) (v u : Plane) :
    upperMetric (g z) (tangent g z v) (tangent g z u)=upperMetric z v u := by
  simpa only [tangent_apply,ContinuousLinearEquiv.apply_symm_apply] using
    ThinPartIsometryAnalytic.tangent_metric g z ((realTangent z).symm v) ((realTangent z).symm u)

/-- Actual left multiplication reindexes every cell in the complete native star. -/
theorem star_left_mul (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x z : ℍ) (g k : Γ) :
    g*k∈star Γ x ((g : ℍ ≃ᵢ ℍ) z) ↔ k∈star Γ x z := by
  simpa only [(g : ℍ ≃ᵢ ℍ).symm_apply_apply] using
    (star_recenter Γ x ((g : ℍ ≃ᵢ ℍ) z) g k).symm

/-- The transported index is an actual member of the full translated star. -/
def movedMember (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x z : ℍ) (g : Γ) (k : star Γ x z) :
    star Γ x ((g : ℍ ≃ᵢ ℍ) z) :=
  ⟨g*k.val,(star_left_mul Γ x z g k.val).mpr k.property⟩

/-- The actual isometry differential transports the complete feasible cones, with no supplied cone adapter. -/
theorem cone_transport (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x z : ℍ) (g : Γ) (k : star Γ x z) (v : Plane) :
    tangent (g : ℍ ≃ᵢ ℍ) z v∈cone Γ x ((g : ℍ ≃ᵢ ℍ) z) (movedMember Γ x z g k) ↔
      v∈cone Γ x z k := by
  constructor
  · intro hv b hb
    have ht := hv (g*b) ((star_left_mul Γ x z g b).mpr hb)
    change tangentCut ((g : ℍ ≃ᵢ ℍ) z)
      ((g : ℍ ≃ᵢ ℍ) ((k.val : ℍ ≃ᵢ ℍ) x)) ((g : ℍ ≃ᵢ ℍ) ((b : ℍ ≃ᵢ ℍ) x))
      (tangent (g : ℍ ≃ᵢ ℍ) z v)≤0 at ht
    exact (tangentCut_transport_nonpos (g : ℍ ≃ᵢ ℍ) z _ _
      (star_centers_tied Γ x z k b k.property hb) v).mp ht
  · intro hv b hb
    let a : Γ := g⁻¹*b
    have ha : a∈star Γ x z := (star_left_mul Γ x z g a).mp (by simpa [a] using hb)
    have ht := (tangentCut_transport_nonpos (g : ℍ ≃ᵢ ℍ) z _ _
      (star_centers_tied Γ x z k a k.property ha) v).mpr (hv a ha)
    have he : g*a=b := by simp [a]
    change tangentCut ((g : ℍ ≃ᵢ ℍ) z)
      (((g*k.val : Γ) : ℍ ≃ᵢ ℍ) x) (((g*a : Γ) : ℍ ≃ᵢ ℍ) x)
      (tangent (g : ℍ ≃ᵢ ℍ) z v)≤0 at ht
    rw [he] at ht
    exact ht

/-- Height normalization is the actual isometry action on the original metric unit tangent circles. -/
def normalized (g : ℍ ≃ᵢ ℍ) (z : ℍ) : Plane →L[ℝ] Plane :=
  (z.im/(g z).im) • tangent g z

theorem normalized_apply (g : ℍ ≃ᵢ ℍ) (z : ℍ) (v : Plane) :
    normalized g z v=(z.im/(g z).im) • tangent g z v := by rfl

/-- The normalized actual tangent map preserves the full Euclidean pairing of unit-circle components. -/
theorem normalized_dot (g : ℍ ≃ᵢ ℍ) (z : ℍ) (v u : Plane) :
    (normalized g z v).1*(normalized g z u).1+(normalized g z v).2*(normalized g z u).2=
      v.1*u.1+v.2*u.2 := by
  have hh := tangent_metric g z v u
  dsimp [upperMetric] at hh
  simp only [normalized_apply,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  field_simp [z.im_ne_zero,(g z).im_ne_zero] at hh ⊢
  nlinarith [hh]

/-- Positive metric height normalization preserves the transported actual feasible cone. -/
theorem normalized_cone_transport (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x z : ℍ) (g : Γ)
    (k : star Γ x z) (v : Plane) :
    normalized (g : ℍ ≃ᵢ ℍ) z v∈cone Γ x ((g : ℍ ≃ᵢ ℍ) z) (movedMember Γ x z g k) ↔
      v∈cone Γ x z k := by
  rw [normalized_apply,cone_smul_iff Γ x ((g : ℍ ≃ᵢ ℍ) z) _ _
    (div_pos z.im_pos ((g : ℍ ≃ᵢ ℍ) z).im_pos),cone_transport]

open ThinPartAngularFan

/-- Every actual unit plane vector has a direction on the pinned angle circle. -/
theorem circleDirection_surjective_unit (u : Plane) (hu : u.1^2+u.2^2=1) :
    ∃ φ : Real.Angle,circleDirection φ=u := by
  let c : ℂ := ⟨u.1,u.2⟩
  have hn : ‖c‖=1 := by
    rw [Complex.norm_def,Complex.normSq_apply]
    change Real.sqrt (u.1*u.1+u.2*u.2)=1
    rw [← pow_two,← pow_two,hu,Real.sqrt_one]
  have hc : c≠0 := by
    intro he
    have hh := congrArg norm he
    rw [hn,norm_zero] at hh
    norm_num at hh
  refine ⟨(Complex.arg c : Real.Angle),?_⟩
  apply Prod.ext
  · simp [circleDirection,Complex.cos_arg hc,hn,c]
  · simp [circleDirection,Complex.sin_arg,hn,c]

/-- Explicit two-column classification retains both orientations of the original metric tangent map. -/
theorem orthogonal_columns (u w : Plane) (hu : u.1^2+u.2^2=1)
    (hw : w.1^2+w.2^2=1) (huw : u.1*w.1+u.2*w.2=0) :
    w=(-u.2,u.1) ∨ w=(u.2,-u.1) := by
  let d := u.1*w.2-u.2*w.1
  have hd : d^2=1 := by
    dsimp [d]
    nlinarith [sq_nonneg (u.1*w.1+u.2*w.2),mul_self_eq_zero.mpr huw,
      congrArg (fun t : ℝ => t*(w.1^2+w.2^2)) hu]
  have h1 : w.1= -d*u.2 := by
    dsimp [d]
    nlinarith [congrArg (fun t : ℝ => t*w.1) hu,congrArg (fun t : ℝ => t*u.1) huw]
  have h2 : w.2=d*u.1 := by
    dsimp [d]
    nlinarith [congrArg (fun t : ℝ => t*w.2) hu,congrArg (fun t : ℝ => t*u.2) huw]
  rcases sq_eq_one_iff.mp hd with he | he
  · left
    exact Prod.ext (by simpa [he] using h1) (by simpa [he] using h2)
  · right
    exact Prod.ext (by simpa [he] using h1) (by simpa [he] using h2)

/-- The actual normalized tangent action on directions is a rotation or a reflection. -/
theorem normalized_circle (g : ℍ ≃ᵢ ℍ) (z : ℍ) :
    ∃ φ : Real.Angle,
      (∀ θ : Real.Angle,normalized g z (circleDirection θ)=circleDirection (φ+θ)) ∨
      (∀ θ : Real.Angle,normalized g z (circleDirection θ)=circleDirection (φ-θ)) := by
  let u := normalized g z (1,0)
  let w := normalized g z (0,1)
  have hu : u.1^2+u.2^2=1 := by
    have hh := normalized_dot g z (1,0) (1,0)
    change u.1*u.1+u.2*u.2=1*1+0*0 at hh
    nlinarith
  have hw : w.1^2+w.2^2=1 := by
    have hh := normalized_dot g z (0,1) (0,1)
    change w.1*w.1+w.2*w.2=0*0+1*1 at hh
    nlinarith
  have huw : u.1*w.1+u.2*w.2=0 := by
    simpa only [mul_zero,zero_mul,add_zero] using normalized_dot g z (1,0) (0,1)
  obtain ⟨φ,hφ⟩ := circleDirection_surjective_unit u hu
  have hv (θ : Real.Angle) : normalized g z (circleDirection θ)=θ.cos • u+θ.sin • w := by
    have he : circleDirection θ=θ.cos • (1,0)+θ.sin • (0,1) := by
      apply Prod.ext <;> simp [circleDirection]
    rw [he,map_add,map_smul,map_smul]
  rcases orthogonal_columns u w hu hw huw with he | he
  · refine ⟨φ,Or.inl ?_⟩
    intro θ
    rw [hv θ,he,← hφ]
    apply Prod.ext <;> simp [circleDirection,Real.Angle.cos_add,Real.Angle.sin_add] <;> ring
  · refine ⟨φ,Or.inr ?_⟩
    intro θ
    rw [hv θ,he,← hφ]
    apply Prod.ext <;>
      simp [circleDirection,sub_eq_add_neg,Real.Angle.cos_add,Real.Angle.sin_add,
        Real.Angle.cos_neg,Real.Angle.sin_neg] <;> ring

/-- The pinned original angle-circle Haar measure is invariant under every actual rotation. -/
theorem angle_preimage_rotation (φ : Real.Angle) (s : Set Real.Angle) :
    (volume : Measure Real.Angle) ((fun θ => φ+θ) ⁻¹' s)=(volume : Measure Real.Angle) s := by
  letI : Fact (0<2*Real.pi) := ⟨Real.two_pi_pos⟩
  letI : (volume : Measure Real.Angle).IsAddLeftInvariant :=
    inferInstanceAs ((volume : Measure (AddCircle (2*Real.pi))).IsAddLeftInvariant)
  exact measure_preimage_add (volume : Measure Real.Angle) φ s

/-- The pinned original angle-circle Haar measure also retains orientation-reversing isometries. -/
theorem angle_preimage_reflection (φ : Real.Angle) (s : Set Real.Angle) :
    (volume : Measure Real.Angle) ((fun θ => φ-θ) ⁻¹' s)=(volume : Measure Real.Angle) s := by
  letI : Fact (0<2*Real.pi) := ⟨Real.two_pi_pos⟩
  have he : (fun θ : Real.Angle => φ-θ) ⁻¹' s=
      Neg.neg ⁻¹' ((fun θ : Real.Angle => φ+θ) ⁻¹' s) := by ext θ; simp only [mem_preimage,sub_eq_add_neg]
  letI : (volume : Measure Real.Angle).IsNegInvariant :=
    inferInstanceAs ((volume : Measure (AddCircle (2*Real.pi))).IsNegInvariant)
  rw [he,Measure.measure_preimage_neg]
  exact angle_preimage_rotation φ s

/-- The actual deck differential preserves each complete star-sector Haar mass. -/
theorem sector_measure_transport (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x z : ℍ) (g : Γ) (k : star Γ x z) :
    (volume : Measure Real.Angle) (angles Γ x ((g : ℍ ≃ᵢ ℍ) z) (movedMember Γ x z g k))=
      (volume : Measure Real.Angle) (angles Γ x z k) := by
  obtain ⟨φ,hφ⟩ := normalized_circle (g : ℍ ≃ᵢ ℍ) z
  rcases hφ with hφ | hφ
  · have he : angles Γ x z k=(fun θ : Real.Angle => φ+θ) ⁻¹'
        angles Γ x ((g : ℍ ≃ᵢ ℍ) z) (movedMember Γ x z g k) := by
      ext θ
      change circleDirection θ∈cone Γ x z k ↔ circleDirection (φ+θ)∈cone Γ x _ _
      rw [← hφ θ,normalized_cone_transport]
    rw [he,angle_preimage_rotation]
  · have he : angles Γ x z k=(fun θ : Real.Angle => φ-θ) ⁻¹'
        angles Γ x ((g : ℍ ≃ᵢ ℍ) z) (movedMember Γ x z g k) := by
      ext θ
      change circleDirection θ∈cone Γ x z k ↔ circleDirection (φ-θ)∈cone Γ x _ _
      rw [← hφ θ,normalized_cone_transport]
    rw [he,angle_preimage_reflection]

open ThinPartJunctionCorners ThinPartTriangleDirections ThinPartBisectorIntersections

/-- The actual inverse representative's identity sector has exactly the original common-point cell-sector mass. -/
theorem inverse_sector_measure (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (x z : ℍ) (g : star Γ x z) :
    (volume : Measure Real.Angle) (angles Γ x z g)=
      (volume : Measure Real.Angle) (angles Γ x (ThinPartJunctionStars.representative Γ x z g).val
        ⟨1,one_mem_star Γ x _ (ThinPartJunctionStars.representative Γ x z g).property.1⟩) := by
  let q := (ThinPartJunctionStars.representative Γ x z g).val
  have hq : q∈ThinPartNativeDirichlet.cell Γ x := (ThinPartJunctionStars.representative Γ x z g).property.1
  have hgq : (g.val : ℍ ≃ᵢ ℍ) q=z := (g.val : ℍ ≃ᵢ ℍ).apply_symm_apply z
  have he := sector_measure_transport Γ x q g.val ⟨1,one_mem_star Γ x q hq⟩
  have hset : angles Γ x ((g.val : ℍ ≃ᵢ ℍ) q)
      (movedMember Γ x q g.val ⟨1,one_mem_star Γ x q hq⟩)=angles Γ x z g := by
    ext θ
    change (∀ k∈star Γ x ((g.val : ℍ ≃ᵢ ℍ) q),tangentCut ((g.val : ℍ ≃ᵢ ℍ) q)
      (((g.val*1 : Γ) : ℍ ≃ᵢ ℍ) x) ((k : ℍ ≃ᵢ ℍ) x) (circleDirection θ)≤0) ↔ _
    simp only [hgq,mul_one]
    rfl
  rw [hset] at he
  exact he

/-- Each common-point star sector has the actual fan base corners of its complete inverse representative. -/
theorem sector_corner_sum (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x z : ℍ) (hz : z∈junctions Γ x) (g : star Γ x z) :
    (volume : Measure Real.Angle) (angles Γ x z g)=
      ∑' a : incidentSides Γ x (ThinPartJunctionStars.representative Γ x z g).val,
        ENNReal.ofReal (corner (ThinPartJunctionStars.representative Γ x z g).val x
          (otherEndpoint Γ h x (ThinPartJunctionStars.representative Γ x z g).val a.val)) := by
  let q := (ThinPartJunctionStars.representative Γ x z g).val
  have hq : q∈junctions Γ x := representative_junction Γ x z hz g
  have he' := inverse_sector_measure Γ x z g
  rw [he',original_sector_corner_sum Γ h x q hq]

/-- The complete actual quotient-junction star has total original metric fan-corner mass exactly 2*pi. -/
theorem quotient_star_corner_mass (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x z : ℍ) (hz : z∈junctions Γ x) :
    ENNReal.ofReal (2*Real.pi)=∑' g : star Γ x z,
      ∑' a : incidentSides Γ x (ThinPartJunctionStars.representative Γ x z g).val,
        ENNReal.ofReal (corner (ThinPartJunctionStars.representative Γ x z g).val x
          (otherEndpoint Γ h x (ThinPartJunctionStars.representative Γ x z g).val a.val)) := by
  rw [star_angular_measure Γ h x z]
  exact tsum_congr (sector_corner_sum Γ h x z hz)

/-- The same complete quotient-star identity for the literal real original-metric corner contributions. -/
theorem quotient_star_corner_sum (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x z : ℍ) (hz : z∈junctions Γ x) :
    (∑' g : star Γ x z,∑' a : incidentSides Γ x (ThinPartJunctionStars.representative Γ x z g).val,
      corner (ThinPartJunctionStars.representative Γ x z g).val x
        (otherEndpoint Γ h x (ThinPartJunctionStars.representative Γ x z g).val a.val))=2*Real.pi := by
  letI : Finite (star Γ x z) := (star_finite Γ h x z).to_subtype
  letI : Finite (ThinPartCellSides.sides Γ x) := (ThinPartCellSides.sides_finite Γ h x).to_subtype
  letI : Fintype (star Γ x z) := Fintype.ofFinite _
  have he := congrArg ENNReal.toReal (star_angular_measure Γ h x z)
  simp only [tsum_fintype] at he ⊢
  have hmeasure (g : star Γ x z) : (volume : Measure Real.Angle) (angles Γ x z g)≠⊤ := by
    rw [sector_corner_sum Γ h x z hz g]
    letI : Fintype (incidentSides Γ x (ThinPartJunctionStars.representative Γ x z g).val) := Fintype.ofFinite _
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.ofReal_ne_top)
  rw [ENNReal.toReal_ofReal Real.two_pi_pos.le,ENNReal.toReal_sum (fun g _ => hmeasure g)] at he
  rw [he]
  apply Finset.sum_congr rfl
  intro g hg
  let q := (ThinPartJunctionStars.representative Γ x z g).val
  have hq : q∈junctions Γ x := representative_junction Γ x z hz g
  have ht' := inverse_sector_measure Γ x z g
  rw [ht',original_sector_real_corner_sum Γ h x q hq]

/-- Reindexing by the proved complete fiber bijection gives the corner sum over every actual representative. -/
theorem fiber_corner_sum (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x z : ℍ) (hz : z∈junctions Γ x) :
    (∑' q : cellFiber Γ x z,∑' a : incidentSides Γ x q.val,
      corner q.val x (otherEndpoint Γ h x q.val a.val))=2*Real.pi := by
  have he := (starEquivFiber Γ h x z).tsum_eq
    (fun q : cellFiber Γ x z => ∑' a : incidentSides Γ x q.val,
      corner q.val x (otherEndpoint Γ h x q.val a.val))
  rw [← he]
  exact quotient_star_corner_sum Γ h x z hz

/-- Every actual projected junction class has its full original metric corner sum exactly 2*pi. -/
theorem quotient_class_corner_sum (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (Q : quotientJunctions Γ x) :
    (∑' q : {q : ℍ | q∈junctions Γ x ∧ ambientProjection Γ q=Q.val},
      ∑' a : incidentSides Γ x q.val,
        corner q.val x (otherEndpoint Γ h x q.val a.val))=2*Real.pi := by
  obtain ⟨z,hz,hzQ⟩ := Q.property
  have hs : {q : ℍ | q∈junctions Γ x ∧ ambientProjection Γ q=Q.val}=cellFiber Γ x z := by
    rw [junction_fiber_eq Γ x z hz,hzQ]
  let e : {q : ℍ | q∈junctions Γ x ∧ ambientProjection Γ q=Q.val} ≃ cellFiber Γ x z :=
    { toFun := fun q => ⟨q.val,hs ▸ q.property⟩
      invFun := fun q => ⟨q.val,hs.symm ▸ q.property⟩
      left_inv := fun q => rfl
      right_inv := fun q => rfl }
  have he := e.tsum_eq
    (fun q : cellFiber Γ x z => ∑' a : incidentSides Γ x q.val,
      corner q.val x (otherEndpoint Γ h x q.val a.val))
  exact he.trans (fiber_corner_sum Γ h x z hz)

end Bolza.ThinPartStarTransport
