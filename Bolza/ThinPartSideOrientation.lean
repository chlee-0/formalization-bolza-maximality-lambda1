/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartBoundaryOrder

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartSideOrientation
open Topology Set
open scoped UpperHalfPlane MatrixGroups
open ThinPartFermi (Plane)
open ThinPartNativeHalfspaces ThinPartUniformizingAction
open ThinPartTriangleSquare (determinant)
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartBisectorMeasure
open ThinPartBisectorIntersections ThinPartCellSides ThinPartCellGluing
open ThinPartBoundaryOrder

/-- Literal signed affine coordinate area, used only to express the actual fractional action. -/
def area (P Q R : Plane) : ℝ :=
  (Q.1-P.1)*(R.2-P.2)-(Q.2-P.2)*(R.1-P.1)

/-- Positive homogeneous denominator of the actual SL2 action in distance coordinates. -/
def matrixWeight (g : SL(2,ℝ)) (P : Plane) : ℝ :=
  (g 1 0)^2*P.2+2*g 1 0*g 1 1*P.1+(g 1 1)^2

/-- The actual fractional action written in the literal distance coordinate plane. -/
def matrixPoint (g : SL(2,ℝ)) (P : Plane) : Plane :=
  ((g 0 0*g 1 0*P.2+(g 0 0*g 1 1+g 0 1*g 1 0)*P.1+g 0 1*g 1 1)/matrixWeight g P,
   ((g 0 0)^2*P.2+2*g 0 0*g 0 1*P.1+(g 0 1)^2)/matrixWeight g P)

theorem matrixWeight_normSq (g : SL(2,ℝ)) (z : ℍ) :
    matrixWeight g (coordinates z)=Complex.normSq ((g 1 0 : ℂ)*(z : ℂ)+(g 1 1 : ℂ)) := by
  simp [matrixWeight,coordinates,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  <;> ring

theorem matrixWeight_pos (g : SL(2,ℝ)) (z : ℍ) : 0<matrixWeight g (coordinates z) := by
  rw [matrixWeight_normSq]
  exact Complex.normSq_pos.mpr (UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ g) z)

/-- Both coordinate formulas follow from the library's actual Moebius action, including norm-square. -/
theorem native_coordinates (g : SL(2,ℝ)) (z : ℍ) :
    coordinates (nativeSL2 g z)=matrixPoint g (coordinates z) := by
  have he : ((nativeSL2 g z : ℍ) : ℂ)=
      ((g 0 0 : ℂ)*(z : ℂ)+(g 0 1 : ℂ))/((g 1 0 : ℂ)*(z : ℂ)+(g 1 1 : ℂ)) := by
    simpa only [nativeSL2_apply,UpperHalfPlane.coe_specialLinearGroup_apply,Algebra.algebraMap_self_apply]
  apply Prod.ext
  · change (((nativeSL2 g z : ℍ) : ℂ).re)=_
    rw [he]
    simp only [Complex.div_re,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,add_zero,sub_zero,UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im,Complex.normSq_apply]
    dsimp [matrixPoint,matrixWeight,coordinates]
    ring
  · have hn : (coordinates (nativeSL2 g z)).2=Complex.normSq ((nativeSL2 g z : ℍ) : ℂ) := by
      simp [coordinates,Complex.normSq_apply,pow_two]
    rw [hn,he,map_div₀]
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,add_zero,sub_zero,UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im]
    dsimp [matrixPoint,matrixWeight,coordinates]
    ring

/-- The literal homogeneous map multiplies signed area by the cubed matrix determinant.
All three actual denominators remain explicit. -/
theorem matrix_area (g : SL(2,ℝ)) (P Q R : Plane)
    (hP : matrixWeight g P≠0) (hQ : matrixWeight g Q≠0) (hR : matrixWeight g R≠0) :
    area (matrixPoint g P) (matrixPoint g Q) (matrixPoint g R)=
      area P Q R/(matrixWeight g P*matrixWeight g Q*matrixWeight g R) := by
  have hg : g 0 0*g 1 1-g 0 1*g 1 0=1 := by
    simpa only [Matrix.det_fin_two] using g.property
  have he : area (matrixPoint g P) (matrixPoint g Q) (matrixPoint g R)=
      (g 0 0*g 1 1-g 0 1*g 1 0)^3*area P Q R/
        (matrixWeight g P*matrixWeight g Q*matrixWeight g R) := by
    dsimp [area,matrixPoint]
    field_simp [hP,hQ,hR]
    dsimp [matrixWeight]
    ring
  simpa only [hg,one_pow,one_mul] using he

/-- The actual SL2 action preserves the sign of every nondegenerate literal coordinate triangle. -/
theorem native_determinant (g : SL(2,ℝ)) (x p q : ℍ) :
    determinant (nativeSL2 g x) (nativeSL2 g p) (nativeSL2 g q)=
      determinant x p q/(matrixWeight g (coordinates x)*matrixWeight g (coordinates p)*
        matrixWeight g (coordinates q)) := by
  change area (coordinates (nativeSL2 g x)) (coordinates (nativeSL2 g p))
    (coordinates (nativeSL2 g q))=_
  rw [native_coordinates,native_coordinates,native_coordinates]
  exact matrix_area g _ _ _ (ne_of_gt (matrixWeight_pos g x))
    (ne_of_gt (matrixWeight_pos g p)) (ne_of_gt (matrixWeight_pos g q))

theorem native_determinant_pos (g : SL(2,ℝ)) (x p q : ℍ) :
    0<determinant (nativeSL2 g x) (nativeSL2 g p) (nativeSL2 g q) ↔ 0<determinant x p q := by
  rw [native_determinant]
  exact div_pos_iff_of_pos_right (mul_pos (mul_pos (matrixWeight_pos g x) (matrixWeight_pos g p)) (matrixWeight_pos g q))

/-- The two actual centers are on opposite signed sides of their actual common bisector.
The positive height factors are derived from the literal distance cuts. -/
theorem bisector_determinants (x y p q : ℍ) (hne : y≠x)
    (hp : dist p x=dist p y) (hq : dist q x=dist q y) :
    x.im*determinant y p q+y.im*determinant x p q=0 := by
  have hp' := (distance_eq_iff_cut p x y).mp hp
  have hq' := (distance_eq_iff_cut q x y).mp hq
  have h1 : (y.im-x.im)*(x.im*determinant y p q+y.im*determinant x p q)=0 := by
    dsimp [determinant,coordinates,cut] at hp' hq' ⊢
    linear_combination ((x.im+y.im)*p.re-x.im*y.re-y.im*x.re)*hq' -
      ((x.im+y.im)*q.re-x.im*y.re-y.im*x.re)*hp'
  by_cases hi : y.im=x.im
  · have hr : y.re≠x.re := by
      intro hr
      apply hne
      apply UpperHalfPlane.ext
      exact Complex.ext hr hi
    have h2 : (2*(x.im*y.re-y.im*x.re))*(x.im*determinant y p q+y.im*determinant x p q)=0 := by
      dsimp [determinant,coordinates,cut] at hp' hq' ⊢
      linear_combination ((x.im+y.im)*(q.re^2+q.im^2)-x.im*(y.re^2+y.im^2)-y.im*(x.re^2+x.im^2))*hp' -
        ((x.im+y.im)*(p.re^2+p.im^2)-x.im*(y.re^2+y.im^2)-y.im*(x.re^2+x.im^2))*hq'
    have hn : 2*(x.im*y.re-y.im*x.re)≠0 := by
      rw [hi,← mul_sub]
      exact mul_ne_zero (by norm_num) (mul_ne_zero x.im_ne_zero (sub_ne_zero.mpr hr))
    exact (mul_eq_zero.mp h2).resolve_left hn
  · exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hi)

/-- Actual bisector endpoint orientation reverses when its first center is replaced by the other. -/
theorem bisector_determinant_neg (x y p q : ℍ) (hne : y≠x)
    (hp : dist p x=dist p y) (hq : dist q x=dist q y) (hd : 0<determinant x p q) :
    determinant y p q<0 := by
  have he := bisector_determinants x y p q hne hp hq
  have hh := mul_pos y.im_pos hd
  nlinarith [x.im_pos]

/-- Actual inverse deck motion reverses the coherently oriented side endpoints.
The supplied SL2 representative is elementwise; no coherent lift is required. -/
theorem inverse_endpoints (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) (g : sides Γ x) (a : SL(2,ℝ))
    (ha : nativeSL2 a=(g.val : ℍ ≃ᵢ ℍ).symm) :
    (g.val : ℍ ≃ᵢ ℍ).symm (first Γ h x g)=last Γ h x (sideInverse Γ x g) ∧
    (g.val : ℍ ≃ᵢ ℍ).symm (last Γ h x g)=first Γ h x (sideInverse Γ x g) := by
  let p := first Γ h x g
  let q := last Γ h x g
  let f := (g.val : ℍ ≃ᵢ ℍ).symm
  let k := sideInverse Γ x g
  have hp : f p∈junctions Γ x∩cellOverlap Γ x k.val := by
    have hh := mem_image_of_mem f (first_mem Γ h x g)
    rw [junction_overlap_paired Γ x g.val g.property.1] at hh
    exact hh
  have hq : f q∈junctions Γ x∩cellOverlap Γ x k.val := by
    have hh := mem_image_of_mem f (last_mem Γ h x g)
    rw [junction_overlap_paired Γ x g.val g.property.1] at hh
    exact hh
  have hn : f p≠f q := fun he => (endpoints Γ h x g).1 (f.injective he)
  have hd : 0<determinant (f x) (f p) (f q) := by
    dsimp only [f]
    rw [← ha]
    exact (native_determinant_pos a x p q).mpr (endpoints Γ h x g).2.2.2
  have hnx : x≠f x := by
    intro he
    exact g.property.1 (inv_eq_one.mp (localDisjoint_free Γ h g.val⁻¹ x he.symm))
  have hpd : dist (f p) (f x)=dist (f p) x := by
    have hh := hp.2
    rw [cellOverlap_eq] at hh
    exact hh.2.symm
  have hqd : dist (f q) (f x)=dist (f q) x := by
    have hh := hq.2
    rw [cellOverlap_eq] at hh
    exact hh.2.symm
  have hd' := bisector_determinant_neg (f x) x (f p) (f q) hnx hpd hqd hd
  rw [(endpoints Γ h x k).2.1] at hp hq
  simp only [mem_insert_iff,mem_singleton_iff] at hp hq
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact (hn (hp.trans hq.symm)).elim
  · have hh := (endpoints Γ h x k).2.2.2
    rw [hp,hq] at hd'
    exact (not_lt_of_gt hh hd').elim
  · exact ⟨hp,hq⟩
  · exact (hn (hp.trans hq.symm)).elim

/-- The established thin-route elementwise representatives supply the actual endpoint reversal. -/
theorem represented_inverse_endpoints (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)]
    (rep : ∀ g : Γ,∃ a : SL(2,ℝ),nativeSL2 a=(g : ℍ ≃ᵢ ℍ))
    (x : ℍ) (g : sides Γ x) :
    (g.val : ℍ ≃ᵢ ℍ).symm (first Γ h x g)=last Γ h x (sideInverse Γ x g) ∧
    (g.val : ℍ ≃ᵢ ℍ).symm (last Γ h x g)=first Γ h x (sideInverse Γ x g) := by
  obtain ⟨a,ha⟩ := rep g.val⁻¹
  exact inverse_endpoints Γ h x g a ha

end Bolza.ThinPartSideOrientation
