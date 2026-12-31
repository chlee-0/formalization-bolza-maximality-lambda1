/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartUniformizingAction

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartHyperbolicNormalForm
open scoped UpperHalfPlane MatrixGroups
open ThinPartUniformizingAction ThinPartEmbeddedCollar

/-- Literal real matrix trace. -/
def trace (g : SL(2,ℝ)) : ℝ := g 0 0+g 1 1

theorem trace_eq (g : SL(2,ℝ)) : trace g = Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℝ) := by
  simp [trace,Matrix.trace_fin_two]

theorem determinant (g : SL(2,ℝ)) : g 0 0*g 1 1-g 0 1*g 1 0 = 1 := by
  simpa only [Matrix.det_fin_two] using g.det_coe

/-- The expanding real eigenvalue for a trace greater than two. -/
def root (t : ℝ) : ℝ := (t+Real.sqrt (t^2-4))/2

theorem root_data (t : ℝ) (ht : 2 < t) :
    1 < root t ∧ root t+ (root t)⁻¹ = t := by
  have hp : 0 < t^2-4 := by nlinarith
  have hs := Real.sq_sqrt hp.le
  have hsp := Real.sqrt_pos.mpr hp
  have hr : 1 < root t := by dsimp [root]; linarith
  have hm : root t*((t-Real.sqrt (t^2-4))/2) = 1 := by dsimp [root]; nlinarith
  have hi : (root t)⁻¹ = (t-Real.sqrt (t^2-4))/2 := inv_eq_of_mul_eq_one_right hm
  exact ⟨hr,by rw [hi]; dsimp [root]; ring⟩

/-- An explicit determinant-one eigenbasis when the lower-left entry is nonzero. -/
theorem diagonalizer (g : SL(2,ℝ)) (l : ℝ) (hl : 1 < l)
    (ht : trace g = l+l⁻¹) (hc : g 1 0 ≠ 0) :
    ∃ p : SL(2,ℝ), g*p = p*Matrix.SpecialLinearGroup.diag2 l (ne_of_gt (lt_trans zero_lt_one hl)) := by
  let d : ℝ := g 1 0*(l-l⁻¹)
  have hln : l ≠ 0 := ne_of_gt (lt_trans zero_lt_one hl)
  have hinv : l⁻¹ < 1 := (inv_lt_one₀ (lt_trans zero_lt_one hl)).mpr hl
  have hd : d ≠ 0 := mul_ne_zero hc (sub_ne_zero.mpr (ne_of_gt (by linarith)))
  have he (k : ℝ) (hk : k=l ∨ k=l⁻¹) :
      g 0 0*(k-g 1 1)+g 0 1*g 1 0 = k*(k-g 1 1) := by
    have ht' : g 0 0+g 1 1 = l+l⁻¹ := ht
    have hp : l*l⁻¹ = 1 := mul_inv_cancel₀ hln
    rcases hk with hk | hk
    · rw [hk]
      linear_combination l*ht' - determinant g + hp
    · rw [hk]
      linear_combination l⁻¹*ht' - determinant g + hp
  let m : Matrix (Fin 2) (Fin 2) ℝ := !![(l-g 1 1)/d,l⁻¹-g 1 1;g 1 0/d,g 1 0]
  have hdet : m.det = 1 := by
    rw [Matrix.det_fin_two]
    change ((l-g 1 1)/d)*(g 1 0)-(l⁻¹-g 1 1)*(g 1 0/d) = 1
    calc
      _ = ((l-l⁻¹)*g 1 0)/d := by ring
      _ = d/d := by congr 1; dsimp [d]; ring
      _ = 1 := div_self hd
  refine ⟨⟨m,hdet⟩,?_⟩
  apply Subtype.ext
  change (g : Matrix (Fin 2) (Fin 2) ℝ)*m = m*(Matrix.SpecialLinearGroup.diag2 l hln : Matrix (Fin 2) (Fin 2) ℝ)
  simp only [Matrix.SpecialLinearGroup.diag2_coe',m]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_fin_one,mul_zero,zero_mul,zero_add,add_zero]
  · change g 0 0*((l-g 1 1)/d)+g 0 1*(g 1 0/d) = ((l-g 1 1)/d)*l
    calc
      _ = (g 0 0*(l-g 1 1)+g 0 1*g 1 0)/d := by ring
      _ = l*(l-g 1 1)/d := by rw [he l (Or.inl rfl)]
      _ = _ := by ring
  · change g 0 0*(l⁻¹-g 1 1)+g 0 1*g 1 0 = (l⁻¹-g 1 1)*l⁻¹
    rw [he _ (Or.inr rfl),mul_comm]
  · change g 1 0*((l-g 1 1)/d)+g 1 1*(g 1 0/d) = (g 1 0/d)*l
    ring
  · change g 1 0*(l⁻¹-g 1 1)+g 1 1*g 1 0 = g 1 0*l⁻¹
    ring

/-- Fixed determinant-one changes of basis handle zero off-diagonal entries. -/
def rotation : SL(2,ℝ) := ⟨!![0,-1;1,0],by norm_num⟩
def shear : SL(2,ℝ) := ⟨!![1,0;1,1],by norm_num⟩

def conjugate (g p : SL(2,ℝ)) : SL(2,ℝ) := p⁻¹*g*p

theorem trace_conjugate (g p : SL(2,ℝ)) : trace (conjugate g p) = trace g := by
  calc
    trace (conjugate g p) = Matrix.trace
        (((p⁻¹*g : SL(2,ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)*(p : Matrix (Fin 2) (Fin 2) ℝ)) := by
      rw [trace_eq]; rfl
    _ = Matrix.trace ((p : Matrix (Fin 2) (Fin 2) ℝ)*
        ((p⁻¹*g : SL(2,ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) := Matrix.trace_mul_comm _ _
    _ = trace (p*(p⁻¹*g)) := by rw [trace_eq]; rfl
    _ = trace g := by rw [mul_inv_cancel_left]

theorem rotation_lower (g : SL(2,ℝ)) : conjugate g rotation 1 0 = -g 0 1 := by
  simp [conjugate, rotation, Matrix.SpecialLinearGroup.SL2_inv_expl,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Matrix.vecMul_apply_eq_sum,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

theorem shear_lower (g : SL(2,ℝ)) (hb : g 0 1 = 0) (hc : g 1 0 = 0) :
    conjugate g shear 1 0 = g 1 1-g 0 0 := by
  simp [conjugate, shear, Matrix.SpecialLinearGroup.SL2_inv_expl,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Matrix.vecMul_apply_eq_sum,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    hb, hc, sub_eq_add_neg, add_comm]

/-- A trace greater than two excludes scalars and gives a basis with nonzero lower-left entry. -/
theorem nonzero_lower (g : SL(2,ℝ)) (ht : 2 < trace g) :
    ∃ p : SL(2,ℝ), conjugate g p 1 0 ≠ 0 := by
  by_cases hc : g 1 0 = 0
  · by_cases hb : g 0 1 = 0
    · refine ⟨shear,?_⟩
      rw [shear_lower g hb hc]
      intro he
      have hd := determinant g
      have hh : g 1 1 = g 0 0 := sub_eq_zero.mp he
      dsimp [trace] at ht
      rw [hb,hc,hh] at hd
      nlinarith
    · exact ⟨rotation,by rw [rotation_lower]; exact neg_ne_zero.mpr hb⟩
  · exact ⟨1,by simpa [conjugate] using hc⟩

/-- Every positive-trace hyperbolic matrix has an actual SL2 diagonal period normal form. -/
theorem positive_normal_form (g : SL(2,ℝ)) (ht : 2 < trace g) :
    ∃ ell > 0, ∃ p : SL(2,ℝ), conjugate g p = periodMatrix ell := by
  obtain ⟨b,hb⟩ := nonzero_lower g ht
  let l := root (trace g)
  obtain ⟨hl,htl⟩ := root_data (trace g) ht
  obtain ⟨p,hp⟩ := diagonalizer (conjugate g b) l hl
    ((trace_conjugate g b).trans htl.symm) hb
  have he : conjugate (conjugate g b) p = Matrix.SpecialLinearGroup.diag2 l (ne_of_gt (lt_trans zero_lt_one hl)) := by
    change p⁻¹*(conjugate g b)*p = _
    rw [mul_assoc,hp,← mul_assoc,inv_mul_cancel,one_mul]
  refine ⟨2*Real.log l,mul_pos (by norm_num) (Real.log_pos hl),b*p,?_⟩
  have hh : conjugate g (b*p) = conjugate (conjugate g b) p := by simp [conjugate,mul_assoc]
  rw [hh,he]
  have hlog : Real.exp (2*Real.log l/2) = l := by
    rw [show 2*Real.log l/2 = Real.log l by ring,Real.exp_log (lt_trans zero_lt_one hl)]
  apply Subtype.ext
  simp only [periodMatrix,Matrix.SpecialLinearGroup.diag2_coe',hlog]

/-- Both signs of a hyperbolic lift are retained. No primitivity or simple-geodesic claim is made. -/
theorem signed_normal_form (g : SL(2,ℝ)) (ht : 2 < |trace g|) :
    ∃ ell > 0, ∃ p : SL(2,ℝ),
      conjugate g p = periodMatrix ell ∨ conjugate g p = -periodMatrix ell := by
  rcases lt_abs.mp ht with hp | hn
  · obtain ⟨ell,hell,p,hp⟩ := positive_normal_form g hp
    exact ⟨ell,hell,p,Or.inl hp⟩
  · have hneg : trace (-g) = -trace g := by
      change -g 0 0 + -g 1 1 = -(g 0 0+g 1 1)
      ring
    obtain ⟨ell,hell,p,hp⟩ := positive_normal_form (-g) (by rw [hneg]; linarith)
    refine ⟨ell,hell,p,Or.inr ?_⟩
    have he : conjugate (-g) p = -conjugate g p := by simp [conjugate]
    rw [he] at hp
    exact neg_eq_iff_eq_neg.mp hp

/-- The signed matrix normal form has one and the same actual native conjugacy. -/
theorem native_normal_form (g : SL(2,ℝ)) (ht : 2 < |trace g|) :
    ∃ ell > 0, ∃ p : SL(2,ℝ),
      (nativeSL2 p)⁻¹*nativeSL2 g*nativeSL2 p = nativeSL2 (periodMatrix ell) := by
  obtain ⟨ell,hell,p,hp | hp⟩ := signed_normal_form g ht
  · exact ⟨ell,hell,p,by simpa only [conjugate,map_mul,map_inv] using congrArg nativeSL2 hp⟩
  · exact ⟨ell,hell,p,by simpa only [conjugate,map_mul,map_inv,nativeSL2_neg] using congrArg nativeSL2 hp⟩

/-- The actual matrix subgroup after normalizing the selected axis. -/
def normalizedGroup (Λ : Subgroup SL(2,ℝ)) (p : SL(2,ℝ)) : Subgroup SL(2,ℝ) :=
  Λ.map (MulAut.conj p⁻¹).toMonoidHom

theorem conjugate_mem (Λ : Subgroup SL(2,ℝ)) (p g : SL(2,ℝ)) (hg : g ∈ Λ) :
    conjugate g p ∈ normalizedGroup Λ p := by
  exact ⟨g,hg,by simp [conjugate,MulAut.conj_apply]⟩

/-- The normal form supplies literal signed period membership for the existing collar adapter. -/
theorem subgroup_period (Λ : Subgroup SL(2,ℝ)) (g : SL(2,ℝ))
    (hg : g ∈ Λ) (ht : 2 < |trace g|) :
    ∃ ell > 0, ∃ p : SL(2,ℝ),
      periodMatrix ell ∈ normalizedGroup Λ p ∨ -periodMatrix ell ∈ normalizedGroup Λ p := by
  obtain ⟨ell,hell,p,hp | hp⟩ := signed_normal_form g ht
  · exact ⟨ell,hell,p,Or.inl (hp ▸ conjugate_mem Λ p g hg)⟩
  · exact ⟨ell,hell,p,Or.inr (hp ▸ conjugate_mem Λ p g hg)⟩

/-- The actual conjugated core point has native displacement equal to the positive period. -/
theorem axis_displacement (g : SL(2,ℝ)) (ht : 2 < |trace g|) :
    ∃ ell > 0, ∃ p : SL(2,ℝ),
      (nativeSL2 p)⁻¹*nativeSL2 g*nativeSL2 p = nativeSL2 (periodMatrix ell) ∧
      dist (nativeSL2 p UpperHalfPlane.I)
        (nativeSL2 g (nativeSL2 p UpperHalfPlane.I)) = ell := by
  obtain ⟨ell,hell,p,hp⟩ := native_normal_form g ht
  refine ⟨ell,hell,p,hp,?_⟩
  have he : nativeSL2 g*nativeSL2 p = nativeSL2 p*nativeSL2 (periodMatrix ell) := by
    calc
      _ = nativeSL2 p*((nativeSL2 p)⁻¹*nativeSL2 g*nativeSL2 p) := by group
      _ = _ := by rw [hp]
  have hf := congrArg (fun f : ℍ ≃ᵢ ℍ => f UpperHalfPlane.I) he
  change nativeSL2 g (nativeSL2 p UpperHalfPlane.I) =
    nativeSL2 p (nativeSL2 (periodMatrix ell) UpperHalfPlane.I) at hf
  rw [hf,(nativeSL2 p).dist_eq,periodMatrix_displacement ell hell]

/-- Native displacement of the literal period is bounded below everywhere by its positive period. -/
theorem period_lower_bound (ell : ℝ) (hell : 0 < ell) (z : ℍ) :
    ell ≤ dist z (nativeSL2 (periodMatrix ell) z) := by
  letI : NeZero ell := ⟨ne_of_gt hell⟩
  rw [periodMatrix_native]
  change ell ≤ dist z (ThinPartFermi.dilation (ell*1) z)
  rw [mul_one]
  have hi : (ThinPartFermi.dilation ell z).im = Real.exp ell*z.im := by
    change (Real.exp ell • (z : ℂ)).im = _
    simp only [Complex.real_smul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,UpperHalfPlane.coe_im,zero_mul,add_zero]
  have hd := UpperHalfPlane.dist_log_im_le z (ThinPartFermi.dilation ell z)
  rw [hi,Real.log_mul (Real.exp_ne_zero _) z.im_ne_zero,Real.log_exp,Real.dist_eq] at hd
  have he : Real.log z.im-(ell+Real.log z.im) = -ell := by ring
  simpa only [he,abs_neg,abs_of_pos hell] using hd

/-- Actual native period conjugacy transports the checked global period lower bound. -/
theorem normalized_lower_bound (g p : SL(2,ℝ)) (ell : ℝ) (hell : 0 < ell)
    (hp : (nativeSL2 p)⁻¹*nativeSL2 g*nativeSL2 p = nativeSL2 (periodMatrix ell))
    (z : ℍ) : ell ≤ dist z (nativeSL2 g z) := by
  have he : nativeSL2 g*nativeSL2 p = nativeSL2 p*nativeSL2 (periodMatrix ell) := by
    calc
      _ = nativeSL2 p*((nativeSL2 p)⁻¹*nativeSL2 g*nativeSL2 p) := by group
      _ = _ := by rw [hp]
  let u : ℍ := (nativeSL2 p).symm z
  have hz : nativeSL2 p u = z := (nativeSL2 p).apply_symm_apply z
  have hf := congrArg (fun f : ℍ ≃ᵢ ℍ => f u) he
  change nativeSL2 g (nativeSL2 p u) = nativeSL2 p (nativeSL2 (periodMatrix ell) u) at hf
  rw [hz] at hf
  calc
    ell ≤ dist u (nativeSL2 (periodMatrix ell) u) := period_lower_bound ell hell u
    _ = dist (nativeSL2 p u) (nativeSL2 p (nativeSL2 (periodMatrix ell) u)) :=
      (nativeSL2 p).dist_eq _ _ |>.symm
    _ = dist z (nativeSL2 g z) := by rw [hz,← hf]

/-- The trace-derived period is the actual minimum native displacement, attained on its conjugated axis. -/
theorem minimum_displacement (g : SL(2,ℝ)) (ht : 2 < |trace g|) :
    ∃ ell > 0, ∃ p : SL(2,ℝ),
      (∀ z : ℍ, ell ≤ dist z (nativeSL2 g z)) ∧
      dist (nativeSL2 p UpperHalfPlane.I)
        (nativeSL2 g (nativeSL2 p UpperHalfPlane.I)) = ell := by
  obtain ⟨ell,hell,p,hp,hd⟩ := axis_displacement g ht
  refine ⟨ell,hell,p,?_,hd⟩
  exact normalized_lower_bound g p ell hell hp

/-- A genuinely hyperbolic, nondiagonal determinant-one matrix tests the normal form. -/
def genuineMatrix : SL(2,ℝ) := ⟨!![2,1;1,1],by norm_num⟩

theorem genuine_axis : ∃ ell > 0, ∃ p : SL(2,ℝ),
    dist (nativeSL2 p UpperHalfPlane.I)
      (nativeSL2 genuineMatrix (nativeSL2 p UpperHalfPlane.I)) = ell := by
  obtain ⟨ell,hell,p,_,hd⟩ := axis_displacement genuineMatrix (by norm_num [trace,genuineMatrix])
  exact ⟨ell,hell,p,hd⟩

theorem genuine_negative : ∃ ell > 0, ∃ p : SL(2,ℝ),
    (nativeSL2 p)⁻¹*nativeSL2 (-genuineMatrix)*nativeSL2 p = nativeSL2 (periodMatrix ell) :=
  native_normal_form (-genuineMatrix) (by norm_num [trace,genuineMatrix])

end Bolza.ThinPartHyperbolicNormalForm
