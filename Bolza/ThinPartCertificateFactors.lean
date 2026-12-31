/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartCertificateEnergy

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartCertificateFactors
open Set Topology MeasureTheory
open ThinPartFermi (Plane)
open ThinPartGnomonicChamber ThinPartGnomonicJacobian
local notation "Φ" => ThinPartRealModel.coordinates
local notation "T" => Φ '' ThinPartChamberTopology.domain

/-- Actual stereographic sphere coordinates in the Python order X,Y,Z. -/
def sphere (z : Plane) : Fin 3 → ℝ := ThinPartStereographicWalls.stereo ((Φ).symm z)
/-- Positive real branch factors of those actual sphere coordinates. -/
def roots (z : Plane) (i : Fin 3) : ℝ := Real.sqrt (1-(sphere z i)^2)
/-- The literal code values before any Jet arithmetic, in order X,Y,Z. -/
def codeSphere (p : Plane) : Fin 3 → ℝ :=
  ![p.1/H (polarPlane p),p.1*Real.tan p.2/H (polarPlane p),1/H (polarPlane p)]
def codeRoots (p : Plane) : Fin 3 → ℝ :=
  ![Real.sqrt (1+(p.1*Real.tan p.2)^2)/H (polarPlane p),
    Real.sqrt (1+p.1^2)/H (polarPlane p),(p.1/Real.cos p.2)/H (polarPlane p)]

theorem sphere_point (p : Plane) (hp : p∈rectangle) : sphere (point p)=codeSphere p := by
  have hh : H (polarPlane p)=height (polar p) := H_eq _
  obtain ⟨hx,hy,hz⟩ := stereo_project (polar p)
  rw [←chamberPoint_eq p hp] at hx hy hz
  ext i
  fin_cases i
  · simpa [sphere,point,codeSphere,hh,polar] using hx
  · simpa [sphere,point,codeSphere,hh,polar] using hy
  · simpa [sphere,point,codeSphere,hh,polar] using hz

/-- The first two branch identities hold for all Cartesian gnomonic inputs. -/
theorem cartesian_roots (w : ℂ) :
    Real.sqrt (1-(w.re/height w)^2)=Real.sqrt (1+w.im^2)/height w ∧
    Real.sqrt (1-(w.im/height w)^2)=Real.sqrt (1+w.re^2)/height w := by
  have hh := height_pos w
  have hs : height w^2=1+w.re^2+w.im^2 := by
    simpa [Complex.normSq_apply,pow_two,add_assoc] using height_sq w
  have hx : 0≤1+w.re^2 := by positivity
  have hy : 0≤1+w.im^2 := by positivity
  have solve (a b : ℝ) (hb : 0≤b) (he : height w^2=1+a^2+(b-1)) :
      Real.sqrt (1-(a/height w)^2)=Real.sqrt b/height w := by
    apply (Real.sqrt_eq_iff_eq_sq _ (div_nonneg (Real.sqrt_nonneg _) hh.le)).mpr
    · simp only [div_pow,Real.sq_sqrt hb]
      field_simp
      nlinarith [he]
    · apply sub_nonneg.mpr
      rw [div_pow]
      exact (div_le_one (sq_pos_of_pos hh)).mpr (by nlinarith [he])
  exact ⟨solve _ _ hy (by nlinarith [hs]),solve _ _ hx (by nlinarith [hs])⟩

theorem roots_point (p : Plane) (hp : p∈rectangle) : roots (point p)=codeRoots p := by
  have hh : H (polarPlane p)=height (polar p) := H_eq _
  have hr := cartesian_roots (polar p)
  have hc := cos_pos p hp
  have hheight := H_polar p hp
  have hsq : H (polarPlane p)^2=1+(p.1/Real.cos p.2)^2 := by
    rw [hheight,Real.sq_sqrt (by positivity)]
  have hz : Real.sqrt (1-(1/H (polarPlane p))^2)=
      (p.1/Real.cos p.2)/H (polarPlane p) := by
    have hhpos := H_pos (polarPlane p)
    have hnon : 0≤1-(1/H (polarPlane p))^2 := by
      rw [div_pow]; apply sub_nonneg.mpr
      exact (div_le_one (sq_pos_of_pos hhpos)).mpr (by nlinarith [hsq])
    apply (Real.sqrt_eq_iff_eq_sq hnon (div_nonneg (div_nonneg hp.1.1.le hc.le) hhpos.le)).mpr
    have hrel : H (polarPlane p)^2*Real.cos p.2^2=Real.cos p.2^2+p.1^2 := by
      rw [hsq]; field_simp
    field_simp
    nlinarith [hrel]
  funext i
  unfold roots
  rw [sphere_point p hp]
  fin_cases i
  · simpa [codeSphere,codeRoots,hh,polar] using hr.1
  · simpa [codeSphere,codeRoots,hh,polar] using hr.2
  · simpa [codeSphere,codeRoots] using hz

theorem codeRoots_pos (p : Plane) (hp : p∈rectangle) (i : Fin 3) : 0<codeRoots p i := by
  have hh := H_pos (polarPlane p)
  have hc := cos_pos p hp
  fin_cases i <;> simp only [codeRoots,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  · exact div_pos (Real.sqrt_pos.mpr (by positivity)) hh
  · exact div_pos (Real.sqrt_pos.mpr (by positivity)) hh
  · exact div_pos (div_pos hp.1.1 hc) hh

theorem roots_pos (z : Plane) (hz : z∈T) (i : Fin 3) : 0<roots z i := by
  obtain ⟨p,hp,rfl⟩ := (show z∈point '' rectangle by rw [point_image]; exact hz)
  rw [roots_point p hp]
  exact codeRoots_pos p hp i

theorem sphere_sq_lt (z : Plane) (hz : z∈T) (i : Fin 3) : (sphere z i)^2<1 := by
  have h := Real.sqrt_pos.mp (roots_pos z hz i)
  linarith

theorem sphere_differentiable (z : Plane) (i : Fin 3) :
    DifferentiableAt ℝ (fun w => sphere w i) z := by
  have hx : DifferentiableAt ℝ (fun w : Plane => w.1) z := differentiable_fst.differentiableAt
  have hy : DifferentiableAt ℝ (fun w : Plane => w.2) z := differentiable_snd.differentiableAt
  have hd := (differentiableAt_const (1 : ℝ)).add ((hx.pow 2).add (hy.pow 2))
  have hn : 1+(z.1^2+z.2^2)≠0 := ne_of_gt (by positivity)
  fin_cases i
  · convert (hx.const_mul 2).mul (hd.inv hn) using 1 <;>
      simp [sphere,ThinPartStereographicWalls.stereo,ThinPartRealModel.coordinates,Complex.normSq_apply,pow_two,div_eq_mul_inv] <;> try (funext w; rfl)
  · convert (hy.const_mul 2).mul (hd.inv hn) using 1 <;>
      simp [sphere,ThinPartStereographicWalls.stereo,ThinPartRealModel.coordinates,Complex.normSq_apply,pow_two,div_eq_mul_inv] <;> try (funext w; rfl)
  · convert ((differentiableAt_const (1 : ℝ)).sub ((hx.pow 2).add (hy.pow 2))).mul (hd.inv hn) using 1 <;>
      simp [sphere,ThinPartStereographicWalls.stereo,ThinPartRealModel.coordinates,Complex.normSq_apply,pow_two,div_eq_mul_inv] <;> try (funext w; rfl)

theorem roots_differentiable (z : Plane) (hz : z∈T) (i : Fin 3) :
    DifferentiableAt ℝ (fun w => roots w i) z :=
  ((differentiableAt_const (1 : ℝ)).sub ((sphere_differentiable z i).pow 2)).sqrt
    (by change 1-(sphere z i)^2≠0; have h := sphere_sq_lt z hz i; linarith)

/-- Any evaluator of the six literal coordinates has exactly the code values.
This includes every cyclic axial term and finite coefficient sum without
introducing a second definition of EquivariantTrial.component. -/
theorem evaluation_point (F : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (p : Plane) (hp : p∈rectangle) :
    F (sphere (point p)) (roots (point p))=F (codeSphere p) (codeRoots p) := by
  rw [sphere_point p hp,roots_point p hp]

/-- Literal axial formula from component(), for every choice of coordinate indices.
The named compact-curve component still awaits the cold joint integration. -/
theorem axial_differentiable (a b : ℕ) (c d : Fin 2) (i j k : Fin 3)
    (z : Plane) (hz : z∈T) : DifferentiableAt ℝ (fun w =>
      (sphere w k)^(2*a+1)*((sphere w i)^2*(sphere w j)^2)^b*
        (roots w k)^(c : ℕ)*((roots w i)*(roots w j))^(d : ℕ)) z :=
  ((((sphere_differentiable z k).pow _).mul
    ((((sphere_differentiable z i).pow 2).mul ((sphere_differentiable z j).pow 2)).pow _)).mul
    ((roots_differentiable z hz k).pow _)).mul
    (((roots_differentiable z hz i).mul (roots_differentiable z hz j)).pow _)

/-- Evaluate any literal finite trial formula on actual coordinates and roots. -/
def evaluate (F : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) (z : Plane) : ℝ :=
  F (sphere z) (roots z)
def codeEvaluate (F : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) (p : Plane) : ℝ :=
  F (codeSphere p) (codeRoots p)

theorem evaluation_fderiv (F : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (p : Plane) (hp : p∈rectangle) :
    fderiv ℝ (codeEvaluate F) p=fderiv ℝ (evaluate F ∘ point) p := by
  have he : codeEvaluate F =ᶠ[nhds p] evaluate F ∘ point := by
    filter_upwards [rectangle_open.mem_nhds hp] with q hq
    exact (evaluation_point F q hq).symm
  exact he.fderiv_eq

/-- These are derivatives of the concrete code value function, not supplied Jets. -/
theorem code_scaled_energy (F : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (hf : ∀ z∈T,DifferentiableAt ℝ (evaluate F) z) :
    (∫ z in T,(fderiv ℝ (evaluate F) z (1,0))^2+(fderiv ℝ (evaluate F) z (0,1))^2)=
      ∫ p in rectangle,(ThinPartCertificateEnergy.scaledExpression p.1
        (ThinPartCertificateEnergy.ell p) (Real.tan p.2)
        (fderiv ℝ (codeEvaluate F) p (1,0)) (fderiv ℝ (codeEvaluate F) p (0,1))).re := by
  rw [ThinPartCertificateEnergy.regularStiffness_integral (evaluate F) hf]
  apply setIntegral_congr_fun rectangle_open.measurableSet
  intro p hp
  dsimp only
  rw [evaluation_fderiv F p hp]
  rfl

/-- All exponents and finite coefficients in component() are admitted literally;
indices include all three cyclic PERMS, without identifying X,Y,Z with Z,X,Y. -/
theorem finite_axial_differentiable {ι : Type*} (s : Finset ι) (coef : ι → ℝ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (z : Plane) (hz : z∈T) :
    DifferentiableAt ℝ (evaluate (fun P Q => ∑ t∈s,coef t*
      (P k^(2*a t+1)*(P i^2*P j^2)^(b t)*Q k^(c t : ℕ)*(Q i*Q j)^(d t : ℕ)))) z := by
  unfold evaluate
  apply DifferentiableAt.fun_sum
  intro t ht
  exact (axial_differentiable (a t) (b t) (c t) (d t) i j k z hz).const_mul (coef t)

theorem finite_axial_dirichlet {ι : Type*} (s : Finset ι) (coef : ι → ℝ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) :
    let F := fun (P Q : Fin 3 → ℝ) => ∑ t∈s,coef t*
      (P k^(2*a t+1)*(P i^2*P j^2)^(b t)*Q k^(c t : ℕ)*(Q i*Q j)^(d t : ℕ))
    (∫ z in T,(fderiv ℝ (evaluate F) z (1,0))^2+(fderiv ℝ (evaluate F) z (0,1))^2)=
      ∫ p in rectangle,(ThinPartCertificateEnergy.scaledExpression p.1
        (ThinPartCertificateEnergy.ell p) (Real.tan p.2)
        (fderiv ℝ (codeEvaluate F) p (1,0)) (fderiv ℝ (codeEvaluate F) p (0,1))).re := by
  dsimp only
  exact code_scaled_energy _ (finite_axial_differentiable s coef a b c d i j k)

/-- A genuine branch-bearing axial term is positive at actual inverse parameters. -/
theorem interior_model :
    let p := unpolar (unproject (⟨1/4,1/8⟩ : ℂ))
    0<codeEvaluate (fun P Q => P 2*Q 2) p ∧
      codeEvaluate (fun P Q => P 2*Q 2) p=evaluate (fun P Q => P 2*Q 2) (point p) := by
  dsimp only
  let p := unpolar (unproject (⟨1/4,1/8⟩ : ℂ))
  change 0<codeEvaluate (fun P Q => P 2*Q 2) p ∧ _
  have hp : p∈rectangle := ThinPartGnomonicChamber.interior_model.1
  constructor
  · exact mul_pos (one_div_pos.mpr (H_pos _)) (codeRoots_pos p hp 2)
  · exact (evaluation_point (fun (P Q : Fin 3 → ℝ) => P 2*Q 2) p hp).symm

end Bolza.ThinPartCertificateFactors
