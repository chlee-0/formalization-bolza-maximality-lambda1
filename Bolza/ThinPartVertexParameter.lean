/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartResidualPole

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartVertexParameter
open Set Topology Filter MeasureTheory
open scoped ContDiff
open ThinPartFermi (Plane)
open ThinPartCoordinateChambers (V)
open ThinPartGnomonicJacobian (H polarPlane projectPlane point)
open ThinPartCertificateFactors (codeSphere codeRoots)
local notation "W" => V × V

/-- The actual code values, with the signed Q_Z=s/(cos(theta)*H) continuation. -/
def codeData (p : Plane) : W := (codeSphere p,codeRoots p)
def cleared (F : W → ℝ) (p : Plane) : ℝ := ThinPartResidualPole.regularized 2 F (codeData p)
def flatExtension (F : W → ℝ) (p : Plane) : ℝ :=
  -ThinPartStereographicDerivatives.roundCoefficient (projectPlane (polarPlane p))*cleared F p

theorem height_analytic (w : Plane) : AnalyticAt ℝ H w := by
  have hx : ContDiffAt ℝ ω (fun v : Plane => v.1) w := contDiff_fst.contDiffAt
  have hy : ContDiffAt ℝ ω (fun v : Plane => v.2) w := contDiff_snd.contDiffAt
  exact (((contDiffAt_const (c:=(1 : ℝ))).add
    ((hx.mul hx).add (hy.mul hy))).sqrt
      (by change 1+(w.1*w.1+w.2*w.2)≠0; nlinarith [sq_nonneg w.1,sq_nonneg w.2])).analyticAt

theorem polar_analytic (p : Plane) (hc : Real.cos p.2≠0) : AnalyticAt ℝ polarPlane p := by
  have hx : ContDiffAt ℝ ω (fun q : Plane => q.1) p := contDiff_fst.contDiffAt
  have ht : ContDiffAt ℝ ω (fun q : Plane => Real.tan q.2) p :=
    (Real.contDiffAt_tan.mpr hc).comp p contDiff_snd.contDiffAt
  exact (hx.prodMk (hx.mul ht)).analyticAt

theorem codeData_analytic (p : Plane) (hc : Real.cos p.2≠0) : AnalyticAt ℝ codeData p := by
  have hx : ContDiffAt ℝ ω (fun q : Plane => q.1) p := contDiff_fst.contDiffAt
  have hy : ContDiffAt ℝ ω (fun q : Plane => q.2) p := contDiff_snd.contDiffAt
  have ht : ContDiffAt ℝ ω (fun q : Plane => Real.tan q.2) p :=
    (Real.contDiffAt_tan.mpr hc).comp p hy
  have hh : ContDiffAt ℝ ω (fun q => H (polarPlane q)) p :=
    (height_analytic _).contDiffAt.comp p (polar_analytic p hc).contDiffAt
  have hi := hh.inv (ThinPartGnomonicJacobian.H_pos _).ne'
  have hrx : ContDiffAt ℝ ω (fun q : Plane => Real.sqrt (1+(q.1*Real.tan q.2)^2)) p :=
    ((contDiffAt_const (c:=(1 : ℝ))).add ((hx.mul ht).pow 2)).sqrt (by positivity)
  have hry : ContDiffAt ℝ ω (fun q : Plane => Real.sqrt (1+q.1^2)) p :=
    ((contDiffAt_const (c:=(1 : ℝ))).add (hx.pow 2)).sqrt (by positivity)
  have hcos := hy.cos
  apply ContDiffAt.analyticAt
  apply ContDiffAt.prodMk
  · apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact hx.mul hi
    · exact (hx.mul ht).mul hi
    · exact contDiffAt_const.mul hi
  · apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact hrx.mul hi
    · exact hry.mul hi
    · exact (hx.mul (hcos.inv hc)).mul hi

theorem other_root_pos (p : Plane) (i : Fin 3) (hi : i≠2) : 0<(codeData p).2 i := by
  have hh := ThinPartGnomonicJacobian.H_pos (polarPlane p)
  fin_cases i
  · exact div_pos (Real.sqrt_pos.mpr (by positivity)) hh
  · exact div_pos (Real.sqrt_pos.mpr (by positivity)) hh
  · contradiction

/-- Positive-root agreement is used only on the actual open certificate rectangle. -/
theorem codeData_rectangle (p : Plane) (hp : p∈ThinPartGnomonicChamber.rectangle) :
    codeData p=ThinPartBranchDifferentiation.embed (ThinPartCertificateFactors.sphere (point p)) := by
  apply Prod.ext
  · exact (ThinPartCertificateFactors.sphere_point p hp).symm
  · exact (ThinPartCertificateFactors.roots_point p hp).symm

theorem vertex_data (theta : ℝ) : codeData (0,theta)=((![0,0,1],![1,1,0]) : W) := by
  apply Prod.ext <;> ext i <;> fin_cases i <;>
    norm_num [codeData,codeSphere,codeRoots,H,polarPlane]

theorem cleared_analytic (F : W → ℝ) (p : Plane) (hc : Real.cos p.2≠0)
    (hF : AnalyticAt ℝ F (codeData p)) : AnalyticAt ℝ (cleared F) p := by
  have hr := ThinPartResidualPole.regularized_analyticAt 2 F (codeData p) hF
    (fun n hn => (other_root_pos p n hn).ne')
  exact hr.comp (codeData_analytic p hc)

theorem projection_analytic (w : Plane) : AnalyticAt ℝ projectPlane w := by
  have hh : ContDiffAt ℝ ω (fun v => H v+1) w := (height_analytic w).contDiffAt.add contDiffAt_const
  have hn : H w+1≠0 := ne_of_gt (by linarith [ThinPartGnomonicJacobian.H_pos w])
  have hx : ContDiffAt ℝ ω (fun v : Plane => v.1) w := contDiff_fst.contDiffAt
  have hy : ContDiffAt ℝ ω (fun v : Plane => v.2) w := contDiff_snd.contDiffAt
  exact ((hx.mul (hh.inv hn)).prodMk (hy.mul (hh.inv hn))).analyticAt

theorem round_analytic (z : Plane) : AnalyticAt ℝ ThinPartStereographicDerivatives.roundCoefficient z := by
  have hx : ContDiffAt ℝ ω (fun v : Plane => v.1) z := contDiff_fst.contDiffAt
  have hy : ContDiffAt ℝ ω (fun v : Plane => v.2) z := contDiff_snd.contDiffAt
  have hd := ((contDiffAt_const (c:=(1 : ℝ))).add (hx.pow 2)).add (hy.pow 2)
  have hi := hd.inv (ThinPartStereographicDerivatives.denominator_pos z).ne'
  exact ((contDiffAt_const (c:=(4 : ℝ))).mul (hi.pow 2)).analyticAt

theorem flatExtension_analytic (F : W → ℝ) (p : Plane) (hc : Real.cos p.2≠0)
    (hF : AnalyticAt ℝ F (codeData p)) : AnalyticAt ℝ (flatExtension F) p := by
  have hw := (round_analytic _).comp ((projection_analytic _).comp (polar_analytic p hc))
  exact hw.neg.mul (cleared_analytic F p hc hF)

theorem finite_parameter_extension {ι : Type*} (s : Finset ι) (coef : ι → ℝ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (p : Plane)
    (hc : Real.cos p.2≠0) :
    let F := fun (P Q : V) => ∑ l∈s,coef l*
      (P k^(2*a l+1)*(P i^2*P j^2)^(b l)*Q k^(c l : ℕ)*(Q i*Q j)^(d l : ℕ))
    AnalyticAt ℝ (flatExtension (fun z : W => F z.1 z.2)) p ∧
    ∀ q∈ThinPartGnomonicChamber.rectangle,
      flatExtension (fun z : W => F z.1 z.2) q=
        ThinPartCertificateFactors.roots (point q) 2*
          ThinPartConformalLaplacian.flatLaplacian (ThinPartCertificateFactors.evaluate F) (point q) := by
  dsimp only
  constructor
  · exact flatExtension_analytic _ p hc (ThinPartResidualPole.finite_six_smooth s coef a b c d i j k).contDiffAt.analyticAt
  · intro q hq
    rw [ThinPartResidualPole.finite_regularized_laplacian s coef a b c d i j k 2 (point q)
      (by rw [←ThinPartGnomonicJacobian.point_image]; exact ⟨q,hq,rfl⟩)]
    simp only [flatExtension,cleared,codeData_rectangle q hq,←ThinPartGnomonicJacobian.point_eq q hq]

theorem vertex_model :
    let p : Plane := (0,Real.pi/8)
    (codeData p).2 2=0 ∧ flatExtension (fun z : W => z.1 2*z.2 2) p= -4 ∧
      AnalyticAt ℝ (flatExtension (fun z : W => z.1 2*z.2 2)) p := by
  dsimp only
  have hc : Real.cos (Real.pi/8)≠0 := (Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [Real.pi_pos],by nlinarith [Real.pi_pos]⟩).ne'
  refine ⟨?_,?_,flatExtension_analytic _ _ hc ?_⟩
  · rw [vertex_data]; rfl
  · rw [flatExtension,cleared,vertex_data,ThinPartResidualPole.product_regularized]
    norm_num [projectPlane,polarPlane,H,ThinPartStereographicDerivatives.roundCoefficient,
      ThinPartStereographicDerivatives.reciprocal,ThinPartStereographicDerivatives.denominator]
  · exact (((ThinPartResidualPole.Pproj 2).contDiff).mul (ThinPartResidualPole.Qproj 2).contDiff).contDiffAt.analyticAt


/-- The continued third root is signed across the vertex. -/
theorem signed_root_negative (p : Plane) (hs : p.1<0) (hc : 0<Real.cos p.2) :
    (codeData p).2 2<0 :=
  div_neg_of_neg_of_pos (div_neg_of_neg_of_pos hs hc) (ThinPartGnomonicJacobian.H_pos _)

/-- Outside the positive-radius rectangle the analytic continuation is not
silently identified with positive stereographic square-root substitution. -/
theorem signed_not_positive (p : Plane) (hs : p.1<0) (hc : 0<Real.cos p.2) :
    codeData p≠ThinPartBranchDifferentiation.embed
      (ThinPartCertificateFactors.sphere (projectPlane (polarPlane p))) := by
  intro he
  have hn : 0≤(ThinPartBranchDifferentiation.embed
      (ThinPartCertificateFactors.sphere (projectPlane (polarPlane p)))).2 2 :=
    Real.sqrt_nonneg _
  rw [←he] at hn
  linarith [signed_root_negative p hs hc]

end Bolza.ThinPartVertexParameter
