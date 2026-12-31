/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartEllipseBoxes

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartEllipsePerturbation
open Set Complex MeasureTheory
open ThinPartEllipseDomain (ellipse major minor)
open ThinPartEllipseFrontier (boundary)
open ThinPartEllipseBoxes (normalized radius box angle)
local notation "CP" => ℂ × ℂ

/-- An exact axis-aligned rectangle representing supplied computed center/radii. -/
def rectangle (center : ℂ) (rx ry : ℝ) : Set ℂ :=
  {z | |z.re-center.re|≤rx ∧ |z.im-center.im|≤ry}

def center (a b rho t0 t1 : ℝ) : ℂ := (boundary a b rho t0+boundary a b rho t1)/2

def chordRadius (a b rho t0 t1 : ℝ) : ℝ :=
  ‖boundary a b rho t1-boundary a b rho t0‖/2

/-- The actual unused quadratic allowance in the ideal source formula. -/
def slack (a b rho t0 t1 : ℝ) : ℝ := radius a b rho t0 t1-chordRadius a b rho t0 t1

theorem midpoint_error (u0 u1 v0 v1 : ℂ) (e0 e1 : ℝ)
    (h0 : ‖v0-u0‖≤e0) (h1 : ‖v1-u1‖≤e1) :
    ‖(v0+v1)/2-(u0+u1)/2‖≤(e0+e1)/2 := by
  rw [show (v0+v1)/2-(u0+u1)/2=((v0-u0)+(v1-u1))/2 by ring,norm_div]
  norm_num only [norm_ofNat]
  exact div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add h0 h1)) (by norm_num)

theorem chord_error (u0 u1 v0 v1 : ℂ) (e0 e1 : ℝ)
    (h0 : ‖v0-u0‖≤e0) (h1 : ‖v1-u1‖≤e1) :
    |‖v1-v0‖-‖u1-u0‖|≤e0+e1 := by
  have he : (v1-v0)-(u1-u0)=(v1-u1)-(v0-u0) := by ring
  exact (abs_norm_sub_norm_le _ _).trans (by
    rw [he]
    exact (norm_sub_le _ _).trans (by linarith))

/-- Errors in the affine center, scale and normalized midpoint propagate explicitly. -/
theorem affine_center_error (c h m cc hh mm : ℂ) (ec eh em : ℝ)
    (hc : ‖cc-c‖≤ec) (hh' : ‖hh-h‖≤eh) (hm : ‖mm-m‖≤em) :
    ‖(cc+hh*mm)-(c+h*m)‖≤ec+eh*‖m‖+‖hh‖*em := by
  rw [show (cc+hh*mm)-(c+h*m)=((cc-c)+(hh-h)*m)+hh*(mm-m) by ring]
  calc
    _ ≤ ‖cc-c‖+‖(hh-h)*m‖+‖hh*(mm-m)‖ :=
      (norm_add_le _ _).trans (by linarith [norm_add_le (cc-c) ((hh-h)*m)])
    _ ≤ ec+eh*‖m‖+‖hh‖*em := by
      rw [norm_mul,norm_mul]
      gcongr

/-- Pointwise component bounds survive a displaced center and supplied radii. -/
theorem rectangle_shift (z c cc : ℂ) (D E rx ry : ℝ)
    (hz : z∈rectangle c D D) (hc : ‖cc-c‖≤E)
    (hx : D+E≤rx) (hy : D+E≤ry) : z∈rectangle cc rx ry := by
  have hre : |cc.re-c.re|≤E := by simpa only [sub_re] using (Complex.abs_re_le_norm (cc-c)).trans hc
  have him : |cc.im-c.im|≤E := by simpa only [sub_im] using (Complex.abs_im_le_norm (cc-c)).trans hc
  constructor
  · calc
      |z.re-cc.re| = |(z.re-c.re)-(cc.re-c.re)| := by congr 1; ring
      _ ≤ |z.re-c.re|+|cc.re-c.re| := abs_sub _ _
      _ ≤ rx := by linarith [hz.1]
  · calc
      |z.im-cc.im| = |(z.im-c.im)-(cc.im-c.im)| := by congr 1; ring
      _ ≤ |z.im-c.im|+|cc.im-c.im| := abs_sub _ _
      _ ≤ ry := by linarith [hz.2]

theorem core_of_between (a b rho t0 t1 : ℝ) (z : ℂ)
    (hx : z.re∈uIcc (boundary a b rho t0).re (boundary a b rho t1).re)
    (hy : z.im∈uIcc (boundary a b rho t0).im (boundary a b rho t1).im) :
    z∈rectangle (center a b rho t0 t1) (chordRadius a b rho t0 t1)
      (chordRadius a b rho t0 t1) := by
  have hc : (center a b rho t0 t1).re=
      ((boundary a b rho t0).re+(boundary a b rho t1).re)/2 ∧
      (center a b rho t0 t1).im=((boundary a b rho t0).im+(boundary a b rho t1).im)/2 := by
    simp [center,div_re,div_im]
  constructor
  · rw [hc.1]
    exact (ThinPartEllipseBoxes.midpoint_bound _ _ _ hx).trans
      (div_le_div_of_nonneg_right (by simpa using (Complex.abs_re_le_norm (boundary a b rho t1-boundary a b rho t0))) (by norm_num))
  · rw [hc.2]
    exact (ThinPartEllipseBoxes.midpoint_bound _ _ _ hy).trans
      (div_le_div_of_nonneg_right (by simpa using (Complex.abs_im_le_norm (boundary a b rho t1-boundary a b rho t0))) (by norm_num))

theorem core_arc (a b rho : ℝ) (hab : a<b) (hr : 1<rho) (q : Fin 4)
    (u v x : ℝ) (hu : u∈Icc 0 (Real.pi/2)) (hv : v∈Icc 0 (Real.pi/2))
    (huv : u≤v) (hx : x∈Icc u v) :
    boundary a b rho ((q : ℝ)*Real.pi/2+x)∈
      rectangle (center a b rho ((q : ℝ)*Real.pi/2+u) ((q : ℝ)*Real.pi/2+v))
        (chordRadius a b rho ((q : ℝ)*Real.pi/2+u) ((q : ℝ)*Real.pi/2+v))
        (chordRadius a b rho ((q : ℝ)*Real.pi/2+u) ((q : ℝ)*Real.pi/2+v)) := by
  obtain ⟨hc,hs⟩ := ThinPartEllipseBoxes.quadrant_between q u v x hu hv huv hx
  apply core_of_between
  · simp only [ThinPartEllipseFrontier.boundary_cartesian a b rho _ (by linarith : rho≠0),
      add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero,add_zero]
    exact ThinPartEllipseBoxes.affine_between ((a+b)/2) (major a b rho) _ _ _
      (ThinPartEllipseFrontier.axes_pos a b rho hab hr).1.le hc
  · simp only [ThinPartEllipseFrontier.boundary_cartesian a b rho _ (by linarith : rho≠0),
      add_im,ofReal_re,mul_im,ofReal_im,I_re,I_im,mul_one,zero_mul,add_zero,zero_add]
    simpa only [zero_add] using ThinPartEllipseBoxes.affine_between 0 (minor a b rho) _ _ _
      (ThinPartEllipseFrontier.axes_pos a b rho hab hr).2.le hs

/-- Generic reindexing of the four derived quadrant grids. Its cell premise is
applied below to the proved actual half-chord geometry. -/
theorem grid_predicate (P : ℕ → ℝ → Prop) (N : ℕ) (hn : 0<N)
    (hP : ∀ (q : Fin 4) (j : ℕ),j<N → ∀ t∈Icc (angle N ((q : ℕ)*N+j))
      (angle N ((q : ℕ)*N+j+1)),P ((q : ℕ)*N+j) t)
    (t : ℝ) (ht : t∈Icc 0 (2*Real.pi)) : ∃ k : ℕ,k<4*N ∧ P k t := by
  obtain ⟨q,hq,hqt⟩ := ThinPartEllipseBoxes.grid_cover 4 (by omega) (Real.pi/2) t
    (by positivity) (by constructor; exact ht.1; norm_num; linarith [ht.2])
  have hN : (0 : ℝ)<N := by exact_mod_cast hn
  obtain ⟨j,hj,hjt⟩ := ThinPartEllipseBoxes.grid_cover N hn ((Real.pi/2)/(N : ℝ))
    (t-(q : ℝ)*Real.pi/2) (by positivity) (by
      constructor
      · linarith [hqt.1]
      · have he : (N : ℝ)*(Real.pi/2/(N : ℝ))=Real.pi/2 := by field_simp
        rw [he]
        push_cast at hqt
        linarith [hqt.2])
  have hk : q*N+j<4*N := by
    have hh := Nat.mul_le_mul_right N (show q≤3 by omega)
    omega
  refine ⟨q*N+j,hk,hP ⟨q,hq⟩ j hj t ?_⟩
  rw [ThinPartEllipseBoxes.angle_add N q j hn,show q*N+j+1=q*N+(j+1) by omega,
    ThinPartEllipseBoxes.angle_add N q (j+1) hn]
  unfold angle
  simp only [←mul_div_assoc] at hjt ⊢
  constructor <;> push_cast at hjt ⊢ <;> linarith [hjt.1,hjt.2]

theorem core_cell (a b rho : ℝ) (hab : a<b) (hr : 1<rho)
    (N : ℕ) (hn : 0<N) (q : Fin 4) (j : ℕ) (hj : j<N)
    (t : ℝ) (ht : t∈Icc (angle N ((q : ℕ)*N+j)) (angle N ((q : ℕ)*N+j+1))) :
    boundary a b rho t∈rectangle (center a b rho (angle N ((q : ℕ)*N+j))
      (angle N ((q : ℕ)*N+j+1)))
      (chordRadius a b rho (angle N ((q : ℕ)*N+j)) (angle N ((q : ℕ)*N+j+1)))
      (chordRadius a b rho (angle N ((q : ℕ)*N+j)) (angle N ((q : ℕ)*N+j+1))) := by
  have hN : (0 : ℝ)<N := by exact_mod_cast hn
  have hb (i : ℕ) (hi : i≤N) : angle N i∈Icc 0 (Real.pi/2) := by
    constructor
    · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) hN.le
    · apply (div_le_iff₀ hN).mpr
      have hi' : (i : ℝ)≤N := by exact_mod_cast hi
      nlinarith [Real.pi_pos]
  have huv : angle N j≤angle N (j+1) := by
    unfold angle
    apply div_le_div_of_nonneg_right _ hN.le
    have hh : (j : ℝ)≤((j+1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
    nlinarith [Real.pi_pos]
  have he := ThinPartEllipseBoxes.angle_add N (q : ℕ) j hn
  have hf := ThinPartEllipseBoxes.angle_add N (q : ℕ) (j+1) hn
  rw [←Nat.add_assoc] at hf
  rw [he,hf] at ht ⊢
  simpa only [add_sub_cancel] using core_arc a b rho hab hr q (angle N j) (angle N (j+1))
    (t-(q : ℝ)*Real.pi/2) (hb j hj.le) (hb (j+1) (Nat.succ_le_of_lt hj)) huv
    ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem core_path (a b rho : ℝ) (hab : a<b) (hr : 1<rho) (N : ℕ) (hn : 0<N)
    (t : ℝ) (ht : t∈Icc 0 (2*Real.pi)) : ∃ k : ℕ,k<4*N ∧
    boundary a b rho t∈rectangle (center a b rho (angle N k) (angle N (k+1)))
      (chordRadius a b rho (angle N k) (angle N (k+1)))
      (chordRadius a b rho (angle N k) (angle N (k+1))) :=
  grid_predicate (fun k theta => boundary a b rho theta∈
    rectangle (center a b rho (angle N k) (angle N (k+1)))
      (chordRadius a b rho (angle N k) (angle N (k+1)))
      (chordRadius a b rho (angle N k) (angle N (k+1)))) N hn
    (fun q j hj theta ht => core_cell a b rho hab hr N hn q j hj theta ht) t ht

/-- Explicit numerical inequalities spend the actual source allowance, without
assuming containment of the larger ideal box or a coverage-correctness predicate. -/
theorem perturbed_arc (a b rho t0 t1 : ℝ) (z cc : ℂ) (E L rx ry : ℝ)
    (hz : z∈rectangle (center a b rho t0 t1) (chordRadius a b rho t0 t1)
      (chordRadius a b rho t0 t1)) (hc : ‖cc-center a b rho t0 t1‖≤E)
    (hx : radius a b rho t0 t1-rx≤L) (hy : radius a b rho t0 t1-ry≤L)
    (hbudget : E+L≤slack a b rho t0 t1) : z∈rectangle cc rx ry := by
  apply rectangle_shift z (center a b rho t0 t1) cc (chordRadius a b rho t0 t1) E rx ry hz hc
  · unfold slack at hbudget
    linarith
  · unfold slack at hbudget
    linarith

/-- Coverage of rectangles with supplied centers/radii follows from quantitative
center error and one-sided radius-loss bounds and the proved source allowance. -/
theorem perturbed_cover (a b rho : ℝ) (hab : a<b) (hr : 1<rho) (N : ℕ) (hn : 0<N)
    (cc : ℕ → ℂ) (rx ry E L : ℕ → ℝ)
    (hc : ∀ k<4*N,‖cc k-center a b rho (angle N k) (angle N (k+1))‖≤E k)
    (hx : ∀ k<4*N,radius a b rho (angle N k) (angle N (k+1))-rx k≤L k)
    (hy : ∀ k<4*N,radius a b rho (angle N k) (angle N (k+1))-ry k≤L k)
    (hbudget : ∀ k<4*N,E k+L k≤slack a b rho (angle N k) (angle N (k+1))) :
    frontier (ellipse a b rho)⊆⋃ k∈Finset.range (4*N),rectangle (cc k) (rx k) (ry k) := by
  intro z hz
  rw [←ThinPartEllipseFrontier.boundary_image a b rho hab hr] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  obtain ⟨k,hk,hz⟩ := core_path a b rho hab hr N hn t ht
  exact mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨Finset.mem_range.mpr hk,
    perturbed_arc a b rho _ _ _ _ _ _ _ _ hz (hc k hk) (hx k hk) (hy k hk) (hbudget k hk)⟩⟩

theorem slack_formula (a b rho t0 t1 : ℝ) (hab : a≤b) :
    slack a b rho t0 t1=(b-a)/2*rho*‖normalized rho t1-normalized rho t0‖^2/4 := by
  have he : boundary a b rho t1-boundary a b rho t0=
      ((b-a)/2 : ℂ)*(normalized rho t1-normalized rho t0) := by
    rw [ThinPartEllipseBoxes.boundary_affine,ThinPartEllipseBoxes.boundary_affine]
    ring
  have hc : ‖((b-a)/2 : ℂ)‖=(b-a)/2 := by
    rw [norm_div,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hab)]
    norm_num
  unfold slack radius chordRadius
  rw [he,norm_mul,hc]
  ring

theorem slack_nonneg (a b rho t0 t1 : ℝ) (hab : a≤b) (hr : 0≤rho) :
    0≤slack a b rho t0 t1 := by
  unfold slack chordRadius
  linarith [ThinPartEllipseBoxes.half_chord_le_radius a b rho t0 t1 hab hr]

/-- An explicit family spends positive source slack on both displacement and
radius reduction. This construction supplies its own error bounds. -/
theorem shifted_cover (a b rho : ℝ) (hab : a<b) (hr : 1<rho) (N : ℕ) (hn : 0<N) :
    frontier (ellipse a b rho)⊆⋃ k∈Finset.range (4*N),
      rectangle (center a b rho (angle N k) (angle N (k+1))+
        ((slack a b rho (angle N k) (angle N (k+1))/4 : ℝ) : ℂ))
        (radius a b rho (angle N k) (angle N (k+1))-slack a b rho (angle N k) (angle N (k+1))/4)
        (radius a b rho (angle N k) (angle N (k+1))-slack a b rho (angle N k) (angle N (k+1))/4) := by
  apply perturbed_cover a b rho hab hr N hn _ _ _
    (fun k => slack a b rho (angle N k) (angle N (k+1))/4)
    (fun k => slack a b rho (angle N k) (angle N (k+1))/4)
  · intro k hk
    have hs := slack_nonneg a b rho (angle N k) (angle N (k+1)) hab.le (by linarith)
    simp only [add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs]
    rw [abs_of_nonneg (div_nonneg hs (by norm_num : (0 : ℝ)≤4))]
  · intro k hk
    linarith
  · intro k hk
    linarith
  · intro k hk
    have hs := slack_nonneg a b rho (angle N k) (angle N (k+1)) hab.le (by linarith)
    linarith

/-- The supplied computed rectangle bounds produce the actual path supremum. -/
theorem perturbed_path_bound (F : CP → ℂ) (a b c d rho M : ℝ)
    (hcd : c<d) (hr : 1<rho) (N : ℕ) (hn : 0<N)
    (cc : ℕ → ℂ) (rx ry E L : ℕ → ℝ)
    (hc : ∀ k<4*N,‖cc k-center c d rho (angle N k) (angle N (k+1))‖≤E k)
    (hx : ∀ k<4*N,radius c d rho (angle N k) (angle N (k+1))-rx k≤L k)
    (hy : ∀ k<4*N,radius c d rho (angle N k) (angle N (k+1))-ry k≤L k)
    (hb : ∀ k<4*N,E k+L k≤slack c d rho (angle N k) (angle N (k+1)))
    (hM : ∀ k<4*N,∀ x∈Icc a b,∀ z∈rectangle (cc k) (rx k) (ry k),‖F (x,z)‖≤M) :
    ∀ x∈Icc a b,∀ t∈Icc 0 (2*Real.pi),‖F (x,boundary c d rho t)‖≤M := by
  intro x hxx t ht
  obtain ⟨k,hk,hz⟩ := core_path c d rho hcd hr N hn t ht
  exact hM k hk x hxx _ (perturbed_arc c d rho _ _ _ _ _ _ _ _ hz
    (hc k hk) (hx k hk) (hy k hk) (hb k hk))

theorem perturbed_correction (F : CP → ℂ) (a b c d rho t M : ℝ)
    (hab : a<b) (hcd : c<d) (hr : 1<rho) (N : ℕ) (hn : 0<N)
    (cc : ℕ → ℂ) (rx ry E L : ℕ → ℝ)
    (hc : ∀ k<4*N,‖cc k-center c d rho (angle N k) (angle N (k+1))‖≤E k)
    (hx : ∀ k<4*N,radius c d rho (angle N k) (angle N (k+1))-rx k≤L k)
    (hy : ∀ k<4*N,radius c d rho (angle N k) (angle N (k+1))-ry k≤L k)
    (hb : ∀ k<4*N,E k+L k≤slack c d rho (angle N k) (angle N (k+1)))
    (hF : AnalyticOnNhd ℂ F ((Complex.ofReal '' Icc a b) ×ˢ ellipse c d rho))
    (hM : ∀ k<4*N,∀ x∈Icc a b,∀ z∈rectangle (cc k) (rx k) (ry k),‖F (x,z)‖≤M)
    (hdt : |t-d|≤ThinPartEllipseEndpoint.margin c d rho) :
    ‖(∫ x in a..b,∫ y in c..t,F (x,y))-(∫ x in a..b,∫ y in c..d,F (x,y))‖
      ≤|t-d| *(b-a)*M :=
  ThinPartEllipseFrontier.rectangle_path_bound F a b c d rho t M hab hcd hr hF
    (perturbed_path_bound F a b c d rho M hcd hr N hn cc rx ry E L hc hx hy hb hM) hdt

/-- Genuine finite continued weighted Laplacians inherit the quantitative perturbed
box correction, with actual numerical errors and rectangle norms explicit. -/
theorem finite_perturbed_correction {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (u v : ι → ℕ) (e f : ι → Fin 2) (i j k : Fin 3)
    (a b c d rho t M : ℝ) (hab : a<b) (hcd : c<d) (hr : 1<rho)
    (N : ℕ) (hn : 0<N) (cc : ℕ → ℂ) (rx ry E L : ℕ → ℝ)
    (hc : ∀ m<4*N,‖cc m-center c d rho (angle N m) (angle N (m+1))‖≤E m)
    (hx : ∀ m<4*N,radius c d rho (angle N m) (angle N (m+1))-rx m≤L m)
    (hy : ∀ m<4*N,radius c d rho (angle N m) (angle N (m+1))-ry m≤L m)
    (hb : ∀ m<4*N,E m+L m≤slack c d rho (angle N m) (angle N (m+1)))
    (hangle : ThinPartEllipseDomain.realBound c d rho<Real.pi/2)
    (hbudget : (ThinPartEllipseDomain.realBound a b 1*
      (Real.sinh (minor c d rho)*Real.cosh (minor c d rho)/
      (Real.cos (ThinPartEllipseDomain.realBound c d rho))^2))^2<1)
    (hM : ∀ m<4*N,∀ x∈Icc a b,∀ z∈rectangle (cc m) (rx m) (ry m),
      ‖ThinPartComplexResidual.flatExtension
        (ThinPartComplexResidual.finiteTrial s coef u v e f i j k) (x,z)‖≤M)
    (hdt : |t-d|≤ThinPartEllipseEndpoint.margin c d rho) :
    let F := ThinPartComplexResidual.flatExtension
      (ThinPartComplexResidual.finiteTrial s coef u v e f i j k)
    ‖(∫ x in a..b,∫ y in c..t,F (x,y))-(∫ x in a..b,∫ y in c..d,F (x,y))‖
      ≤|t-d| *(b-a)*M := by
  dsimp only
  exact ThinPartEllipseFrontier.finite_path_bound s coef u v e f i j k
    a b c d rho t M hab hcd hr hangle hbudget
    (perturbed_path_bound _ a b c d rho M hcd hr N hn cc rx ry E L hc hx hy hb hM) hdt

/-- Positive errors are spent on an actual ellipse, with shifted centers and
strictly reduced source radii; this is not a zero-error instantiation. -/
theorem shifted_model :
    slack 0 1 2 0 (Real.pi/2)=(17/32 : ℝ) ∧
    center 0 1 2 0 (Real.pi/2)+((slack 0 1 2 0 (Real.pi/2)/4 : ℝ) : ℂ)≠
      center 0 1 2 0 (Real.pi/2) ∧
    radius 0 1 2 0 (Real.pi/2)-slack 0 1 2 0 (Real.pi/2)/4<radius 0 1 2 0 (Real.pi/2) ∧
    frontier (ellipse 0 1 2)⊆⋃ k∈Finset.range 4,
      rectangle (center 0 1 2 (angle 1 k) (angle 1 (k+1))+
        ((slack 0 1 2 (angle 1 k) (angle 1 (k+1))/4 : ℝ) : ℂ))
        (radius 0 1 2 (angle 1 k) (angle 1 (k+1))-slack 0 1 2 (angle 1 k) (angle 1 (k+1))/4)
        (radius 0 1 2 (angle 1 k) (angle 1 (k+1))-slack 0 1 2 (angle 1 k) (angle 1 (k+1))/4) := by
  have h0 : normalized 2 0=(5/4 : ℂ) := by
    rw [normalized,ThinPartEllipseFrontier.boundary_cartesian _ _ _ _ (by norm_num)]
    norm_num [major,minor]
  have h1 : normalized 2 (Real.pi/2)=(3/4 : ℂ)*I := by
    rw [normalized,ThinPartEllipseFrontier.boundary_cartesian _ _ _ _ (by norm_num)]
    norm_num [major,minor]
  have hs : slack 0 1 2 0 (Real.pi/2)=(17/32 : ℝ) := by
    rw [slack_formula _ _ _ _ _ (by norm_num),h0,h1,←Complex.normSq_eq_norm_sq]
    norm_num [Complex.normSq_apply]
  refine ⟨hs,?_,?_,?_⟩
  · rw [hs]
    intro he
    have hh := congrArg Complex.re he
    norm_num at hh
  · rw [hs]
    linarith
  · simpa only [show 4*1=4 by norm_num] using shifted_cover 0 1 2 (by norm_num) (by norm_num) 1 (by norm_num)

end Bolza.ThinPartEllipsePerturbation
