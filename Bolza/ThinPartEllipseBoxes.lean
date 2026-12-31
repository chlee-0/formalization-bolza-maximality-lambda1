/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartEllipseFrontier

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartEllipseBoxes
open Set Complex MeasureTheory
open ThinPartEllipseDomain (ellipse major minor)
open ThinPartEllipseFrontier (boundary)
local notation "CP" => ℂ × ℂ

/-- Exact normalized endpoints used in the cover's midpoint and radius. -/
def normalized (rho theta : ℝ) : ℂ := boundary (-1) 1 rho theta

def radius (a b rho t0 t1 : ℝ) : ℝ :=
  (b-a)/2*(‖normalized rho t1-normalized rho t0‖/2+
    rho*‖normalized rho t1-normalized rho t0‖^2/4)

/-- Actual ideal axis-aligned source rectangle; all inputs here are exact reals. -/
def box (a b rho t0 t1 : ℝ) : Set ℂ := {z |
  |z.re-((boundary a b rho t0).re+(boundary a b rho t1).re)/2|≤radius a b rho t0 t1 ∧
  |z.im-((boundary a b rho t0).im+(boundary a b rho t1).im)/2|≤radius a b rho t0 t1}

def angle (N k : ℕ) : ℝ := (k : ℝ)*(Real.pi/2)/(N : ℝ)

theorem boundary_affine (a b rho theta : ℝ) :
    boundary a b rho theta=((a+b)/2 : ℂ)+((b-a)/2 : ℂ)*normalized rho theta := by
  simp [normalized,boundary]

/-- The actual endpoint midpoint is literally the source's affine normalized midpoint. -/
theorem source_center (a b rho t0 t1 : ℝ) :
    (boundary a b rho t0+boundary a b rho t1)/2=
      ((a+b)/2 : ℂ)+((b-a)/2 : ℂ)*((normalized rho t0+normalized rho t1)/2) := by
  rw [boundary_affine,boundary_affine]
  ring

theorem half_chord_le_radius (a b rho t0 t1 : ℝ) (hab : a≤b) (hr : 0≤rho) :
    ‖boundary a b rho t1-boundary a b rho t0‖/2≤radius a b rho t0 t1 := by
  have hh : 0≤(b-a)/2 := by linarith
  have he : boundary a b rho t1-boundary a b rho t0=
      ((b-a)/2 : ℂ)*(normalized rho t1-normalized rho t0) := by
    rw [boundary_affine,boundary_affine]
    ring
  have hc : ‖((b-a)/2 : ℂ)‖=(b-a)/2 := by
    rw [norm_div,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hab)]
    norm_num
  rw [he,norm_mul,hc]
  unfold radius
  nlinarith [mul_nonneg hh (mul_nonneg hr (sq_nonneg ‖normalized rho t1-normalized rho t0‖))]

theorem midpoint_bound (u v x : ℝ) (hx : x∈uIcc u v) :
    |x-(u+v)/2|≤|v-u|/2 := by
  rcases le_total u v with h|h
  · rw [uIcc_of_le h] at hx
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  · rw [uIcc_of_ge h] at hx
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem box_of_between (a b rho t0 t1 : ℝ) (hab : a≤b) (hr : 0≤rho)
    (z : ℂ) (hx : z.re∈uIcc (boundary a b rho t0).re (boundary a b rho t1).re)
    (hy : z.im∈uIcc (boundary a b rho t0).im (boundary a b rho t1).im) :
    z∈box a b rho t0 t1 := by
  have h := half_chord_le_radius a b rho t0 t1 hab hr
  constructor
  · exact (midpoint_bound _ _ _ hx).trans ((div_le_div_of_nonneg_right
      (by simpa using Complex.abs_re_le_norm (boundary a b rho t1-boundary a b rho t0))
      (by norm_num : (0 : ℝ)≤2)).trans h)
  · exact (midpoint_bound _ _ _ hy).trans ((div_le_div_of_nonneg_right
      (by simpa using Complex.abs_im_le_norm (boundary a b rho t1-boundary a b rho t0))
      (by norm_num : (0 : ℝ)≤2)).trans h)

/-- A finite uniform partition covers both endpoints, without a floor convention. -/
theorem grid_cover (n : ℕ) (hn : 0<n) (step t : ℝ) (hs : 0≤step)
    (ht : t∈Icc 0 ((n : ℝ)*step)) :
    ∃ k : ℕ,k<n ∧ t∈Icc ((k : ℝ)*step) (((k+1 : ℕ) : ℝ)*step) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n=0
    · subst n
      exact ⟨0,by omega,by simpa using ht⟩
    · by_cases hh : t≤(n : ℝ)*step
      · obtain ⟨k,hk,hkt⟩ := ih (by omega) ⟨ht.1,hh⟩
        exact ⟨k,by omega,hkt⟩
      · exact ⟨n,by omega,⟨le_of_lt (lt_of_not_ge hh),by simpa using ht.2⟩⟩

/-- On each closed quadrant, both coordinate functions are monotone in one
of the two directions. The endpoint signs are derived from exact trig laws. -/
theorem quadrant_monotone (q : Fin 4) :
    (MonotoneOn (fun u : ℝ => Real.cos ((q : ℝ)*Real.pi/2+u)) (Icc 0 (Real.pi/2)) ∨
      AntitoneOn (fun u : ℝ => Real.cos ((q : ℝ)*Real.pi/2+u)) (Icc 0 (Real.pi/2))) ∧
    (MonotoneOn (fun u : ℝ => Real.sin ((q : ℝ)*Real.pi/2+u)) (Icc 0 (Real.pi/2)) ∨
      AntitoneOn (fun u : ℝ => Real.sin ((q : ℝ)*Real.pi/2+u)) (Icc 0 (Real.pi/2))) := by
  have hs : MonotoneOn Real.sin (Icc 0 (Real.pi/2)) := Real.monotoneOn_sin.mono
    (by intro x hx; exact ⟨by linarith [hx.1,Real.pi_pos],hx.2⟩)
  have hc : AntitoneOn Real.cos (Icc 0 (Real.pi/2)) := Real.antitoneOn_cos.mono
    (by intro x hx; exact ⟨hx.1,by linarith [hx.2,Real.pi_pos]⟩)
  fin_cases q
  · simpa using (And.intro (Or.inr hc) (Or.inl hs))
  · have he (u : ℝ) : (1 : ℝ)*Real.pi/2+u=u+Real.pi/2 := by ring
    simp only [Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.cast_ofNat,Nat.cast_one,he,Real.cos_add_pi_div_two,Real.sin_add_pi_div_two]
    exact ⟨Or.inr hs.neg,Or.inr hc⟩
  · have he (u : ℝ) : (2 : ℝ)*Real.pi/2+u=u+Real.pi := by ring
    simp only [Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.cast_ofNat,Nat.cast_one,he,Real.cos_add_pi,Real.sin_add_pi]
    exact ⟨Or.inl hc.neg,Or.inr hs.neg⟩
  · have he (u : ℝ) : (3 : ℝ)*Real.pi/2+u=(u+Real.pi/2)+Real.pi := by ring
    simp only [Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.cast_ofNat,Nat.cast_one,he,Real.cos_add_pi,Real.sin_add_pi,
      Real.cos_add_pi_div_two,Real.sin_add_pi_div_two,neg_neg]
    exact ⟨Or.inl hs,Or.inl hc.neg⟩

theorem quadrant_between (q : Fin 4) (u v x : ℝ)
    (hu : u∈Icc 0 (Real.pi/2)) (hv : v∈Icc 0 (Real.pi/2)) (huv : u≤v)
    (hx : x∈Icc u v) :
    Real.cos ((q : ℝ)*Real.pi/2+x)∈uIcc (Real.cos ((q : ℝ)*Real.pi/2+u))
      (Real.cos ((q : ℝ)*Real.pi/2+v)) ∧
    Real.sin ((q : ℝ)*Real.pi/2+x)∈uIcc (Real.sin ((q : ℝ)*Real.pi/2+u))
      (Real.sin ((q : ℝ)*Real.pi/2+v)) := by
  have hsub : uIcc u v⊆Icc 0 (Real.pi/2) := by
    rw [uIcc_of_le huv]
    intro y hy
    exact ⟨hu.1.trans hy.1,hy.2.trans hv.2⟩
  have hxx : x∈uIcc u v := (uIcc_of_le huv).symm ▸ hx
  obtain ⟨hc,hs⟩ := quadrant_monotone q
  constructor
  · rcases hc with hc|hc
    · exact (hc.mono hsub).mapsTo_uIcc hxx
    · exact (hc.mono hsub).mapsTo_uIcc hxx
  · rcases hs with hs|hs
    · exact (hs.mono hsub).mapsTo_uIcc hxx
    · exact (hs.mono hsub).mapsTo_uIcc hxx

theorem affine_between (c A u v x : ℝ) (hA : 0≤A) (hx : x∈uIcc u v) :
    c+A*x∈uIcc (c+A*u) (c+A*v) := by
  have hm : Monotone (fun y : ℝ => c+A*y) := by
    intro y z hyz
    nlinarith
  exact hm.mapsTo_uIcc hx

theorem quadrant_arc (a b rho : ℝ) (hab : a<b) (hr : 1<rho) (q : Fin 4)
    (u v x : ℝ) (hu : u∈Icc 0 (Real.pi/2)) (hv : v∈Icc 0 (Real.pi/2))
    (huv : u≤v) (hx : x∈Icc u v) :
    boundary a b rho ((q : ℝ)*Real.pi/2+x)∈
      box a b rho ((q : ℝ)*Real.pi/2+u) ((q : ℝ)*Real.pi/2+v) := by
  obtain ⟨hc,hs⟩ := quadrant_between q u v x hu hv huv hx
  apply box_of_between a b rho _ _ hab.le (by linarith)
  · simp only [ThinPartEllipseFrontier.boundary_cartesian a b rho _ (by linarith : rho≠0),
      add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero,add_zero]
    exact affine_between ((a+b)/2) (major a b rho) _ _ _
      (ThinPartEllipseFrontier.axes_pos a b rho hab hr).1.le hc
  · simp only [ThinPartEllipseFrontier.boundary_cartesian a b rho _ (by linarith : rho≠0),
      add_im,ofReal_re,mul_im,ofReal_im,I_re,I_im,mul_one,zero_mul,add_zero,zero_add]
    simpa only [zero_add] using affine_between 0 (minor a b rho) _ _ _
      (ThinPartEllipseFrontier.axes_pos a b rho hab hr).2.le hs

/-- The grid is literally the source angle2*pi*k/K when K=4*N. -/
theorem angle_source (N k : ℕ) (hn : 0<N) :
    angle N k=2*Real.pi*(k : ℝ)/((4*N : ℕ) : ℝ) := by
  have hN : (N : ℝ)≠0 := by exact_mod_cast hn.ne'
  simp only [angle,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  ring

theorem angle_add (N q j : ℕ) (hn : 0<N) :
    angle N (q*N+j)=(q : ℝ)*Real.pi/2+angle N j := by
  have hN : (N : ℝ)≠0 := by exact_mod_cast hn.ne'
  simp only [angle,Nat.cast_add,Nat.cast_mul]
  field_simp

theorem cell_arc (a b rho : ℝ) (hab : a<b) (hr : 1<rho)
    (N : ℕ) (hn : 0<N) (q : Fin 4) (j : ℕ) (hj : j<N)
    (t : ℝ) (ht : t∈Icc (angle N ((q : ℕ)*N+j)) (angle N ((q : ℕ)*N+j+1))) :
    boundary a b rho t∈box a b rho (angle N ((q : ℕ)*N+j))
      (angle N ((q : ℕ)*N+j+1)) := by
  have hN : (0 : ℝ)<N := by exact_mod_cast hn
  have hu : angle N j∈Icc 0 (Real.pi/2) := by
    constructor
    · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) hN.le
    · apply (div_le_iff₀ hN).mpr
      have hj' : (j : ℝ)≤N := by exact_mod_cast hj.le
      nlinarith [Real.pi_pos]
  have hv : angle N (j+1)∈Icc 0 (Real.pi/2) := by
    constructor
    · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) hN.le
    · apply (div_le_iff₀ hN).mpr
      have hj' : ((j+1 : ℕ) : ℝ)≤N := by exact_mod_cast Nat.succ_le_of_lt hj
      nlinarith [Real.pi_pos]
  have huv : angle N j≤angle N (j+1) := by
    unfold angle
    apply div_le_div_of_nonneg_right _ hN.le
    have hh : (j : ℝ)≤((j+1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ j)
    nlinarith [Real.pi_pos]
  have he := angle_add N (q : ℕ) j hn
  have hf := angle_add N (q : ℕ) (j+1) hn
  rw [← Nat.add_assoc] at hf
  rw [he,hf] at ht ⊢
  have h := quadrant_arc a b rho hab hr q (angle N j) (angle N (j+1))
    (t-(q : ℝ)*Real.pi/2) hu hv huv ⟨by linarith [ht.1],by linarith [ht.2]⟩
  simpa only [add_sub_cancel] using h

/-- Actual coverage of every source parameter by one of its finite ideal boxes. -/
theorem path_cover (a b rho : ℝ) (hab : a<b) (hr : 1<rho)
    (N : ℕ) (hn : 0<N) (t : ℝ) (ht : t∈Icc 0 (2*Real.pi)) :
    ∃ k : ℕ,k<4*N ∧ boundary a b rho t∈box a b rho (angle N k) (angle N (k+1)) := by
  obtain ⟨q,hq,hqt⟩ := grid_cover 4 (by omega) (Real.pi/2) t (by positivity)
    (by constructor; exact ht.1; norm_num; linarith [ht.2])
  have hN : (0 : ℝ)<N := by exact_mod_cast hn
  obtain ⟨j,hj,hjt⟩ := grid_cover N hn ((Real.pi/2)/(N : ℝ))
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
  refine ⟨q*N+j,hk,?_⟩
  apply cell_arc a b rho hab hr N hn ⟨q,hq⟩ j hj t
  rw [angle_add N q j hn,show q*N+j+1=q*N+(j+1) by omega,angle_add N q (j+1) hn]
  unfold angle
  simp only [←mul_div_assoc] at hjt ⊢
  constructor <;> push_cast at hjt ⊢ <;> linarith [hjt.1,hjt.2]

/-- The entire actual ellipse frontier is covered by the finite ideal source boxes. -/
theorem frontier_cover (a b rho : ℝ) (hab : a<b) (hr : 1<rho)
    (N : ℕ) (hn : 0<N) : frontier (ellipse a b rho)⊆
      ⋃ k∈Finset.range (4*N),box a b rho (angle N k) (angle N (k+1)) := by
  intro z hz
  rw [← ThinPartEllipseFrontier.boundary_image a b rho hab hr] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  obtain ⟨k,hk,hz⟩ := path_cover a b rho hab hr N hn t ht
  exact mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨Finset.mem_range.mpr hk,hz⟩⟩

/-- Default K=48 has complete ideal coverage for every nondegenerate source ellipse. -/
theorem default_cover (a b rho : ℝ) (hab : a<b) (hr : 1<rho) :
    frontier (ellipse a b rho)⊆
      ⋃ k∈Finset.range 48,box a b rho (2*Real.pi*(k : ℝ)/48)
        (2*Real.pi*((k+1 : ℕ) : ℝ)/48) := by
  simpa only [angle_source 12 _ (by norm_num),show 4*12=48 by norm_num,Nat.cast_ofNat]
    using frontier_cover a b rho hab hr 12 (by norm_num)

/-- A numerical bound on each ideal box supplies the actual path bound. -/
theorem boxes_path_bound (F : CP → ℂ) (a b c d tau M : ℝ)
    (hcd : c<d) (ht : 1<tau) (N : ℕ) (hn : 0<N)
    (hM : ∀ k<4*N,∀ x∈Icc a b,∀ z∈box c d tau (angle N k) (angle N (k+1)),‖F (x,z)‖≤M) :
    ∀ x∈Icc a b,∀ t∈Icc 0 (2*Real.pi),‖F (x,boundary c d tau t)‖≤M := by
  intro x hx t ht'
  obtain ⟨k,hk,hz⟩ := path_cover c d tau hcd ht N hn t ht'
  exact hM k hk x hx _ hz

/-- Exact box norm bounds feed the unchanged integrable endpoint correction. -/
theorem boxes_correction (F : CP → ℂ) (a b c d tau t M : ℝ)
    (hab : a<b) (hcd : c<d) (ht : 1<tau) (N : ℕ) (hn : 0<N)
    (hF : AnalyticOnNhd ℂ F ((Complex.ofReal '' Icc a b) ×ˢ ellipse c d tau))
    (hM : ∀ k<4*N,∀ x∈Icc a b,∀ z∈box c d tau (angle N k) (angle N (k+1)),‖F (x,z)‖≤M)
    (hdt : |t-d|≤ThinPartEllipseEndpoint.margin c d tau) :
    ‖(∫ x in a..b,∫ y in c..t,F (x,y))-(∫ x in a..b,∫ y in c..d,F (x,y))‖
      ≤|t-d| *(b-a)*M :=
  ThinPartEllipseFrontier.rectangle_path_bound F a b c d tau t M hab hcd ht hF
    (boxes_path_bound F a b c d tau M hcd ht N hn hM) hdt

/-- Exact K=1 has a singleton ideal box and misses another actual frontier point. -/
theorem one_box_counterexample :
    boundary 0 1 2 0=(9/8 : ℂ) ∧ boundary 0 1 2 Real.pi=(-1/8 : ℂ) ∧
    boundary 0 1 2 Real.pi∈frontier (ellipse 0 1 2) ∧
    boundary 0 1 2 Real.pi∉box 0 1 2 0 (2*Real.pi) := by
  have h0 : boundary 0 1 2 0=(9/8 : ℂ) := by
    rw [ThinPartEllipseFrontier.boundary_cartesian _ _ _ _ (by norm_num)]
    norm_num [major,minor]
  have hp : boundary 0 1 2 Real.pi=(-1/8 : ℂ) := by
    rw [ThinPartEllipseFrontier.boundary_cartesian _ _ _ _ (by norm_num)]
    norm_num [major,minor]
  refine ⟨h0,hp,?_,?_⟩
  · rw [← ThinPartEllipseFrontier.range_boundary 0 1 2 (by norm_num) (by norm_num)]
    exact mem_range_self _
  · have he : boundary 0 1 2 (2*Real.pi)=boundary 0 1 2 0 := by
      simpa using ThinPartEllipseFrontier.boundary_periodic 0 1 2 (by norm_num) 0
    have hw : normalized 2 (2*Real.pi)=normalized 2 0 := by
      simpa [normalized] using ThinPartEllipseFrontier.boundary_periodic (-1) 1 2 (by norm_num) 0
    norm_num [box,radius,he,hw,h0,hp]

/-- Finite continued weighted planar Laplacians inherit the exact box correction
without supplied trial regularity or a box coverage assumption. -/
theorem finite_boxes_correction {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (u v : ι → ℕ) (e f : ι → Fin 2) (i j k : Fin 3)
    (a b c d tau t M : ℝ) (hab : a<b) (hcd : c<d) (ht : 1<tau)
    (N : ℕ) (hn : 0<N)
    (hangle : ThinPartEllipseDomain.realBound c d tau<Real.pi/2)
    (hbudget : (ThinPartEllipseDomain.realBound a b 1*
      (Real.sinh (minor c d tau)*Real.cosh (minor c d tau)/
      (Real.cos (ThinPartEllipseDomain.realBound c d tau))^2))^2<1)
    (hM : ∀ m<4*N,∀ x∈Icc a b,∀ z∈box c d tau (angle N m) (angle N (m+1)),
      ‖ThinPartComplexResidual.flatExtension
        (ThinPartComplexResidual.finiteTrial s coef u v e f i j k) (x,z)‖≤M)
    (hdt : |t-d|≤ThinPartEllipseEndpoint.margin c d tau) :
    let F := ThinPartComplexResidual.flatExtension
      (ThinPartComplexResidual.finiteTrial s coef u v e f i j k)
    ‖(∫ x in a..b,∫ y in c..t,F (x,y))-(∫ x in a..b,∫ y in c..d,F (x,y))‖
      ≤|t-d| *(b-a)*M := by
  dsimp only
  exact ThinPartEllipseFrontier.finite_path_bound s coef u v e f i j k
    a b c d tau t M hab hcd ht hangle hbudget
    (boxes_path_bound _ a b c d tau M hcd ht N hn hM) hdt

/-- A genuinely nonreal actual boundary point is covered by the default48 boxes. -/
theorem default_model : ∃ k : ℕ,k<48 ∧
    (1/2 : ℂ)+(21/40 : ℂ)*I∈box 0 1 (5/2) (2*Real.pi*(k : ℝ)/48)
      (2*Real.pi*((k+1 : ℕ) : ℝ)/48) := by
  have h := default_cover 0 1 (5/2) (by norm_num) (by norm_num)
    ThinPartEllipseFrontier.source_model.2.1
  rw [ThinPartEllipseFrontier.source_model.1] at h
  rcases mem_iUnion.mp h with ⟨k,hk⟩
  rcases mem_iUnion.mp hk with ⟨hk,hz⟩
  exact ⟨k,Finset.mem_range.mp hk,hz⟩

end Bolza.ThinPartEllipseBoxes
