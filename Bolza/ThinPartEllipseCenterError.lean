/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartEllipseEndpointError

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartEllipseCenterError
open Set Complex MeasureTheory
open ThinPartEllipseDomain (ellipse minor)
open ThinPartEllipseBoxes (normalized angle)
open ThinPartEllipsePerturbation (rectangle center slack)
open ThinPartEllipseRadiusError (sourceChord value lossBudget)
open ThinPartEllipseEndpointError (assemble phase nodeBudget chordBudget)

/-- Independently evaluated interval center and scale retain their arithmetic errors. -/
theorem interval_errors (a b aa bb c h ea eb ec eh : ℝ)
    (ha : |aa-a|≤ea) (hb : |bb-b|≤eb)
    (hc : |c-(aa+bb)/2|≤ec) (hh : |h-(bb-aa)/2|≤eh) :
    |c-(a+b)/2|≤ec+(ea+eb)/2 ∧ |h-(b-a)/2|≤eh+(ea+eb)/2 := by
  have hs : |(aa+bb)/2-(a+b)/2|≤(ea+eb)/2 := by
    rw [show (aa+bb)/2-(a+b)/2=((aa-a)+(bb-b))/2 by ring,abs_div]
    norm_num only [abs_of_pos (by norm_num : (0 : ℝ)<2)]
    exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ha hb)) (by norm_num)
  have hd : |(bb-aa)/2-(b-a)/2|≤(ea+eb)/2 := by
    rw [show (bb-aa)/2-(b-a)/2=((bb-b)-(aa-a))/2 by ring,abs_div]
    norm_num only [abs_of_pos (by norm_num : (0 : ℝ)<2)]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by linarith)) (by norm_num)
  constructor
  · exact (abs_sub_le c ((aa+bb)/2) ((a+b)/2)).trans (add_le_add hc hs)
  · exact (abs_sub_le h ((bb-aa)/2) ((b-a)/2)).trans (add_le_add hh hd)

/-- Actual normalized midpoint, independently of its evaluated counterpart. -/
def sourceMidpoint (rho t0 t1 : ℝ) : ℂ := (normalized rho t0+normalized rho t1)/2

/-- Every source of center error remains a numeric input; no true-center law is supplied. -/
def centerBudget (rho t0 t1 hh ec eh ee eo B0 B1 : ℝ) : ℝ :=
  eo+ec+eh*‖sourceMidpoint rho t0 t1‖+|hh| *(ee+(B0+B1)/2)

theorem center_error (a b rho t0 t1 c hh ec eh ee eo B0 B1 : ℝ)
    (w0 w1 mid out : ℂ)
    (h0 : ‖w0-normalized rho t0‖≤B0) (h1 : ‖w1-normalized rho t1‖≤B1)
    (hc : |c-(a+b)/2|≤ec) (hs : |hh-(b-a)/2|≤eh)
    (hm : ‖mid-(w0+w1)/2‖≤ee) (ho : ‖out-((c : ℂ)+(hh : ℂ)*mid)‖≤eo) :
    ‖out-center a b rho t0 t1‖≤centerBudget rho t0 t1 hh ec eh ee eo B0 B1 := by
  have hmid := ThinPartEllipseRadiusError.evaluated_midpoint_error
    (normalized rho t0) (normalized rho t1) w0 w1 mid B0 B1 ee h0 h1 hm
  have hc' : ‖(c : ℂ)-((a+b)/2 : ℝ)‖≤ec := by
    simpa only [←ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using hc
  have hs' : ‖(hh : ℂ)-((b-a)/2 : ℝ)‖≤eh := by
    simpa only [←ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using hs
  have h := ThinPartEllipseRadiusError.evaluated_center_error
    (((a+b)/2 : ℝ) : ℂ) (((b-a)/2 : ℝ) : ℂ) (sourceMidpoint rho t0 t1)
    (c : ℂ) (hh : ℂ) mid out ec eh (ee+(B0+B1)/2) eo hc' hs' hmid ho
  simpa only [ThinPartEllipsePerturbation.center,ThinPartEllipseBoxes.source_center,sourceMidpoint,
    centerBudget,Complex.norm_real,Real.norm_eq_abs,ofReal_add,ofReal_sub,ofReal_div,ofReal_ofNat] using h

/-- Nodewise primitive evaluations derive actual cell center error, including final node. -/
theorem grid_center_error (a b rho : ℝ) (N n : ℕ) (hn : n<4*N)
    (rr er tt et ep em ew : ℕ → ℝ) (p pm w : ℕ → ℂ)
    (c hh ec eh ee eo : ℝ) (mid out : ℂ)
    (hr : rho≠0) (hrr : ∀ k≤4*N,rr k≠0)
    (hp : ∀ k≤4*N,|rr k-rho|≤er k) (ht : ∀ k≤4*N,|tt k-angle N k|≤et k)
    (hplus : ∀ k≤4*N,‖p k-phase (tt k)‖≤ep k)
    (hminus : ∀ k≤4*N,‖pm k-phase (-tt k)‖≤em k)
    (hw : ∀ k≤4*N,‖w k-assemble (rr k) (p k) (pm k)‖≤ew k)
    (hc : |c-(a+b)/2|≤ec) (hs : |hh-(b-a)/2|≤eh)
    (hm : ‖mid-(w n+w (n+1))/2‖≤ee)
    (ho : ‖out-((c : ℂ)+(hh : ℂ)*mid)‖≤eo) :
    ‖out-center a b rho (angle N n) (angle N (n+1))‖≤
      centerBudget rho (angle N n) (angle N (n+1)) hh ec eh ee eo
        (nodeBudget rho rr er et ep em ew n) (nodeBudget rho rr er et ep em ew (n+1)) := by
  have hnode (k : ℕ) (hk : k≤4*N) :
      ‖w k-normalized rho (angle N k)‖≤nodeBudget rho rr er et ep em ew k :=
    ThinPartEllipseEndpointError.endpoint_error rho (rr k) (angle N k) (tt k)
      (er k) (et k) (ep k) (em k) (ew k) (p k) (pm k) (w k) hr
      (hrr k hk) (hp k hk) (ht k hk) (hplus k hk) (hminus k hk) (hw k hk)
  exact center_error a b rho _ _ c hh ec eh ee eo _ _ (w n) (w (n+1)) mid out
    (hnode n (by omega)) (hnode (n+1) (by omega)) hc hs hm ho

/-- A positive displaced midpoint and interval-center error at an actual nonreal source center. -/
theorem center_model :
    sourceMidpoint 2 0 (Real.pi/2)=(5/8 : ℂ)+(3/8 : ℂ)*I ∧
    center (-1) 1 2 0 (Real.pi/2)=(5/8 : ℂ)+(3/8 : ℂ)*I ∧
    ‖((1/100 : ℂ)+(sourceMidpoint 2 0 (Real.pi/2)+1/100))-
      center (-1) 1 2 0 (Real.pi/2)‖=(1/50 : ℝ) ∧
    centerBudget 2 0 (Real.pi/2) 1 (1/100) 0 (1/100) 0 0 0=(1/50 : ℝ) ∧
    (0 : ℝ)<1/50 := by
  have h0 : normalized 2 0=(5/4 : ℂ) := by
    rw [ThinPartEllipseEndpointError.normalized_assemble]
    norm_num [assemble,phase]
  have h1 := ThinPartEllipseEndpointError.endpoint_model.1
  have hm : sourceMidpoint 2 0 (Real.pi/2)=(5/8 : ℂ)+(3/8 : ℂ)*I := by
    rw [sourceMidpoint,h0,h1];ring
  have hc : center (-1) 1 2 0 (Real.pi/2)=sourceMidpoint 2 0 (Real.pi/2) := by
    rw [ThinPartEllipsePerturbation.center,ThinPartEllipseBoxes.source_center];norm_num [sourceMidpoint]
  refine ⟨hm,hc.trans hm,?_,by norm_num [centerBudget],by norm_num⟩
  rw [hc,show ((1/100 : ℂ)+(sourceMidpoint 2 0 (Real.pi/2)+1/100))-
    sourceMidpoint 2 0 (Real.pi/2)=(1/50 : ℂ) by ring]
  norm_num


/-- Interval endpoint errors and an independent final affine evaluation error. -/
def affineBudget (ea eb ee : ℝ) : ℝ := ee+(ea+eb)/2

def gridBudget (rho : ℝ) (N : ℕ) (hh ec eh ee eo rr er et ep em ew : ℕ → ℝ)
    (ea eb : ℝ) (n : ℕ) : ℝ :=
  centerBudget rho (angle N n) (angle N (n+1)) (hh n)
    (affineBudget ea eb (ec n)) (affineBudget ea eb (eh n)) (ee n) (eo n)
    (nodeBudget rho rr er et ep em ew n) (nodeBudget rho rr er et ep em ew (n+1))

/-- Primitive interval, exponential, midpoint and affine evaluation errors derive
actual supplied-box coverage/correction without a true-center error premise. -/
theorem primitive_cover (a b rho : ℝ) (hab : a<b) (hr : 1<rho) (N : ℕ) (hn : 0<N)
    (aa bb ea eb : ℝ) (ha : |aa-a|≤ea) (hb' : |bb-b|≤eb)
    (cc mid : ℕ → ℂ) (rx ry c0 hh rr ll ec eh ee eo er ex ey : ℕ → ℝ)
    (tt et ep em ew en : ℕ → ℝ) (p pm w : ℕ → ℂ)
    (hrr : ∀ k≤4*N,rr k≠0)
    (ht : ∀ k≤4*N,|tt k-angle N k|≤et k)
    (hplus : ∀ k≤4*N,‖p k-phase (tt k)‖≤ep k)
    (hminus : ∀ k≤4*N,‖pm k-phase (-tt k)‖≤em k)
    (hw : ∀ k≤4*N,‖w k-assemble (rr k) (p k) (pm k)‖≤ew k)
    (hc : ∀ k<4*N,|c0 k-(aa+bb)/2|≤ec k)
    (hm : ∀ k<4*N,‖mid k-(w k+w (k+1))/2‖≤ee k)
    (ho : ∀ k<4*N,‖cc k-((c0 k : ℂ)+(hh k : ℂ)*mid k)‖≤eo k)
    (hs : ∀ k<4*N,|hh k-(bb-aa)/2|≤eh k)
    (hp : ∀ k≤4*N,|rr k-rho|≤er k)
    (hlen : ∀ k<4*N,|ll k-‖w (k+1)-w k‖|≤en k)
    (hx : ∀ k<4*N,value (hh k) (rr k) (ll k)-rx k≤ex k)
    (hy : ∀ k<4*N,value (hh k) (rr k) (ll k)-ry k≤ey k)
    (hb : ∀ k<4*N,gridBudget rho N hh ec eh ee eo rr er et ep em ew ea eb k+lossBudget rho (sourceChord rho (angle N k) (angle N (k+1)))
      (hh k) (rr k) (ll k) (affineBudget ea eb (eh k)) (er k) (chordBudget rho rr er et ep em ew en k) (ex k) (ey k)≤
        slack a b rho (angle N k) (angle N (k+1))) :
    frontier (ellipse a b rho)⊆⋃ k∈Finset.range (4*N),rectangle (cc k) (rx k) (ry k) := by
  apply ThinPartEllipseEndpointError.evaluated_cover a b rho hab hr N hn cc rx ry
    (gridBudget rho N hh ec eh ee eo rr er et ep em ew ea eb) hh rr ll (fun k => affineBudget ea eb (eh k)) er ex ey
    tt et ep em ew en p pm w hrr ht hplus hminus hw _ _ hp hlen hx hy hb
  · intro n hn'
    have hI := interval_errors a b aa bb (c0 n) (hh n) ea eb (ec n) (eh n)
      ha hb' (hc n hn') (hs n hn')
    exact grid_center_error a b rho N n hn' rr er tt et ep em ew p pm w
      (c0 n) (hh n) (affineBudget ea eb (ec n)) (affineBudget ea eb (eh n))
      (ee n) (eo n) (mid n) (cc n) (by linarith) hrr hp ht hplus hminus hw
      hI.1 hI.2 (hm n hn') (ho n hn')
  · intro n hn'
    exact (interval_errors a b aa bb (c0 n) (hh n) ea eb (ec n) (eh n)
      ha hb' (hc n hn') (hs n hn')).2

/-- Primitive interval, exponential, midpoint and affine evaluation errors derive
actual supplied-box coverage/correction without a true-center error premise. -/
theorem finite_primitive_correction {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (u v : ι → ℕ) (e f : ι → Fin 2) (i j k : Fin 3)
    (a b c d rho t M : ℝ) (hab : a<b) (hcd : c<d) (hr : 1<rho) (N : ℕ) (hn : 0<N)
    (aa bb ea eb : ℝ) (ha : |aa-c|≤ea) (hb' : |bb-d|≤eb)
    (cc mid : ℕ → ℂ) (rx ry c0 hh rr ll ec eh ee eo er ex ey : ℕ → ℝ)
    (tt et ep em ew en : ℕ → ℝ) (p pm w : ℕ → ℂ)
    (hrr : ∀ k≤4*N,rr k≠0)
    (ht : ∀ k≤4*N,|tt k-angle N k|≤et k)
    (hplus : ∀ k≤4*N,‖p k-phase (tt k)‖≤ep k)
    (hminus : ∀ k≤4*N,‖pm k-phase (-tt k)‖≤em k)
    (hw : ∀ k≤4*N,‖w k-assemble (rr k) (p k) (pm k)‖≤ew k)
    (hc : ∀ m<4*N,|c0 m-(aa+bb)/2|≤ec m)
    (hm : ∀ m<4*N,‖mid m-(w m+w (m+1))/2‖≤ee m)
    (ho : ∀ m<4*N,‖cc m-((c0 m : ℂ)+(hh m : ℂ)*mid m)‖≤eo m)
    (hs : ∀ m<4*N,|hh m-(bb-aa)/2|≤eh m)
    (hp : ∀ m≤4*N,|rr m-rho|≤er m)
    (hlen : ∀ m<4*N,|ll m-‖w (m+1)-w m‖|≤en m)
    (hx : ∀ m<4*N,value (hh m) (rr m) (ll m)-rx m≤ex m)
    (hy : ∀ m<4*N,value (hh m) (rr m) (ll m)-ry m≤ey m)
    (hb : ∀ m<4*N,gridBudget rho N hh ec eh ee eo rr er et ep em ew ea eb m+lossBudget rho (sourceChord rho (angle N m) (angle N (m+1)))
      (hh m) (rr m) (ll m) (affineBudget ea eb (eh m)) (er m) (chordBudget rho rr er et ep em ew en m) (ex m) (ey m)≤
        slack c d rho (angle N m) (angle N (m+1)))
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
  apply ThinPartEllipseEndpointError.finite_evaluated_correction s coef u v e f i j k
    a b c d rho t M hab hcd hr N hn cc rx ry
    (gridBudget rho N hh ec eh ee eo rr er et ep em ew ea eb) hh rr ll (fun k => affineBudget ea eb (eh k)) er ex ey
    tt et ep em ew en p pm w hrr ht hplus hminus hw _ _ hp hlen hx hy hb hangle hbudget hM hdt
  · intro n hn'
    have hI := interval_errors c d aa bb (c0 n) (hh n) ea eb (ec n) (eh n)
      ha hb' (hc n hn') (hs n hn')
    exact grid_center_error c d rho N n hn' rr er tt et ep em ew p pm w
      (c0 n) (hh n) (affineBudget ea eb (ec n)) (affineBudget ea eb (eh n))
      (ee n) (eo n) (mid n) (cc n) (by linarith) hrr hp ht hplus hminus hw
      hI.1 hI.2 (hm n hn') (ho n hn')
  · intro n hn'
    exact (interval_errors c d aa bb (c0 n) (hh n) ea eb (ec n) (eh n)
      ha hb' (hc n hn') (hs n hn')).2

end Bolza.ThinPartEllipseCenterError
