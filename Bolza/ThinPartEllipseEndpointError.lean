/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartEllipseRadiusError

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartEllipseEndpointError
open Set Complex MeasureTheory
open ThinPartEllipseDomain (ellipse minor)
open ThinPartEllipseBoxes (normalized angle)
open ThinPartEllipsePerturbation (rectangle center slack)
open ThinPartEllipseRadiusError (sourceChord value lossBudget)

/-- Literal normalized endpoint assembly, before evaluation rounding. -/
def assemble (rr : ℝ) (p m : ℂ) : ℂ := ((rr : ℂ)*p+m/(rr : ℂ))/2

/-- The exact phase on the source's real angular grid. -/
def phase (t : ℝ) : ℂ := exp ((t : ℂ)*I)

theorem normalized_assemble (rho t : ℝ) :
    normalized rho t=assemble rho (phase t) (phase (-t)) := by
  simp [normalized,ThinPartEllipseFrontier.boundary,assemble,phase]

/-- Real angle perturbation has global unit Lipschitz constant; no smallness premise. -/
theorem phase_error (u v : ℝ) : ‖phase u-phase v‖≤|u-v| := by
  have he : phase u-phase v=phase v*(exp (I*((u-v : ℝ) : ℂ))-1) := by
    simp only [phase]
    rw [mul_sub,mul_one,← exp_add]
    congr 1
    push_cast
    ring
  rw [he,norm_mul,phase,Complex.norm_exp_ofReal_mul_I,one_mul,
    Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul]
  norm_num only [abs_of_pos (by norm_num : (0 : ℝ)<2)]
  have hs := Real.abs_sin_le_abs (x := (u-v)/2)
  rw [abs_div] at hs
  norm_num at hs
  linarith

/-- Evaluated phase error and angular grid error remain independent inputs. -/
theorem evaluated_phase_error (t tt et ep : ℝ) (p : ℂ)
    (ht : |tt-t|≤et) (hp : ‖p-phase tt‖≤ep) : ‖p-phase t‖≤ep+et := by
  exact (norm_sub_le_norm_sub_add_norm_sub p (phase tt) (phase t)).trans
    (add_le_add hp ((phase_error tt t).trans ht))

/-- Reciprocal propagation needs both actual parameters nonzero, even for signed inputs. -/
theorem inverse_error (rho rr er : ℝ) (hr : rho≠0) (hrr : rr≠0)
    (he : |rr-rho|≤er) :
    ‖(rr : ℂ)⁻¹-(rho : ℂ)⁻¹‖≤er/(|rr| *|rho|) := by
  have hr' : (rho : ℂ)≠0 := by exact_mod_cast hr
  have hrr' : (rr : ℂ)≠0 := by exact_mod_cast hrr
  rw [show (rr : ℂ)⁻¹-(rho : ℂ)⁻¹=(rho-rr)/(rr*rho) by field_simp,
    norm_div,norm_mul,←ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
  exact div_le_div_of_nonneg_right he (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- Normalized endpoint error from independent exponential and radius errors. -/
def assemblyBudget (rho rr er ep em : ℝ) : ℝ :=
  (er+|rr| *ep+em/|rr|+er/(|rr| *|rho|))/2

theorem assembly_error (rho rr t er ep em : ℝ) (p m : ℂ)
    (hr : rho≠0) (hrr : rr≠0) (he : |rr-rho|≤er)
    (hp : ‖p-phase t‖≤ep) (hm : ‖m-phase (-t)‖≤em) :
    ‖assemble rr p m-normalized rho t‖≤assemblyBudget rho rr er ep em := by
  have heq : assemble rr p m-normalized rho t=
      (((rr-rho : ℝ) : ℂ)*phase t+(rr : ℂ)*(p-phase t)+
        (m-phase (-t))/(rr : ℂ)+phase (-t)*((rr : ℂ)⁻¹-(rho : ℂ)⁻¹))/2 := by
    rw [normalized_assemble]
    unfold assemble
    push_cast
    simp only [div_eq_mul_inv]
    ring
  have hn (x : ℝ) : ‖phase x‖=1 := Complex.norm_exp_ofReal_mul_I x
  rw [heq,norm_div]
  norm_num only [norm_ofNat]
  apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ)≤2)
  have h1 : ‖((rr-rho : ℝ) : ℂ)*phase t‖≤er := by
    rw [norm_mul,hn,mul_one,Complex.norm_real,Real.norm_eq_abs];exact he
  have h2 : ‖(rr : ℂ)*(p-phase t)‖≤|rr| *ep := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs];gcongr
  have h3 : ‖(m-phase (-t))/(rr : ℂ)‖≤em/|rr| := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs]
    exact div_le_div_of_nonneg_right hm (abs_nonneg _)
  have h4 : ‖phase (-t)*((rr : ℂ)⁻¹-(rho : ℂ)⁻¹)‖≤er/(|rr| *|rho|) := by
    rw [norm_mul,hn,one_mul];exact inverse_error rho rr er hr hrr he
  change ‖_‖≤er+|rr| *ep+em/|rr|+er/(|rr| *|rho|)
  exact (norm_add_le _ _).trans (by
    linarith [norm_add_le (((rr-rho : ℝ) : ℂ)*phase t+(rr : ℂ)*(p-phase t))
      ((m-phase (-t))/(rr : ℂ)),norm_add_le (((rr-rho : ℝ) : ℂ)*phase t)
      ((rr : ℂ)*(p-phase t))])

/-- The final normalized endpoint evaluation error is not exact arithmetic. -/
def endpointBudget (rho rr er et ep em ew : ℝ) : ℝ :=
  ew+assemblyBudget rho rr er (ep+et) (em+et)

theorem endpoint_error (rho rr t tt er et ep em ew : ℝ) (p m w : ℂ)
    (hr : rho≠0) (hrr : rr≠0) (he : |rr-rho|≤er) (ht : |tt-t|≤et)
    (hp : ‖p-phase tt‖≤ep) (hm : ‖m-phase (-tt)‖≤em)
    (hw : ‖w-assemble rr p m‖≤ew) :
    ‖w-normalized rho t‖≤endpointBudget rho rr er et ep em ew := by
  apply (norm_sub_le_norm_sub_add_norm_sub w (assemble rr p m) (normalized rho t)).trans
  exact add_le_add hw (assembly_error rho rr t er (ep+et) (em+et) p m hr hrr he
    (evaluated_phase_error t tt et ep p ht hp)
    (evaluated_phase_error (-t) (-tt) et em m (by simpa only [neg_sub_neg,abs_sub_comm] using ht) hm))

/-- Primitive endpoint evaluations give both actual chord and midpoint error bounds. -/
theorem cell_errors (rho rr t0 t1 tt0 tt1 er et0 et1 ep0 ep1 em0 em1 ew0 ew1 en ee ll : ℝ)
    (p0 p1 m0 m1 w0 w1 mid : ℂ)
    (hr : rho≠0) (hrr : rr≠0) (he : |rr-rho|≤er)
    (ht0 : |tt0-t0|≤et0) (ht1 : |tt1-t1|≤et1)
    (hp0 : ‖p0-phase tt0‖≤ep0) (hp1 : ‖p1-phase tt1‖≤ep1)
    (hm0 : ‖m0-phase (-tt0)‖≤em0) (hm1 : ‖m1-phase (-tt1)‖≤em1)
    (hw0 : ‖w0-assemble rr p0 m0‖≤ew0) (hw1 : ‖w1-assemble rr p1 m1‖≤ew1)
    (hn : |ll-‖w1-w0‖|≤en) (hmid : ‖mid-(w0+w1)/2‖≤ee) :
    |ll-sourceChord rho t0 t1|≤
      endpointBudget rho rr er et0 ep0 em0 ew0+endpointBudget rho rr er et1 ep1 em1 ew1+en ∧
    ‖mid-(normalized rho t0+normalized rho t1)/2‖≤ee+
      (endpointBudget rho rr er et0 ep0 em0 ew0+endpointBudget rho rr er et1 ep1 em1 ew1)/2 := by
  have h0 := endpoint_error rho rr t0 tt0 er et0 ep0 em0 ew0 p0 m0 w0 hr hrr he ht0 hp0 hm0 hw0
  have h1 := endpoint_error rho rr t1 tt1 er et1 ep1 em1 ew1 p1 m1 w1 hr hrr he ht1 hp1 hm1 hw1
  exact ⟨ThinPartEllipseRadiusError.evaluated_chord_error _ _ _ _ _ _ _ _ h0 h1 hn,
    ThinPartEllipseRadiusError.evaluated_midpoint_error _ _ _ _ _ _ _ _ h0 h1 hmid⟩

/-- A nonreal endpoint with a genuine positive radius-parameter perturbation. -/
theorem endpoint_model :
    normalized 2 (Real.pi/2)=(3/4 : ℂ)*I ∧
    assemble 3 (phase (Real.pi/2)) (phase (-(Real.pi/2)))=(4/3 : ℂ)*I ∧
    ‖assemble 3 (phase (Real.pi/2)) (phase (-(Real.pi/2)))-normalized 2 (Real.pi/2)‖=(7/12 : ℝ) ∧
    endpointBudget 2 3 1 0 0 0 0=(7/12 : ℝ) ∧ (0 : ℝ)<7/12 := by
  have hp : phase (Real.pi/2)=I := by simp [phase,Complex.exp_mul_I]
  have hm : phase (-(Real.pi/2))= -I := by
    rw [phase,ofReal_neg,neg_mul,Complex.exp_neg]
    change (phase (Real.pi/2))⁻¹= -I
    rw [hp]
    norm_num
  have hn : normalized 2 (Real.pi/2)=(3/4 : ℂ)*I := by
    rw [normalized_assemble,hp,hm]
    norm_num [assemble]
    ring
  refine ⟨hn,?_,?_,by norm_num [endpointBudget,assemblyBudget],by norm_num⟩
  · rw [hp,hm];norm_num [assemble];ring
  · rw [hp,hm,hn]
    rw [show assemble 3 I (-I)-(3/4 : ℂ)*I=(7/12 : ℂ)*I by norm_num [assemble];ring]
    norm_num [norm_mul]


/-- Nodewise endpoint error budget on the actual quadrant grid. -/
def nodeBudget (rho : ℝ) (rr er et ep em ew : ℕ → ℝ) (n : ℕ) : ℝ :=
  endpointBudget rho (rr n) (er n) (et n) (ep n) (em n) (ew n)

def chordBudget (rho : ℝ) (rr er et ep em ew en : ℕ → ℝ) (n : ℕ) : ℝ :=
  nodeBudget rho rr er et ep em ew n+nodeBudget rho rr er et ep em ew (n+1)+en n

/-- Primitive node evaluations derive actual cell chord error; the last node is included. -/
theorem grid_chord_error (rho : ℝ) (N n : ℕ) (hn : n<4*N)
    (rr er tt et ep em ew en ll : ℕ → ℝ) (p m w : ℕ → ℂ)
    (hr : rho≠0) (hrr : ∀ k≤4*N,rr k≠0)
    (hp : ∀ k≤4*N,|rr k-rho|≤er k) (ht : ∀ k≤4*N,|tt k-angle N k|≤et k)
    (hplus : ∀ k≤4*N,‖p k-phase (tt k)‖≤ep k)
    (hminus : ∀ k≤4*N,‖m k-phase (-tt k)‖≤em k)
    (hw : ∀ k≤4*N,‖w k-assemble (rr k) (p k) (m k)‖≤ew k)
    (he : |ll n-‖w (n+1)-w n‖|≤en n) :
    |ll n-sourceChord rho (angle N n) (angle N (n+1))|≤
      chordBudget rho rr er et ep em ew en n := by
  have hh (k : ℕ) (hk : k≤4*N) :
      ‖w k-normalized rho (angle N k)‖≤nodeBudget rho rr er et ep em ew k :=
    endpoint_error rho (rr k) (angle N k) (tt k) (er k) (et k) (ep k) (em k) (ew k)
      (p k) (m k) (w k) hr (hrr k hk) (hp k hk) (ht k hk)
      (hplus k hk) (hminus k hk) (hw k hk)
  exact ThinPartEllipseRadiusError.evaluated_chord_error _ _ _ _ _ _ _ _
    (hh n (by omega)) (hh (n+1) (by omega)) he

/-- Actual source exponential evaluation bounds derive the chord input to
coverage/correction. Center error and all arithmetic bounds remain explicit. -/
theorem evaluated_cover (a b rho : ℝ) (hab : a<b) (hr : 1<rho) (N : ℕ) (hn : 0<N)
    (cc : ℕ → ℂ) (rx ry E hh rr ll eh er ex ey : ℕ → ℝ)
    (tt et ep em ew en : ℕ → ℝ) (p pm w : ℕ → ℂ)
    (hrr : ∀ k≤4*N,rr k≠0)
    (ht : ∀ k≤4*N,|tt k-angle N k|≤et k)
    (hplus : ∀ k≤4*N,‖p k-phase (tt k)‖≤ep k)
    (hminus : ∀ k≤4*N,‖pm k-phase (-tt k)‖≤em k)
    (hw : ∀ k≤4*N,‖w k-assemble (rr k) (p k) (pm k)‖≤ew k)
    (hc : ∀ k<4*N,‖cc k-center a b rho (angle N k) (angle N (k+1))‖≤E k)
    (hs : ∀ k<4*N,|hh k-(b-a)/2|≤eh k)
    (hp : ∀ k≤4*N,|rr k-rho|≤er k)
    (hlen : ∀ k<4*N,|ll k-‖w (k+1)-w k‖|≤en k)
    (hx : ∀ k<4*N,value (hh k) (rr k) (ll k)-rx k≤ex k)
    (hy : ∀ k<4*N,value (hh k) (rr k) (ll k)-ry k≤ey k)
    (hb : ∀ k<4*N,E k+lossBudget rho (sourceChord rho (angle N k) (angle N (k+1)))
      (hh k) (rr k) (ll k) (eh k) (er k) (chordBudget rho rr er et ep em ew en k) (ex k) (ey k)≤
        slack a b rho (angle N k) (angle N (k+1))) :
    frontier (ellipse a b rho)⊆⋃ k∈Finset.range (4*N),rectangle (cc k) (rx k) (ry k) := by
  apply ThinPartEllipseRadiusError.input_cover a b rho hab hr N hn cc rx ry E hh rr ll eh er
    (chordBudget rho rr er et ep em ew en) ex ey hc hs
    (fun k hk => hp k (by omega)) _ hx hy hb
  intro k hk
  exact grid_chord_error rho N k hk rr er tt et ep em ew en ll p pm w (by linarith)
    hrr hp ht hplus hminus hw (hlen k hk)

/-- Actual source exponential evaluation bounds derive the chord input to
coverage/correction. Center error and all arithmetic bounds remain explicit. -/
theorem finite_evaluated_correction {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (u v : ι → ℕ) (e f : ι → Fin 2) (i j k : Fin 3)
    (a b c d rho t M : ℝ) (hab : a<b) (hcd : c<d) (hr : 1<rho) (N : ℕ) (hn : 0<N)
    (cc : ℕ → ℂ) (rx ry E hh rr ll eh er ex ey : ℕ → ℝ)
    (tt et ep em ew en : ℕ → ℝ) (p pm w : ℕ → ℂ)
    (hrr : ∀ k≤4*N,rr k≠0)
    (ht : ∀ k≤4*N,|tt k-angle N k|≤et k)
    (hplus : ∀ k≤4*N,‖p k-phase (tt k)‖≤ep k)
    (hminus : ∀ k≤4*N,‖pm k-phase (-tt k)‖≤em k)
    (hw : ∀ k≤4*N,‖w k-assemble (rr k) (p k) (pm k)‖≤ew k)
    (hc : ∀ m<4*N,‖cc m-center c d rho (angle N m) (angle N (m+1))‖≤E m)
    (hs : ∀ m<4*N,|hh m-(d-c)/2|≤eh m)
    (hp : ∀ m≤4*N,|rr m-rho|≤er m)
    (hlen : ∀ m<4*N,|ll m-‖w (m+1)-w m‖|≤en m)
    (hx : ∀ m<4*N,value (hh m) (rr m) (ll m)-rx m≤ex m)
    (hy : ∀ m<4*N,value (hh m) (rr m) (ll m)-ry m≤ey m)
    (hb : ∀ m<4*N,E m+lossBudget rho (sourceChord rho (angle N m) (angle N (m+1)))
      (hh m) (rr m) (ll m) (eh m) (er m) (chordBudget rho rr er et ep em ew en m) (ex m) (ey m)≤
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
  apply ThinPartEllipseRadiusError.finite_input_correction s coef u v e f i j k
    a b c d rho t M hab hcd hr N hn cc rx ry E hh rr ll eh er
    (chordBudget rho rr er et ep em ew en) ex ey hc hs
    (fun m hm => hp m (by omega)) _ hx hy hb hangle hbudget hM hdt
  intro m hm
  exact grid_chord_error rho N m hm rr er tt et ep em ew en ll p pm w (by linarith)
    hrr hp ht hplus hminus hw (hlen m hm)

end Bolza.ThinPartEllipseEndpointError
