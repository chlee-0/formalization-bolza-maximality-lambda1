/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartEllipsePerturbation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartEllipseRadiusError
open Set Complex MeasureTheory
open ThinPartEllipseDomain (ellipse minor)
open ThinPartEllipseBoxes (normalized radius angle)
open ThinPartEllipsePerturbation (rectangle center slack)
local notation "CP" => ℂ × ℂ

/-- Literal normalized source radius polynomial. -/
def shape (rho l : ℝ) : ℝ := l/2+rho*l^2/4

def value (h rho l : ℝ) : ℝ := h*shape rho l

/-- Error bound with actual chord values; no global size bound is supplied. -/
def shapeError (l rr ll er el : ℝ) : ℝ :=
  el/2+er*l^2/4+|rr| *el*(|ll|+|l|)/4

def radiusError (rho l hh rr ll eh er el : ℝ) : ℝ :=
  eh*|shape rho l|+|hh| *shapeError l rr ll er el

/-- Endpoint approximation and subsequent norm evaluation errors both enter the
actual scalar chord bound. -/
theorem evaluated_chord_error (u0 u1 v0 v1 : ℂ) (ll e0 e1 en : ℝ)
    (h0 : ‖v0-u0‖≤e0) (h1 : ‖v1-u1‖≤e1) (hn : |ll-‖v1-v0‖|≤en) :
    |ll-‖u1-u0‖|≤e0+e1+en := by
  calc
    _ ≤ |ll-‖v1-v0‖|+|‖v1-v0‖-‖u1-u0‖| := abs_sub_le _ _ _
    _ ≤ e0+e1+en := by linarith [ThinPartEllipsePerturbation.chord_error u0 u1 v0 v1 e0 e1 h0 h1]

/-- The actual independent midpoint evaluation error is retained. -/
theorem evaluated_midpoint_error (u0 u1 v0 v1 mm : ℂ) (e0 e1 em : ℝ)
    (h0 : ‖v0-u0‖≤e0) (h1 : ‖v1-u1‖≤e1)
    (hm : ‖mm-(v0+v1)/2‖≤em) :
    ‖mm-(u0+u1)/2‖≤em+(e0+e1)/2 := by
  exact (norm_sub_le_norm_sub_add_norm_sub mm ((v0+v1)/2) ((u0+u1)/2)).trans
    (add_le_add hm (ThinPartEllipsePerturbation.midpoint_error u0 u1 v0 v1 e0 e1 h0 h1))

/-- Factor the quadratic difference before bounding it. -/
theorem shape_error (rho l rr ll er el : ℝ)
    (hr : |rr-rho|≤er) (hl : |ll-l|≤el) :
    |shape rr ll-shape rho l|≤shapeError l rr ll er el := by
  have he : shape rr ll-shape rho l=
      ((ll-l)/2+(rr-rho)*l^2/4)+rr*(ll-l)*(ll+l)/4 := by unfold shape; ring
  rw [he]
  calc
    _ ≤ |(ll-l)/2|+|(rr-rho)*l^2/4|+|rr*(ll-l)*(ll+l)/4| :=
      (abs_add_le _ _).trans (by linarith [abs_add_le ((ll-l)/2) ((rr-rho)*l^2/4)])
    _ = |ll-l|/2+|rr-rho| *l^2/4+|rr| *|ll-l| *|ll+l|/4 := by
      norm_num [abs_div,abs_mul,abs_sq]
    _ ≤ shapeError l rr ll er el := by
      unfold shapeError
      have hel : 0≤el := (abs_nonneg _).trans hl
      gcongr
      exact abs_add_le _ _

/-- Scale and normalized-radius errors give the actual source-radius error. -/
theorem value_error (h rho l hh rr ll eh er el : ℝ)
    (hh' : |hh-h|≤eh) (hr : |rr-rho|≤er) (hl : |ll-l|≤el) :
    |value hh rr ll-value h rho l|≤radiusError rho l hh rr ll eh er el := by
  have he : value hh rr ll-value h rho l=
      (hh-h)*shape rho l+hh*(shape rr ll-shape rho l) := by unfold value; ring
  rw [he]
  calc
    _ ≤ |(hh-h)*shape rho l|+|hh*(shape rr ll-shape rho l)| := abs_add_le _ _
    _ = |hh-h| *|shape rho l|+|hh| *|shape rr ll-shape rho l| := by rw [abs_mul,abs_mul]
    _ ≤ radiusError rho l hh rr ll eh er el := by
      unfold radiusError
      gcongr
      exact shape_error rho l rr ll er el hr hl

/-- Keep the last arithmetic/conversion loss one-sided, so outward radii help. -/
theorem radius_loss (h rho l hh rr ll eh er el rx ex : ℝ)
    (hh' : |hh-h|≤eh) (hr : |rr-rho|≤er) (hl : |ll-l|≤el)
    (hx : value hh rr ll-rx≤ex) :
    value h rho l-rx≤radiusError rho l hh rr ll eh er el+ex := by
  have he := value_error h rho l hh rr ll eh er el hh' hr hl
  have hh'' := (abs_le.mp he).1
  linarith

/-- Exact binding to the already proved literal source radius definition. -/
theorem radius_value (a b rho t0 t1 : ℝ) :
    radius a b rho t0 t1=value ((b-a)/2) rho ‖normalized rho t1-normalized rho t0‖ := rfl

/-- The two actual coordinate radii can have different final losses. -/
theorem source_losses (a b rho t0 t1 hh rr ll eh er el rx ry ex ey : ℝ)
    (hh' : |hh-(b-a)/2|≤eh) (hr : |rr-rho|≤er)
    (hl : |ll-‖normalized rho t1-normalized rho t0‖|≤el)
    (hx : value hh rr ll-rx≤ex) (hy : value hh rr ll-ry≤ey) :
    radius a b rho t0 t1-rx≤
      radiusError rho ‖normalized rho t1-normalized rho t0‖ hh rr ll eh er el+max ex ey ∧
    radius a b rho t0 t1-ry≤
      radiusError rho ‖normalized rho t1-normalized rho t0‖ hh rr ll eh er el+max ex ey := by
  rw [radius_value]
  constructor
  · exact (radius_loss _ _ _ _ _ _ _ _ _ _ _ hh' hr hl hx).trans (by linarith [le_max_left ex ey])
  · exact (radius_loss _ _ _ _ _ _ _ _ _ _ _ hh' hr hl hy).trans (by linarith [le_max_right ex ey])

/-- Final center evaluation error is distinct from earlier affine input errors. -/
theorem evaluated_center_error (c h m cc hh mm out : ℂ) (ec eh em eo : ℝ)
    (hc : ‖cc-c‖≤ec) (hh' : ‖hh-h‖≤eh) (hm : ‖mm-m‖≤em)
    (ho : ‖out-(cc+hh*mm)‖≤eo) :
    ‖out-(c+h*m)‖≤eo+ec+eh*‖m‖+‖hh‖*em := by
  have he := ThinPartEllipsePerturbation.affine_center_error c h m cc hh mm ec eh em hc hh' hm
  exact (norm_sub_le_norm_sub_add_norm_sub out (cc+hh*mm) (c+h*m)).trans (by linarith)

/-- Actual normalized source chord, kept independent of its evaluated approximation. -/
def sourceChord (rho t0 t1 : ℝ) : ℝ := ‖normalized rho t1-normalized rho t0‖

def lossBudget (rho l hh rr ll eh er el ex ey : ℝ) : ℝ :=
  radiusError rho l hh rr ll eh er el+max ex ey

/-- Explicit scale/parameter/chord and final arithmetic bounds derive supplied
rectangle coverage. No source-radius loss law is assumed. -/
theorem input_cover (a b rho : ℝ) (hab : a<b) (hr : 1<rho) (N : ℕ) (hn : 0<N)
    (cc : ℕ → ℂ) (rx ry E hh rr ll eh er el ex ey : ℕ → ℝ)
    (hc : ∀ k<4*N,‖cc k-center a b rho (angle N k) (angle N (k+1))‖≤E k)
    (hs : ∀ k<4*N,|hh k-(b-a)/2|≤eh k)
    (hp : ∀ k<4*N,|rr k-rho|≤er k)
    (hl : ∀ k<4*N,|ll k-sourceChord rho (angle N k) (angle N (k+1))|≤el k)
    (hx : ∀ k<4*N,value (hh k) (rr k) (ll k)-rx k≤ex k)
    (hy : ∀ k<4*N,value (hh k) (rr k) (ll k)-ry k≤ey k)
    (hb : ∀ k<4*N,E k+lossBudget rho (sourceChord rho (angle N k) (angle N (k+1)))
      (hh k) (rr k) (ll k) (eh k) (er k) (el k) (ex k) (ey k)≤
        slack a b rho (angle N k) (angle N (k+1))) :
    frontier (ellipse a b rho)⊆⋃ k∈Finset.range (4*N),rectangle (cc k) (rx k) (ry k) := by
  apply ThinPartEllipsePerturbation.perturbed_cover a b rho hab hr N hn cc rx ry E
    (fun k => lossBudget rho (sourceChord rho (angle N k) (angle N (k+1)))
      (hh k) (rr k) (ll k) (eh k) (er k) (el k) (ex k) (ey k)) hc _ _ hb
  · intro k hk
    exact (source_losses a b rho _ _ _ _ _ _ _ _ _ _ _ _
      (hs k hk) (hp k hk) (hl k hk) (hx k hk) (hy k hk)).1
  · intro k hk
    exact (source_losses a b rho _ _ _ _ _ _ _ _ _ _ _ _
      (hs k hk) (hp k hk) (hl k hk) (hx k hk) (hy k hk)).2

/-- Actual finite continued weighted Laplacians receive radius-input propagation
through to the unchanged exact endpoint correction. -/
theorem finite_input_correction {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (u v : ι → ℕ) (e f : ι → Fin 2) (i j k : Fin 3)
    (a b c d rho t M : ℝ) (hab : a<b) (hcd : c<d) (hr : 1<rho) (N : ℕ) (hn : 0<N)
    (cc : ℕ → ℂ) (rx ry E hh rr ll eh er el ex ey : ℕ → ℝ)
    (hc : ∀ m<4*N,‖cc m-center c d rho (angle N m) (angle N (m+1))‖≤E m)
    (hs : ∀ m<4*N,|hh m-(d-c)/2|≤eh m)
    (hp : ∀ m<4*N,|rr m-rho|≤er m)
    (hl : ∀ m<4*N,|ll m-sourceChord rho (angle N m) (angle N (m+1))|≤el m)
    (hx : ∀ m<4*N,value (hh m) (rr m) (ll m)-rx m≤ex m)
    (hy : ∀ m<4*N,value (hh m) (rr m) (ll m)-ry m≤ey m)
    (hb : ∀ m<4*N,E m+lossBudget rho (sourceChord rho (angle N m) (angle N (m+1)))
      (hh m) (rr m) (ll m) (eh m) (er m) (el m) (ex m) (ey m)≤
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
  apply ThinPartEllipsePerturbation.finite_perturbed_correction s coef u v e f i j k
    a b c d rho t M hab hcd hr N hn cc rx ry E
    (fun m => lossBudget rho (sourceChord rho (angle N m) (angle N (m+1)))
      (hh m) (rr m) (ll m) (eh m) (er m) (el m) (ex m) (ey m)) hc _ _ hb hangle hbudget hM hdt
  · intro m hm
    exact (source_losses c d rho _ _ _ _ _ _ _ _ _ _ _ _
      (hs m hm) (hp m hm) (hl m hm) (hx m hm) (hy m hm)).1
  · intro m hm
    exact (source_losses c d rho _ _ _ _ _ _ _ _ _ _ _ _
      (hs m hm) (hp m hm) (hl m hm) (hx m hm) (hy m hm)).2

/-- Actual source radius has a positive scale-error loss; different final coordinate
losses are recorded exactly. This is exact real arithmetic, not runtime execution. -/
theorem radius_model :
    sourceChord 2 0 Real.pi=(5/2 : ℝ) ∧
    radius (-1) 1 2 0 Real.pi=(35/8 : ℝ) ∧
    radiusError 2 (5/2) (99/100) 2 (5/2) (1/100) 0 0=(7/160 : ℝ) ∧
    radius (-1) 1 2 0 Real.pi-value (99/100) 2 (5/2)=(7/160 : ℝ) ∧
    radius (-1) 1 2 0 Real.pi-(value (99/100) 2 (5/2)-1/100)=(43/800 : ℝ) ∧
    (0 : ℝ)<7/160 ∧
    lossBudget 2 (5/2) (99/100) 2 (5/2) (1/100) 0 0 0 (1/100)=(43/800 : ℝ) := by
  have h0 : normalized 2 0=(5/4 : ℂ) := by
    rw [normalized,ThinPartEllipseFrontier.boundary_cartesian _ _ _ _ (by norm_num)]
    norm_num [ThinPartEllipseDomain.major,minor]
  have hp : normalized 2 Real.pi=(-5/4 : ℂ) := by
    rw [normalized,ThinPartEllipseFrontier.boundary_cartesian _ _ _ _ (by norm_num)]
    norm_num [ThinPartEllipseDomain.major,minor]
  have hl : sourceChord 2 0 Real.pi=(5/2 : ℝ) := by
    unfold sourceChord
    rw [h0,hp]
    norm_num
  have hv : radius (-1) 1 2 0 Real.pi=(35/8 : ℝ) := by
    rw [radius_value]
    change value ((1-(-1))/2) 2 (sourceChord 2 0 Real.pi)=35/8
    rw [hl]
    norm_num [value,shape]
  refine ⟨hl,hv,?_,?_,?_,by norm_num,?_⟩ <;>
    norm_num [radiusError,shapeError,lossBudget,value,shape,hv]

end Bolza.ThinPartEllipseRadiusError
