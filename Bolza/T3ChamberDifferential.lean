/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartCertificateJets

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.T3ChamberDifferential
open Complex Set
open ThinPartFermi (Plane)
open ThinPartGnomonicChamber ThinPartGnomonicJacobian ThinPartCertificateEnergy

/-- Actual real Frechet derivative written in Wirtinger coordinates. The factor
one half is part of f_z, before any metric coefficient is used. -/
def dz (f : Plane → ℝ) (z : Plane) : ℂ :=
  ((fderiv ℝ f z (1,0) : ℂ)-I*(fderiv ℝ f z (0,1) : ℂ))/2

def dzbar (f : Plane → ℝ) (z : Plane) : ℂ :=
  ((fderiv ℝ f z (1,0) : ℂ)+I*(fderiv ℝ f z (0,1) : ℂ))/2

theorem dzbar_eq (f : Plane → ℝ) (z : Plane) : dzbar f z=star (dz f z) := by
  simp [dz,dzbar,map_div,map_sub,map_mul,Complex.star_def]

/-- Solve the two real chain-rule equations. The denominator is the actual
complex Jacobian, not a supplied invertibility or Jet-correctness premise. -/
theorem reconstruct (a b : ℂ) (gx gy : ℝ)
    (hj : complexJacobian a b≠0) :
    (((a.re*gx+a.im*gy : ℝ) : ℂ)*star b-
      ((b.re*gx+b.im*gy : ℝ) : ℂ)*star a)/complexJacobian a b=
        ((gx : ℂ)-I*(gy : ℂ))/2 := by
  apply (div_eq_iff hj).mpr
  apply Complex.ext <;>
    simp [complexJacobian,Complex.mul_re,Complex.mul_im,Complex.div_ofReal_re,
      Complex.div_ofReal_im,Complex.star_def] <;> ring

/-- Input slots are exactly (f_s, f_theta/s). Recovering the ordinary theta
partial multiplies the third slot by s once. This definition is used only where
the chamber's Jacobian is nonsingular. -/
def fromScaled (p : Plane) (fs ft : ℝ) : ℂ :=
  ((fs : ℂ)*star (coordinatePartial p (0,1))-
      (p.1*ft : ℝ)*star (coordinatePartial p (1,0)))/
    complexJacobian (coordinatePartial p (1,0)) (coordinatePartial p (0,1))

theorem actual_dz (f : Plane → ℝ) (p : Plane) (hp : p∈rectangle)
    (hf : DifferentiableAt ℝ f (point p)) :
    fromScaled p (ThinPartCertificateJets.sample (f ∘ point) p).2.1
      (ThinPartCertificateJets.sample (f ∘ point) p).2.2=dz f (point p) := by
  have hs : p.1≠0 := hp.1.1.ne'
  unfold fromScaled ThinPartCertificateJets.sample
  rw [mul_div_cancel₀ _ hs]
  rw [scalar_chain f p hp hf,scalar_chain f p hp hf]
  exact reconstruct _ _ _ _ (actual_complexJacobian_ne p hp)

/-- The reciprocal slot is not used at the vertex: totalized division would
erase the regular angular extension there. -/
theorem sample_vertex_angular (f : Plane → ℝ) (theta : ℝ) :
    (ThinPartCertificateJets.sample f (0,theta)).2.2=0 := by
  simp [ThinPartCertificateJets.sample]

/-- Polarization with the source rho convention. Physical native-metric
identification is a separate adapter; this algebra fixes the factor four. -/
theorem dz_pair (f h : Plane → ℝ) (z : Plane) (rho : ℝ) :
    4*(dz f z*star (dz h z)).re/rho=
      (fderiv ℝ f z (1,0)*fderiv ℝ h z (1,0)+
        fderiv ℝ f z (0,1)*fderiv ℝ h z (0,1))/rho := by
  simp [dz,Complex.mul_re,Complex.mul_im,Complex.div_ofReal_re,
    Complex.div_ofReal_im,Complex.star_def]
  ring

end Bolza.T3ChamberDifferential

run_cmd do
  for n in [
    ``Bolza.T3ChamberDifferential.dz,
    ``Bolza.T3ChamberDifferential.dzbar,
    ``Bolza.T3ChamberDifferential.dzbar_eq,
    ``Bolza.T3ChamberDifferential.reconstruct,
    ``Bolza.T3ChamberDifferential.fromScaled,
    ``Bolza.T3ChamberDifferential.actual_dz,
    ``Bolza.T3ChamberDifferential.sample_vertex_angular,
    ``Bolza.T3ChamberDifferential.dz_pair] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print Bolza.T3ChamberDifferential.dz
#print axioms Bolza.T3ChamberDifferential.dz
#print Bolza.T3ChamberDifferential.dzbar
#print axioms Bolza.T3ChamberDifferential.dzbar
#print Bolza.T3ChamberDifferential.dzbar_eq
#print axioms Bolza.T3ChamberDifferential.dzbar_eq
#print Bolza.T3ChamberDifferential.reconstruct
#print axioms Bolza.T3ChamberDifferential.reconstruct
#print Bolza.T3ChamberDifferential.fromScaled
#print axioms Bolza.T3ChamberDifferential.fromScaled
#print Bolza.T3ChamberDifferential.actual_dz
#print axioms Bolza.T3ChamberDifferential.actual_dz
#print Bolza.T3ChamberDifferential.sample_vertex_angular
#print axioms Bolza.T3ChamberDifferential.sample_vertex_angular
#print Bolza.T3ChamberDifferential.dz_pair
#print axioms Bolza.T3ChamberDifferential.dz_pair
