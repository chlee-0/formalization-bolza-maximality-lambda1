/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartIntrinsicSpectrum
public import Bolza.EnergyGap

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartTemple
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The actual quadratic shifted-operator pairing, before any spectral hypothesis. -/
theorem shifted_pairing (y x : H) (a b : ℝ) :
    ⟪y-a • x,y-b • x⟫_ℝ = ‖y‖^2-(a+b)*⟪y,x⟫_ℝ+a*b*‖x‖^2 := by
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  rw [real_inner_comm x y]
  ring

/-- A complementary form gap makes the polynomial pairing nonnegative.
The identity uses only the first operator application, not membership in the domain of T^2. -/
theorem complementary_nonneg (y x : H) (lambda nu : ℝ) (hl : lambda ≤ nu)
    (hg : nu*‖x‖^2 ≤ ⟪y,x⟫_ℝ) : 0 ≤ ⟪y-lambda • x,y-nu • x⟫_ℝ := by
  have hid : ⟪y-lambda • x,y-nu • x⟫_ℝ =
      ‖y-nu • x‖^2+(nu-lambda)*(⟪y,x⟫_ℝ-nu*‖x‖^2) := by
    rw [shifted_pairing,← real_inner_self_eq_norm_sq (y-nu • x),shifted_pairing]
    ring
  rw [hid]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hg))

variable (T : H →ₗ.[ℝ] H) (hT : T.IsFormalAdjoint T)

include hT in
/-- Symmetry and a genuine eigenvector remove the projected part of the polynomial pairing. -/
theorem polynomial_split (lambda nu : ℝ) (x p v : T.domain) (hx : x=p+v)
    (hp : T p=lambda • (p : H)) :
    ⟪T x-lambda • (x : H),T x-nu • (x : H)⟫_ℝ =
      ⟪T v-lambda • (v : H),T v-nu • (v : H)⟫_ℝ := by
  have hcross : ⟪T v-lambda • (v : H),(p : H)⟫_ℝ=0 := by
    rw [inner_sub_left,hT v p,hp,real_inner_smul_right,real_inner_smul_left]
    ring
  have h1 : T x-lambda • (x : H)=T v-lambda • (v : H) := by
    rw [hx,T.map_add,hp,Submodule.coe_add,smul_add]
    module
  have h2 : T x-nu • (x : H)=(lambda-nu) • (p : H)+(T v-nu • (v : H)) := by
    rw [hx,T.map_add,hp,Submodule.coe_add,smul_add]
    module
  rw [h1,h2,inner_add_right,real_inner_smul_right,hcross,mul_zero,zero_add]

variable (E Z : Submodule ℝ H) [E.HasOrthogonalProjection]
    (hED : E ≤ T.domain) (hEZ : E ≤ Z)

def projected (x : T.domain) : T.domain :=
  Bolza.EnergyGap.projected T.domain E (fun v => hED (E.orthogonalProjectionOnto (v : H)).property) x

def remainder (x : T.domain) : T.domain := x-projected T E hED x

include hEZ in
/-- Projection into the actual eigen-subspace preserves the intended reducing scalar space. -/
theorem remainder_space (x : T.domain) (hx : (x : H) ∈ Z) :
    (remainder T E hED x : H) ∈ Z :=
  Z.sub_mem hx (hEZ (Bolza.EnergyGap.projected_mem T.domain E _ x))

theorem remainder_orthogonal (x : T.domain) : (remainder T E hED x : H) ∈ Eᗮ :=
  E.sub_starProjection_mem_orthogonal (x : H)

include hT hED hEZ in
/-- Actual domain, eigen-subspace and complementary form-gap data derive polynomial positivity.
Z may be the actual mean-zero space, so no false positive gap on the constants is imposed. -/
theorem polynomial_nonneg (lambda nu : ℝ) (hl : lambda ≤ nu)
    (he : ∀ p : T.domain,(p : H) ∈ E → T p=lambda • (p : H))
    (hg : ∀ v : T.domain,(v : H) ∈ Z → (v : H) ∈ Eᗮ → nu*‖(v : H)‖^2 ≤ ⟪T v,(v : H)⟫_ℝ)
    (x : T.domain) (hx : (x : H) ∈ Z) :
    0 ≤ ⟪T x-lambda • (x : H),T x-nu • (x : H)⟫_ℝ := by
  rw [polynomial_split T hT lambda nu x (projected T E hED x) (remainder T E hED x)
    (by dsimp [remainder]; module) (he _ (Bolza.EnergyGap.projected_mem T.domain E _ x))]
  exact complementary_nonneg _ _ lambda nu hl
    (hg _ (remainder_space T E Z hED hEZ x hx) (remainder_orthogonal T E hED x))

variable {ι : Type*}

def mass (s : Finset ι) (x : ι → T.domain) : ℝ := ∑ i ∈ s,‖(x i : H)‖^2

def energy (s : Finset ι) (x : ι → T.domain) : ℝ := ∑ i ∈ s,⟪T (x i),(x i : H)⟫_ℝ

def residual (s : Finset ι) (x : ι → T.domain) (sigma : ℝ) : ℝ :=
  ∑ i ∈ s,‖T (x i)-sigma • (x i : H)‖^2

/-- Exact aggregate shifted-residual identity; no equal-component Rayleigh quotients are assumed. -/
theorem polynomial_sum (s : Finset ι) (x : ι → T.domain) (lambda nu sigma : ℝ) :
    (∑ i ∈ s,⟪T (x i)-lambda • (x i : H),T (x i)-nu • (x i : H)⟫_ℝ) =
      residual T s x sigma+(2*sigma-lambda-nu)*energy T s x+(lambda*nu-sigma^2)*mass T s x := by
  have hid (i : ι) : ⟪T (x i)-lambda • (x i : H),T (x i)-nu • (x i : H)⟫_ℝ =
      ‖T (x i)-sigma • (x i : H)‖^2+
        (2*sigma-lambda-nu)*⟪T (x i),(x i : H)⟫_ℝ+(lambda*nu-sigma^2)*‖(x i : H)‖^2 := by
    rw [shifted_pairing,← real_inner_self_eq_norm_sq (T (x i)-sigma • (x i : H)),shifted_pairing]
    ring
  simp_rw [hid]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum]
  rfl

include hT hED hEZ in
/-- The Temple lower bound for a finite actual operator-domain family, with actual aggregate
mass, energy and shifted residual. The complementary gap and eigen-subspace are explicit inputs. -/
theorem lower_bound (lambda nu sigma mu : ℝ) (hl : lambda ≤ nu) (hmu : mu < nu)
    (he : ∀ p : T.domain,(p : H) ∈ E → T p=lambda • (p : H))
    (hg : ∀ v : T.domain,(v : H) ∈ Z → (v : H) ∈ Eᗮ → nu*‖(v : H)‖^2 ≤ ⟪T v,(v : H)⟫_ℝ)
    (s : Finset ι) (x : ι → T.domain) (hx : ∀ i ∈ s,(x i : H) ∈ Z)
    (hmass : 0 < mass T s x) (henergy : energy T s x=mu*mass T s x) :
    mu-(residual T s x sigma/mass T s x-(mu-sigma)^2)/(nu-mu) ≤ lambda := by
  have hp : 0 ≤ ∑ i ∈ s,⟪T (x i)-lambda • (x i : H),T (x i)-nu • (x i : H)⟫_ℝ :=
    Finset.sum_nonneg (fun i hi => polynomial_nonneg T hT E Z hED hEZ lambda nu hl he hg (x i) (hx i hi))
  rw [polynomial_sum T s x lambda nu sigma,henergy] at hp
  have hfrac : (mu-lambda)*(nu-mu)+(mu-sigma)^2 ≤ residual T s x sigma/mass T s x :=
    (le_div_iff₀ hmass).mpr (by nlinarith [hp])
  have hbound : (mu-lambda)*(nu-mu) ≤ residual T s x sigma/mass T s x-(mu-sigma)^2 := by
    linarith [hfrac]
  have hd := (le_div_iff₀ (sub_pos.mpr hmu)).mpr hbound
  linarith
/-- Exact rational endpoint arithmetic from the Temple statement. These scalar
bounds are inputs here; this does not certify any trial integrals or instantiate Bolza. -/
theorem certified_arithmetic (mu eta lambda : ℝ)
    (hlo : 3.8388872722 ≤ mu) (hhi : mu ≤ 3.8388872818)
    (heta : eta ≤ 0.000007246951)
    (hbound : mu-eta/(5.31887-mu) ≤ lambda) : 3.838882375554 ≤ lambda := by
  have hd : 0 < (5.31887 : ℝ)-mu := by linarith
  have hc : 0 ≤ (0.000007246951 : ℝ)/(5.31887-3.8388872818) := by norm_num
  have hex : (0.000007246951 : ℝ) =
      (0.000007246951/(5.31887-3.8388872818))*(5.31887-3.8388872818) := by norm_num
  have hq : eta/(5.31887-mu) ≤ 0.000007246951/(5.31887-3.8388872818) :=
    (div_le_iff₀ hd).mpr (by nlinarith [heta,hhi])
  have hn : (3.838882375554 : ℝ) ≤
      3.8388872722-0.000007246951/(5.31887-3.8388872818) := by norm_num
  linarith
end Bolza.ThinPartTemple
