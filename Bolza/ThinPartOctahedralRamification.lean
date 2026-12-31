/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexDensityFactor
import Bolza.ThinPartVertexRealDensity
import Mathlib.Analysis.Analytic.Order
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Local degrees of the actual octahedral arguments on the stereographic sphere. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThinPartOctahedralRamification

open ThinPartVertexDensityFactor (A B E Ap Ep g A_analytic A_derivative E_derivative)

def D (z : ℂ) : ℂ := z ^ 4 * E z

/-- The face chart sends the order-three value to zero. -/
def face : ℂ → ℂ := fun z => A z ^ 3 / D z

/-- The edge chart sends the order-two value to zero. -/
def edge : ℂ → ℂ := fun z => -(B z ^ 2) / D z

/-- The vertex chart sends the pole of the face argument to zero. -/
def vertex : ℂ → ℂ := fun z => D z / A z ^ 3

theorem vertex_eq_argument (z : ℂ) : vertex z = z ^ 4 * g z := by
  unfold vertex D g
  rw [mul_div_assoc]

private theorem D_ne {z : ℂ} (hz : z ≠ 0) (hr : z ^ 4 ≠ 1) : D z ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ hz)
    (mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr hr)))

theorem edge_eq_one_sub_face {z : ℂ} (hD : D z ≠ 0) :
    edge z = 1 - face z := by
  have hnum : -(B z ^ 2) = D z - A z ^ 3 := by
    unfold D
    linear_combination ThinPartVertexRealDensity.octahedral_identity z
  rw [edge, hnum, sub_div, div_self hD, face]

private theorem A_at_root {z : ℂ} (hr : z ^ 4 = 1) : A z = 16 := by
  rw [A, show z ^ 8 = (z ^ 4) ^ 2 by ring, hr]
  norm_num

private theorem B_at_root {z : ℂ} (hr : z ^ 4 = 1) : B z = -64 := by
  rw [B, show z ^ 12 = (z ^ 4) ^ 3 by ring, show z ^ 8 = (z ^ 4) ^ 2 by ring, hr]
  norm_num

private theorem A_order {z : ℂ} (hA : A z = 0) (hz : z ≠ 0) :
    analyticOrderAt A z = 1 := by
  apply (A_analytic z).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hA
  rw [(A_derivative z).deriv, Ap, show 8 * z ^ 7 + 56 * z ^ 3 =
    8 * z ^ 3 * (z ^ 4 + 7) by ring]
  apply mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))
  intro hp
  have ht : z ^ 4 = -7 := by linear_combination hp
  rw [A, show z ^ 8 = (z ^ 4) ^ 2 by ring, ht] at hA
  norm_num at hA

private theorem B_order {z : ℂ} (hB : B z = 0) (hz : z ≠ 0) :
    analyticOrderAt B z = 1 := by
  have hb : AnalyticAt ℂ B z := by unfold B; fun_prop
  apply hb.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hB
  have hd : HasDerivAt B (12 * z ^ 3 * ((z ^ 4) ^ 2 - 22 * z ^ 4 - 11)) z := by
    convert (((((hasDerivAt_id z).pow 12).sub (((hasDerivAt_id z).pow 8).const_mul 33)).sub
      (((hasDerivAt_id z).pow 4).const_mul 33)).add_const 1) using 1 <;>
      first | rfl | (simp [B, id_eq]; ring)
  rw [hd.deriv]
  apply mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))
  intro hp
  let t := z ^ 4
  change t ^ 2 - 22 * t - 11 = 0 at hp
  have hbt : t ^ 3 - 33 * t ^ 2 - 33 * t + 1 = 0 := by
    simpa only [B, t, ← pow_mul] using hB
  have ht : 11 * t + 5 = 0 := by
    linear_combination -(1 / 24 : ℂ) * hbt + ((t - 11) / 24) * hp
  have ht' : t = -(5 : ℂ) / 11 := by linear_combination (1 / 11 : ℂ) * ht
  rw [ht'] at hp
  norm_num at hp

private theorem order_div {f h : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hh : AnalyticAt ℂ h z) (hn : h z ≠ 0) :
    analyticOrderAt (f / h) z = analyticOrderAt f z := by
  rw [div_eq_mul_inv, analyticOrderAt_mul hf (hh.inv hn),
    (hh.inv hn).analyticOrderAt_eq_zero.mpr (inv_ne_zero hn), add_zero]

theorem face_order {z : ℂ} (hA : A z = 0) :
    AnalyticAt ℂ face z ∧ analyticOrderAt face z = 3 := by
  have hz : z ≠ 0 := by rintro rfl; norm_num [A] at hA
  have hr : z ^ 4 ≠ 1 := by intro hr; rw [A_at_root hr] at hA; norm_num at hA
  have hD : AnalyticAt ℂ D z := by unfold D E; fun_prop
  refine ⟨((A_analytic z).pow 3).div hD (D_ne hz hr), ?_⟩
  change analyticOrderAt (A ^ 3 / D) z = 3
  rw [order_div ((A_analytic z).pow 3) hD (D_ne hz hr),
    analyticOrderAt_pow (A_analytic z), A_order hA hz] <;> simp

theorem edge_order {z : ℂ} (hB : B z = 0) :
    AnalyticAt ℂ edge z ∧ analyticOrderAt edge z = 2 := by
  have hz : z ≠ 0 := by rintro rfl; norm_num [B] at hB
  have hr : z ^ 4 ≠ 1 := by intro hr; rw [B_at_root hr] at hB; norm_num at hB
  have hD : AnalyticAt ℂ D z := by unfold D E; fun_prop
  have hb : AnalyticAt ℂ B z := by unfold B; fun_prop
  refine ⟨(hb.pow 2).neg.div hD (D_ne hz hr), ?_⟩
  change analyticOrderAt (-(B ^ 2) / D) z = 2
  rw [order_div (hb.pow 2).neg hD (D_ne hz hr), analyticOrderAt_neg,
    analyticOrderAt_pow hb, B_order hB hz] <;> simp

theorem vertex_order_zero :
    AnalyticAt ℂ vertex 0 ∧ analyticOrderAt vertex 0 = 4 := by
  have hE : AnalyticAt ℂ E 0 := by unfold E; fun_prop
  have hA : A 0 ≠ 0 := by norm_num [A]
  have hD : AnalyticAt ℂ D 0 := by unfold D E; fun_prop
  refine ⟨hD.div ((A_analytic 0).pow 3) (pow_ne_zero _ hA), ?_⟩
  change analyticOrderAt (D / A ^ 3) 0 = 4
  rw [order_div hD ((A_analytic 0).pow 3) (pow_ne_zero _ hA)]
  change analyticOrderAt (id ^ 4 * E) 0 = 4
  rw [analyticOrderAt_mul (analyticAt_id.pow 4) hE, analyticOrderAt_pow analyticAt_id,
    analyticOrderAt_id, hE.analyticOrderAt_eq_zero.mpr (by norm_num [E])] <;> simp

theorem vertex_order_root {z : ℂ} (hr : z ^ 4 = 1) :
    AnalyticAt ℂ vertex z ∧ analyticOrderAt vertex z = 4 := by
  have hp : AnalyticAt ℂ (fun w : ℂ => w ^ 4 - 1) z := by fun_prop
  have hd : HasDerivAt (fun w : ℂ => w ^ 4 - 1) (4 * z ^ 3) z := by
    convert ((hasDerivAt_id z).pow 4).sub_const (1 : ℂ) using 1 <;>
      first | rfl | norm_num [id_eq]
  have hpn : deriv (fun w : ℂ => w ^ 4 - 1) z ≠ 0 := by
    rw [hd.deriv]
    have hz : z ≠ 0 := by intro hz; simp [hz] at hr
    simpa using mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) (pow_ne_zero 3 hz)
  have hporder := hp.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (sub_eq_zero.mpr hr) hpn
  have hA : A z ≠ 0 := by rw [A_at_root hr]; norm_num
  have hD : AnalyticAt ℂ D z := by unfold D E; fun_prop
  refine ⟨hD.div ((A_analytic z).pow 3) (pow_ne_zero _ hA), ?_⟩
  change analyticOrderAt (D / A ^ 3) z = 4
  rw [order_div hD ((A_analytic z).pow 3) (pow_ne_zero _ hA)]
  let P : ℂ → ℂ := fun w => w ^ 4 - 1
  let C : ℂ → ℂ := fun w => w ^ 4 * 108
  have hc : AnalyticAt ℂ C z := by dsimp [C]; fun_prop
  have hco : analyticOrderAt C z = 0 := hc.analyticOrderAt_eq_zero.mpr (by
    dsimp [C]; rw [hr]; norm_num)
  have he : D = C * P ^ 4 := by ext w; simp [D, E, C, P, Pi.mul_apply, Pi.pow_apply, mul_assoc]
  rw [he, analyticOrderAt_mul hc (hp.pow 4), hco, analyticOrderAt_pow hp, hporder] <;> simp

/-- The reciprocal base coordinate at infinity uses the same vertex argument. -/
theorem vertex_inv {z : ℂ} (hz : z ≠ 0) (hA : A z ≠ 0) :
    vertex z⁻¹ = vertex z := by
  have hAp : z ^ 8 * A z⁻¹ = A z := by
    unfold A
    simp only [inv_pow]
    field_simp [hz] <;> ring
  have hDp : z ^ 24 * D z⁻¹ = D z := by
    unfold D E
    simp only [inv_pow]
    field_simp [hz] <;> ring
  have hArec : A z⁻¹ ≠ 0 := by
    intro hh
    exact hA (by simpa [hh] using hAp.symm)
  have hc : z ^ 24 * A z⁻¹ ^ 3 = A z ^ 3 := by
    rw [← hAp, mul_pow, ← pow_mul] <;> norm_num
  unfold vertex
  apply (div_eq_div_iff (pow_ne_zero _ hArec) (pow_ne_zero _ hA)).mpr
  rw [← hc, ← hDp]
  ring

/-- This derivative gives the critical locus away from the poles. -/
theorem face_hasDerivAt {z : ℂ} (hz : z ≠ 0) (hr : z ^ 4 ≠ 1) :
    HasDerivAt face (A z ^ 2 * B z / (27 * z ^ 5 * (z ^ 4 - 1) ^ 5)) z := by
  have hd := ((hasDerivAt_id z).pow 4).mul (E_derivative z)
  convert ((A_derivative z).pow 3).div hd (D_ne hz hr) using 1 <;>
    first | rfl | skip
  simp only [Pi.mul_apply, Pi.pow_apply, id_eq, D, E, Ep, Ap, A, B]
  norm_num
  field_simp [hz, sub_ne_zero.mpr hr] <;> ring

end Bolza.ThinPartOctahedralRamification

#print axioms Bolza.ThinPartOctahedralRamification.vertex_eq_argument
#print axioms Bolza.ThinPartOctahedralRamification.edge_eq_one_sub_face
#print axioms Bolza.ThinPartOctahedralRamification.face_order
#print axioms Bolza.ThinPartOctahedralRamification.edge_order
#print axioms Bolza.ThinPartOctahedralRamification.vertex_order_zero
#print axioms Bolza.ThinPartOctahedralRamification.vertex_order_root
#print axioms Bolza.ThinPartOctahedralRamification.vertex_inv
#print axioms Bolza.ThinPartOctahedralRamification.face_hasDerivAt
