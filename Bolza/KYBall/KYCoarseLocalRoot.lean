/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYSchwarzianRoot
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! Each nonzero root determines a regular analytic germ over the ordinary
locus of the power chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KYCoarseLocalRoot

open Filter Topology

theorem exists_germ (m : ℕ) (hm : 0 < m) {B : ℂ → ℂ} {w a : ℂ}
    (hB : AnalyticAt ℂ B w) (hBd : deriv B w ≠ 0) (ha : a ≠ 0)
    (hValue : a ^ m = B w) :
    ∃ g : ℂ → ℂ, g w = a ∧ AnalyticAt ℂ g w ∧ deriv g w ≠ 0 ∧
      (fun v => g v ^ m) =ᶠ[𝓝 w] B := by
  let P : ℂ → ℂ := fun v => v ^ m
  have hP : AnalyticAt ℂ P a := analyticAt_id.pow m
  have hPd : HasDerivAt P ((m : ℂ) * a ^ (m - 1)) a := by
    have hd := (hasDerivAt_id a).pow m
    change HasDerivAt P _ a at hd
    simpa only [id_eq, mul_one] using hd
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hP' : deriv P a ≠ 0 := by
    rw [hPd.deriv]
    exact mul_ne_zero hmC (pow_ne_zero _ ha)
  let R := hP.hasStrictDerivAt.localInverse _ _ _ hP'
  let g := R ∘ B
  have hPA : P a = B w := hValue
  have hR : AnalyticAt ℂ R (B w) := hPA ▸ hP.analyticAt_localInverse hP'
  have hg : AnalyticAt ℂ g w := hR.comp hB
  have hRight : P ∘ g =ᶠ[𝓝 w] B := by
    have hNear : ∀ᶠ v in 𝓝 (P a), P (R v) = v :=
      hP.hasStrictDerivAt.eventually_right_inverse hP'
    rw [hPA] at hNear
    exact hB.continuousAt.eventually hNear
  have ha' : g w = a := by
    change R (B w) = a
    rw [← hPA]
    exact HasStrictFDerivAt.localInverse_apply_image ..
  have hAt : HasDerivAt P (deriv P a) (g w) := by
    rw [ha']
    exact hP.differentiableAt.hasDerivAt
  have hD := (hAt.comp w hg.differentiableAt.hasDerivAt).congr_of_eventuallyEq hRight.symm
  refine ⟨g, ha', hg, ?_, hRight⟩
  intro he
  apply hBd
  rw [hD.deriv, he, mul_zero]

end Bolza.KYBall.KYCoarseLocalRoot

#print axioms Bolza.KYBall.KYCoarseLocalRoot.exists_germ
