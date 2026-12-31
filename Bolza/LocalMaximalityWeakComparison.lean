/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.Coercive
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
@[expose] public section
noncomputable section
namespace Bolza.LocalMaximalityWeakComparison
open MeasureTheory
open scoped InnerProductSpace
variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [CompleteSpace V]
theorem comparison (vol : Measure X) (e : V →ₗ[ℝ] (X → ℝ)) (Q : CoerciveForm V)
    (hnegative : ∀ u : V,∃ n : V,
      (∀ᵐ x ∂vol,e n x=min (e u x) 0) ∧ Q.form u n=Q.form n n)
    (phi h : V) (f g : X → ℝ)
    (hphi : ∀ v : V,Integrable (fun x => f x*e v x) vol ∧
      Q.form phi v=∫ x,f x*e v x ∂vol)
    (hh : ∀ v : V,Integrable (fun x => g x*e v x) vol ∧
      Q.form h v=∫ x,g x*e v x ∂vol)
    (hgf : ∀ᵐ x ∂vol,g x≤f x) : ∀ᵐ x ∂vol,e h x≤e phi x := by
  obtain ⟨n,hn,hQn⟩ := hnegative (phi-h)
  have hs : Q.form (phi-h) n=Q.form phi n-Q.form h n :=
    congrArg (fun l : V →L[ℝ] ℝ => l n) (map_sub Q.form phi h)
  have hIntegral : Q.form (phi-h) n=∫ x,(f x-g x)*e n x ∂vol := by
    rw [hs,(hphi n).2,(hh n).2,← integral_sub (hphi n).1 (hh n).1]
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  have hle : Q.form (phi-h) n≤0 := by
    rw [hIntegral]
    apply integral_nonpos_of_ae
    filter_upwards [hgf,hn] with x hx hn'
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx)
      (hn'.trans_le (min_le_right _ _))
  have hnn : Q.form n n≤0 := by rw [← hQn];exact hle
  have hn0 : n=0 := by
    by_contra hne
    have hp : 0<Q.form n n :=
      lt_of_lt_of_le (mul_pos (mul_pos Q.c_pos (norm_pos_iff.mpr hne)) (norm_pos_iff.mpr hne)) (Q.coercive n)
    exact (not_lt_of_ge hnn) hp
  have he0 (x : X) : e n x=0 := by rw [hn0,map_zero];rfl
  filter_upwards [hn] with x hx
  rw [he0 x] at hx
  have hsub : e (phi-h) x=e phi x-e h x := congrFun (map_sub e phi h) x
  rw [hsub] at hx
  have hm := min_le_left (e phi x-e h x) 0
  rw [← hx] at hm
  linarith
end Bolza.LocalMaximalityWeakComparison
run_cmd do
  let i ← Lean.getConstInfo ``Bolza.LocalMaximalityWeakComparison.comparison
  if i.type.hasSorry then Lean.throwError "recovery in type"
  if let some e := i.value? then
    if e.hasSorry then Lean.throwError "recovery in body"
