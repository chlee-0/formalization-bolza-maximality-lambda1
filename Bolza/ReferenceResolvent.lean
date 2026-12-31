/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.Perturbation
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.ReferenceResolvent
open scoped InnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable (F0 F : CoerciveForm V)
local notation "S" => F0.inverse
local notation "R" => F.inverse
local notation "P" => F.operator-F0.operator
local notation "B" => F.form-F0.form

theorem difference_inner (v w : V) : inner ℝ (P v) w=B v w := by
  simp only [IsSubApply.sub_apply,inner_sub_left,CoerciveForm.operator_inner]

theorem inverse_symmetric (hs : ∀ v w,F0.form v w=F0.form w v) (v w : V) :
    inner ℝ v (S w)=inner ℝ (S v) w := by
  calc
    _ = F0.form (S v) (S w) := by rw [← F0.operator_inner,F0.operator_inverse]
    _ = F0.form (S w) (S v) := hs _ _
    _ = inner ℝ (S v) w := by rw [← F0.operator_inner,F0.operator_inverse,real_inner_comm]

theorem left_identity (v : V) : R v=S v-S (P (R v)) := by
  have h : F0.operator (R v)=v-P (R v) := by
    simp only [IsSubApply.sub_apply,F.operator_inverse]
    abel
  have h' := congrArg F0.inverse h
  simpa only [F0.inverse_operator,map_sub] using h'

theorem right_identity (v : V) : R v=S v-R (P (S v)) := by
  have h : F.operator (S v)=v+P (S v) := by
    simp only [IsSubApply.sub_apply,F0.operator_inverse]
    abel
  have h' := congrArg F.inverse h
  rw [F.inverse_operator,map_add] at h'
  exact eq_sub_of_add_eq (by simpa only [add_comm] using h'.symm)

/-- Ordered reference-inverse identity; no commutation or identity reference is assumed. -/
theorem second_order_apply (v : V) :
    R v=S v-S (P (S v))+S (P (R (P (S v)))) := by
  calc
    _ = S v-S (P (R v)) := left_identity F0 F v
    _ = S v-S (P (S v-R (P (S v)))) := by rw [right_identity F0 F v]
    _ = _ := by rw [map_sub,map_sub]; abel

theorem second_order_operator :
    R=S-(S).comp ((P).comp S)+(S).comp ((P).comp ((R).comp ((P).comp S))) := by
  ext v
  exact second_order_apply F0 F v

theorem resolvent_pairing
    (hs0 : ∀ v w,F0.form v w=F0.form w v)
    (hs : ∀ v w,F.form v w=F.form w v) (x y : V) :
    inner ℝ x (R y)=inner ℝ x (S y)-B (S y) (S x)+
      inner ℝ (P (S x)) (R (P (S y))) := by
  have hP (u v : V) : inner ℝ u (P v)=inner ℝ (P u) v := by
    calc
      _ = inner ℝ (P v) u := real_inner_comm _ _
      _ = B v u := difference_inner F0 F v u
      _ = B u v := by simp only [IsSubApply.sub_apply]; rw [hs v u,hs0 v u]
      _ = _ := (difference_inner F0 F u v).symm
  have hm : inner ℝ x (S (P (S y)))=B (S y) (S x) := by
    calc
      _ = inner ℝ (S x) (P (S y)) := inverse_symmetric F0 hs0 x _
      _ = inner ℝ (P (S y)) (S x) := real_inner_comm _ _
      _ = _ := difference_inner F0 F _ _
  have hr : inner ℝ x (S (P (R (P (S y)))))=inner ℝ (P (S x)) (R (P (S y))) := by
    rw [inverse_symmetric F0 hs0 x,hP]
  rw [second_order_apply F0 F y,inner_add_right,inner_sub_right,hm,hr]

theorem representative_norm (v : V) : ‖P v‖=‖B v‖ := by
  have he : P=Bolza.representative B := by
    ext u
    apply ext_inner_right ℝ
    intro w
    rw [difference_inner,Bolza.representative_inner]
  rw [he,Bolza.norm_representative]

/-- The remainder uses GRAPH-dual loads evaluated at the actual baseline weak solutions. -/
theorem pairing_error_dual (x y : V) :
    |inner ℝ (P (S x)) (R (P (S y)))| ≤ ‖B (S x)‖*‖B (S y)‖/F.c := by
  calc
    _ ≤ ‖P (S x)‖*‖R (P (S y))‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖P (S x)‖*(‖P (S y)‖/F.c) :=
      mul_le_mul_of_nonneg_left (F.norm_inverse_apply_le _) (norm_nonneg _)
    _ = _ := by rw [representative_norm,representative_norm]; ring
end Bolza.ReferenceResolvent
run_cmd do
  for n in [``Bolza.ReferenceResolvent.difference_inner,
      ``Bolza.ReferenceResolvent.inverse_symmetric,
      ``Bolza.ReferenceResolvent.left_identity,
      ``Bolza.ReferenceResolvent.right_identity,
      ``Bolza.ReferenceResolvent.second_order_apply,
      ``Bolza.ReferenceResolvent.second_order_operator,
      ``Bolza.ReferenceResolvent.resolvent_pairing,
      ``Bolza.ReferenceResolvent.representative_norm,
      ``Bolza.ReferenceResolvent.pairing_error_dual] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    match i with
    | .thmInfo t => if t.value.hasSorry then Lean.throwError m!"{n}: recovery in proof"
    | _ => Lean.throwError "expected theorem"
