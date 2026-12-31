/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import TauCeti.Geometry.Manifold.Riemannian.Covering.CartanHadamard
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Metric.Basic

open Bundle CovariantDerivative Function InnerProductSpace Manifold Set
open TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace

namespace Bolza.PaperSkeleton.ConstantCurvatureIsometry

noncomputable section

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M] [SimplyConnectedSpace M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
    {N : Type*} [EMetricSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N => TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N => TangentSpace J y)]
    [IsRiemannianManifold J N] [CompleteSpace N] [SimplyConnectedSpace N]
    {k : ℝ}
    (hM : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) k)
    (hN : (leviCivitaConnection J N).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection J) k)
    {p : M} {q : N} (A : TangentSpace I p ≃ₗᵢ[ℝ] TangentSpace J q)

local notation "TP" => 𝓘(ℝ, TangentSpace I p)
local notation "TQ" => 𝓘(ℝ, TangentSpace J q)

include hM hN in
/-- A tangent isometry identifies the two exponential pullback metrics at equal curvature. -/
theorem exponential_inner (v w z : TangentSpace I p) :
    inner ℝ (mfderiv TQ J (riemannianExp J N q) (A v) (A w))
      (mfderiv TQ J (riemannianExp J N q) (A v) (A z)) =
    inner ℝ (mfderiv TP I (riemannianExp I M p) v w)
      (mfderiv TP I (riemannianExp I M p) v z) := by
  have hv : v ∈ expDomain I M p := by rw [expDomain_eq_univ_of_completeSpace]; trivial
  have hAv : A v ∈ expDomain J N q := by rw [expDomain_eq_univ_of_completeSpace]; trivial
  have hproj (a : TangentSpace I p) :
      (ℝ ∙ A v).starProjection (A a) = A ((ℝ ∙ v).starProjection a) := by
    simp only [Submodule.starProjection_singleton, RCLike.ofReal_real_eq_id, id_eq,
      A.inner_map_map, A.norm_map, A.map_smul]
  rw [inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt hAv (fun t _ => hN _) (A w) (A z),
    inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt hv (fun t _ => hM _) w z]
  simp only [hproj, ← A.map_sub, A.inner_map_map, A.norm_map]

/-- Cartan–Hadamard charts give a global isometry extending the tangent isometry. -/
def ofTangentIsometry (hk : k ≤ 0) : TauCeti.RiemannianIsometry I J M N := by
  let e := cartanHadamardDiffeomorph (I := I) (fun x u w h => ((hM x u w h).le.trans hk)) p
  let f := cartanHadamardDiffeomorph (I := J) (fun x u w h => ((hN x u w h).le.trans hk)) q
  let L : TangentSpace I p ≃ₘ^∞⟮TP, TQ⟯ TangentSpace J q :=
    { toEquiv := A.toEquiv
      contMDiff_toFun := A.toContinuousLinearMap.contDiff.contMDiff
      contMDiff_invFun := A.symm.toContinuousLinearMap.contDiff.contMDiff }
  let G := (e.symm.trans L).trans f
  refine { toDiffeomorph := G, inner_mfderiv' := ?_ }
  intro x a b
  obtain ⟨v, rfl⟩ := e.surjective x
  let a₀ := mfderiv I TP e.symm (e v) a
  let b₀ := mfderiv I TP e.symm (e v) b
  have hcomp : (G : M → N) ∘ e = (f : TangentSpace J q → N) ∘ L := by
    funext u
    change f (L (e.symm (e u))) = f (L u)
    rw [e.symm_apply_apply]
  have hL (t : TangentSpace I p) : mfderiv TP TQ L v t = A t := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (A.toContinuousLinearMap : TangentSpace I p → TangentSpace J q) v t = A t
    rw [ContinuousLinearMap.fderiv] <;> rfl
  have hG (t : TangentSpace I p) :
      mfderiv I J G (e v) (mfderiv TP I e v t) = mfderiv TQ J f (A v) (A t) := by
    have h := mfderiv_comp_apply v (G.mdifferentiable (by simp) (e v))
      (e.mdifferentiable (by simp) v) t
    rw [hcomp] at h
    have h' := mfderiv_comp_apply v (f.mdifferentiable (by simp) (L v))
      (L.mdifferentiable (by simp) v) t
    exact h.symm.trans (h'.trans (congrArg (mfderiv TQ J f (A v)) (hL t)))
  change inner ℝ (mfderiv I J G (e v) a) (mfderiv I J G (e v) b) = inner ℝ a b
  have hinv (t : TangentSpace I (e v)) :
      mfderiv TP I e v (mfderiv I TP e.symm (e v) t) = t :=
    Diffeomorph.mfderiv_apply_mfderiv_symm_apply e (by simp) v t
  have ha := (congrArg (mfderiv I J G (e v)) (hinv a).symm).trans (hG a₀)
  have hb := (congrArg (mfderiv I J G (e v)) (hinv b).symm).trans (hG b₀)
  have hy : G (e v) = f (A v) := congrFun hcomp v
  calc
    _ = @inner ℝ (TangentSpace J (f (A v))) _ (mfderiv I J G (e v) a)
          (mfderiv I J G (e v) b) :=
      congrArg (fun y : N => @inner ℝ (TangentSpace J y) _ (mfderiv I J G (e v) a)
        (mfderiv I J G (e v) b)) hy
    _ = inner ℝ (mfderiv TQ J f (A v) (A a₀)) (mfderiv TQ J f (A v) (A b₀)) :=
      congrArg₂ (@inner ℝ (TangentSpace J (f (A v))) _) ha hb
    _ = inner ℝ (mfderiv TP I e v a₀) (mfderiv TP I e v b₀) := by
      let pairingEq (s : TangentSpace I p → M) (t : TangentSpace J q → N) : Prop :=
        @inner ℝ (TangentSpace J (t (A v))) _ (mfderiv TQ J t (A v) (A a₀))
          (mfderiv TQ J t (A v) (A b₀)) =
        @inner ℝ (TangentSpace I (s v)) _ (mfderiv TP I s v a₀) (mfderiv TP I s v b₀)
      change pairingEq e f
      have he : (e : TangentSpace I p → M) = riemannianExp I M p :=
        coe_cartanHadamardDiffeomorph _ p
      have hf : (f : TangentSpace J q → N) = riemannianExp J N q :=
        coe_cartanHadamardDiffeomorph _ q
      rw [he, hf]
      exact exponential_inner hM hN A v a₀ b₀
    _ = _ := congrArg₂ (@inner ℝ (TangentSpace I (e v)) _) (hinv a) (hinv b)

end
end Bolza.PaperSkeleton.ConstantCurvatureIsometry

#print axioms Bolza.PaperSkeleton.ConstantCurvatureIsometry.exponential_inner
#print axioms Bolza.PaperSkeleton.ConstantCurvatureIsometry.ofTangentIsometry
