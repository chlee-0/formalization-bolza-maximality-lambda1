/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.Tactic.SplitIfs

/-!
# Essential loops crossing between two cuffs

Suppose two closed pieces meet in a finite disjoint union of closed cuffs.
A path in the first piece from one cuff to another, followed by a return
path in the second, forms an essential loop. The proof permits arbitrary
additional contacts with the cuffs, including subarcs along a cuff.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.PaperSkeleton.BolzaFN

open Set

variable {X : Type*} [TopologicalSpace X] {x y : X}

/-- A lift of a null-homotopic based loop closes. -/
private theorem closes_of_null {E : Type*} [TopologicalSpace E]
    {π : E → X} (cov : IsCoveringMap π) (γ : Path x x)
    (G : C(unitInterval, E)) (hG : π ∘ G = γ)
    (hn : γ.Homotopic (Path.refl x)) : G 1 = G 0 := by
  have h₀ : γ.toContinuousMap 0 = π (G 0) := (congrFun hG 0).symm
  have hx : x = π (G 0) := γ.source.symm.trans h₀
  have hl : G = cov.liftPath γ.toContinuousMap (G 0) h₀ :=
    (cov.eq_liftPath_iff' h₀).mpr ⟨hG, rfl⟩
  have he := cov.liftPath_apply_one_eq_of_homotopicRel hn (G 0) h₀ hx
  have hr : ContinuousMap.const unitInterval (G 0) =
      cov.liftPath (Path.refl x).toContinuousMap (G 0) hx :=
    (cov.eq_liftPath_iff' hx).mpr ⟨funext (fun _ => hx.symm), rfl⟩
  rw [← hl, ← hr] at he
  exact he

/-- The circle image of the first path lifts to the constant 1. The return
path lifts from 1 to 0, so the lift of the whole image fails to close. -/
theorem essential_of_circle (p : Path x y) (q : Path y x)
    (f : C(X, AddCircle (1 : ℝ))) (u : C(X, ℝ))
    (hp : ∀ t, f (p t) = 0)
    (hq : ∀ t, f (q t) = (u (q t) : AddCircle (1 : ℝ)))
    (hx : u x = 0) (hy : u y = 1) :
    ¬ (p.trans q).Homotopic (Path.refl x) := by
  let Q : Path (1 : ℝ) 0 :=
    ⟨u.comp q.toContinuousMap, (congrArg u q.source).trans hy,
      (congrArg u q.target).trans hx⟩
  let G := (Path.refl (1 : ℝ)).trans Q
  have hG : ((↑) : ℝ → AddCircle (1 : ℝ)) ∘ G.toContinuousMap =
      (p.trans q).map f.continuous := by
    funext t
    change ((G t : ℝ) : AddCircle (1 : ℝ)) = f ((p.trans q) t)
    dsimp only [G]
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact (AddCircle.coe_period (1 : ℝ)).trans (hp _).symm
    · exact (hq _).symm
  intro hn
  have he := closes_of_null (AddCircle.isCoveringMap_coe (1 : ℝ))
    ((p.trans q).map f.continuous) G.toContinuousMap hG (hn.map f)
  exact zero_ne_one (G.target.symm.trans (he.trans G.source))

/-- A function with integral values on the overlap descends modulo one
on the second piece and extends by zero across the first piece. -/
theorem exists_circle_of_closed_cover (A B : Set X) (hA : IsClosed A) (hB : IsClosed B)
    (hcover : A ∪ B = univ) (u : C(X, ℝ))
    (hint : ∀ z ∈ A ∩ B, ∃ k : ℤ, (k : ℝ) = u z) :
    ∃ f : C(X, AddCircle (1 : ℝ)), (∀ z ∈ A, f z = 0) ∧
      ∀ z ∈ B, f z = (u z : AddCircle (1 : ℝ)) := by
  classical
  let v : X → AddCircle (1 : ℝ) := fun z => (u z : AddCircle (1 : ℝ))
  let f : X → AddCircle (1 : ℝ) := fun z => if z ∈ A then 0 else v z
  have hfA : EqOn f (fun _ => 0) A := by
    intro z hz
    exact if_pos hz
  have hfB : EqOn f v B := by
    intro z hz
    by_cases ha : z ∈ A
    · obtain ⟨k, hk⟩ := hint z ⟨ha, hz⟩
      have hv : v z = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
        ⟨k, by rw [zsmul_eq_mul, mul_one, hk]⟩
      exact (hfA ha).trans hv.symm
    · exact if_neg ha
  have hv : Continuous v := (AddCircle.continuous_mk' (1 : ℝ)).comp u.continuous
  have hcA : ContinuousOn f A := continuousOn_const.congr hfA
  have hcB : ContinuousOn f B := hv.continuousOn.congr hfB
  have hc := hcA.union_of_isClosed hcB hA hB
  rw [hcover, continuousOn_univ] at hc
  exact ⟨⟨f, hc⟩, fun _ hz => hfA hz, fun _ hz => hfB hz⟩

/-- A real separator of the endpoints detects essentiality when it takes
integral values on the entire overlap of the closed pieces. -/
theorem essential_of_closed_cover (p : Path x y) (q : Path y x)
    (A B : Set X) (hA : IsClosed A) (hB : IsClosed B) (hcover : A ∪ B = univ)
    (hp : range p ⊆ A) (hq : range q ⊆ B)
    (u : C(X, ℝ)) (hint : ∀ z ∈ A ∩ B, ∃ k : ℤ, (k : ℝ) = u z)
    (hx : u x = 0) (hy : u y = 1) :
    ¬ (p.trans q).Homotopic (Path.refl x) := by
  obtain ⟨f, hfA, hfB⟩ := exists_circle_of_closed_cover A B hA hB hcover u hint
  exact essential_of_circle p q f u (fun t => hfA _ (hp ⟨t, rfl⟩))
    (fun t => hfB _ (hq ⟨t, rfl⟩)) hx hy

/-- The closed-cover criterion for distinct cuffs. Urysohn's lemma separates
the target cuff from all remaining cuffs by a single real function. -/
theorem essential_of_distinct_cuffs [NormalSpace X] {ι : Type*} [Finite ι]
    (p : Path x y) (q : Path y x) (A B : Set X)
    (hA : IsClosed A) (hB : IsClosed B) (hcover : A ∪ B = univ)
    (hp : range p ⊆ A) (hq : range q ⊆ B)
    (C : ι → Set X) (hc : ∀ i, IsClosed (C i))
    (hd : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hcut : A ∩ B ⊆ ⋃ i, C i) {i j : ι} (hij : i ≠ j)
    (hx : x ∈ C i) (hy : y ∈ C j) :
    ¬ (p.trans q).Homotopic (Path.refl x) := by
  let D := ⋃ k : {k // k ≠ j}, C k.val
  have hD : IsClosed D := isClosed_iUnion_of_finite (fun k : {k // k ≠ j} => hc k.val)
  have hdj : Disjoint D (C j) := by
    apply disjoint_left.mpr
    intro z hz hj
    obtain ⟨k, hk⟩ := mem_iUnion.mp hz
    exact disjoint_left.mp (hd k.property) hk hj
  obtain ⟨u, hu₀, hu₁, _⟩ := exists_continuous_zero_one_of_isClosed hD (hc j) hdj
  have hzero (k : ι) (hk : k ≠ j) {z : X} (hz : z ∈ C k) : u z = 0 :=
    hu₀ (mem_iUnion.mpr ⟨⟨k, hk⟩, hz⟩)
  refine essential_of_closed_cover p q A B hA hB hcover hp hq u ?_
    (hzero i hij hx) (hu₁ hy)
  intro z hz
  obtain ⟨k, hk⟩ := mem_iUnion.mp (hcut hz)
  by_cases he : k = j
  · subst k
    have hu : u z = 1 := hu₁ hk
    exact ⟨1, by rw [Int.cast_one, hu]⟩
  · exact ⟨0, by rw [Int.cast_zero, hzero k he hk]⟩

end Bolza.PaperSkeleton.BolzaFN
