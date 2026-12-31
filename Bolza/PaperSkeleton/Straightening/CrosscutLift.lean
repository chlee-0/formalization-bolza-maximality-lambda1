/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Straightening.Simplicity
public import Mathlib.Topology.Instances.AddCircle.Defs

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.Straightening.CrosscutLift

open Set Model ClosedGeodesics ClosedGeodesicsAxis ClosedGeodesicsLoops
open Carriers AxisTranslations Simplicity
open scoped Topology UpperHalfPlane

local instance periodOnePositive : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {X : Surface} {x y : X.carrier} {g : X.group}

/-- The period of a based loop defines an actual continuous circle map. -/
private def circleMap (p : Path x x) : C(AddCircle (1 : ℝ), X.carrier) := by
  let f : ℝ → X.carrier := p ∘ Set.projIcc 0 1 zero_le_one
  have hf : Continuous f := p.continuous.comp continuous_projIcc
  have h₀ : f 0 = x := by
    change p (Set.projIcc 0 1 zero_le_one 0) = x
    rw [show Set.projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : unitInterval) from
      Set.projIcc_of_mem zero_le_one (by simp)]
    exact p.source
  have h₁ : f 1 = x := by
    change p (Set.projIcc 0 1 zero_le_one 1) = x
    rw [show Set.projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : unitInterval) from
      Set.projIcc_of_mem zero_le_one (by simp)]
    exact p.target
  exact ⟨AddCircle.liftIco 1 0 f, AddCircle.liftIco_zero_continuous (h₀.trans h₁.symm)
    hf.continuousOn⟩

private theorem circleMap_period (p : Path x x) (t : ℝ) :
    circleMap p (↑(t + 1) : AddCircle (1 : ℝ)) = circleMap p (↑t) := by
  rw [AddCircle.coe_add_period]

private theorem circleMap_eq (p : Path x x) (t : unitInterval) :
    circleMap p (↑(t : ℝ) : AddCircle (1 : ℝ)) = p t := by
  by_cases ht : (t : ℝ) < 1
  · change AddCircle.liftIco (1 : ℝ) 0 (p ∘ Set.projIcc 0 1 zero_le_one) ↑(t : ℝ) = p t
    rw [AddCircle.liftIco_zero_coe_apply ⟨t.property.1, ht⟩]
    exact congrArg p (Set.projIcc_of_mem zero_le_one t.property)
  · have h : t = 1 := Subtype.ext (le_antisymm t.property.2 (le_of_not_gt ht))
    subst t
    have he := circleMap_period p 0
    have he' : circleMap p (↑(1 : ℝ) : AddCircle (1 : ℝ)) =
        circleMap p (↑(0 : ℝ) : AddCircle (1 : ℝ)) := by
      simpa only [zero_add] using he
    rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, he']
    change AddCircle.liftIco (1 : ℝ) 0 (p ∘ Set.projIcc 0 1 zero_le_one) ↑(0 : ℝ) = p 1
    rw [AddCircle.liftIco_zero_coe_apply (by simp : (0 : ℝ) ∈ Ico 0 1)]
    change p (Set.projIcc (0 : ℝ) 1 zero_le_one 0) = p 1
    rw [show Set.projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : unitInterval) from
      Set.projIcc_of_mem zero_le_one (by simp), p.source, p.target]

/-- A lifted period with deck element `g) extends equivariantly to the real line. -/
theorem exists_equivariant_lift (p : Path x x) (hp : Represents X g p) :
    ∃ G : C(ℝ, ℍ), (∀ t : unitInterval, X.projection (G (t : ℝ)) = p t) ∧
      ∀ t : ℝ, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t) := by
  obtain ⟨P, hP, hend⟩ := hp
  let F : C(ℝ, X.carrier) := ⟨fun t => circleMap p (↑t),
    (circleMap p).continuous.comp (AddCircle.continuous_mk' 1)⟩
  have hF (t : unitInterval) : F (t : ℝ) = p t := circleMap_eq p t
  obtain ⟨G, ⟨hG₀, hG⟩, _⟩ :=
    (projection_covering X).existsUnique_continuousMap_lifts F 0 (P 0)
      ((congrFun hP 0).trans (hF 0).symm)
  have hproj (t : ℝ) : X.projection (G t) = F t := congrFun hG t
  have hagree : (fun t : unitInterval => G (t : ℝ)) = P :=
    (projection_covering X).eq_of_comp_eq
      (G.continuous.comp continuous_subtypeVal) P.continuous
      (funext fun t => (hproj (t : ℝ)).trans ((hF t).trans (congrFun hP t).symm))
      0 hG₀
  refine ⟨G, fun t => (hproj (t : ℝ)).trans (hF t), congrFun ?_⟩
  refine (projection_covering X).eq_of_comp_eq
    (G.continuous.comp (continuous_id.add continuous_const))
    ((g : ℍ ≃ᵢ ℍ).continuous.comp G.continuous) ?_ 0 ?_
  · funext t
    exact (hproj (t + 1)).trans ((circleMap_period p t).trans
      ((hproj t).symm.trans (projection_invariant X g (G t)).symm))
  · change G (0 + 1) = (g : ℍ ≃ᵢ ℍ) (G 0)
    rw [zero_add, hG₀]
    exact (congrFun hagree 1).trans hend

/-- The integral deck powers give the successive copies of the lifted period. -/
theorem lift_add_int (G : ℝ → ℍ)
    (hG : ∀ t : ℝ, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t)) (t : ℝ) (n : ℤ) :
    G (t + (n : ℝ)) = ((g ^ n : X.group) : ℍ ≃ᵢ ℍ) (G t) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
      rw [Int.cast_add, Int.cast_one, ← add_assoc, hG, ih, zpow_add_one,
        ← ((Commute.refl g).zpow_right n).eq]
      rfl
  | pred n ih =>
      rw [Int.cast_sub, Int.cast_one, ← add_sub_assoc, zpow_sub_one]
      apply (g : ℍ ≃ᵢ ℍ).injective
      rw [← hG, sub_add_cancel, ih]
      change ((g ^ (-(n : ℤ)) : X.group) : ℍ ≃ᵢ ℍ) (G t) =
        ((g * (g ^ (-(n : ℤ)) * g⁻¹) : X.group) : ℍ ≃ᵢ ℍ) (G t)
      rw [← mul_assoc, ((Commute.refl g).zpow_right (-(n : ℤ))).eq,
        mul_assoc, mul_inv_cancel, mul_one]

/-- The representing element of an essential loop is nonidentity. -/
theorem nonidentity_of_represents (p : Path x x)
    (hp : ¬ p.Homotopic (Path.refl x)) (hrep : Represents X g p) : g ≠ 1 := by
  obtain ⟨G, hG, he⟩ := hrep
  intro h
  have hcl : G 1 = G 0 := by simpa only [h, OneMemClass.coe_one, IsometryEquiv.coe_one,
    id_eq] using he
  let L : Path (G 0) (G 0) := ⟨G, rfl, hcl⟩
  have hx : x = X.projection (G 0) := p.source.symm.trans (congrFun hG 0).symm
  have hh := ((SimplyConnectedSpace.paths_homotopic L (Path.refl (G 0))).map
    (⟨X.projection, projection_continuous X⟩ : C(ℍ, X.carrier))).pathCast hx hx
  have he : ((L.map (projection_continuous X)).cast hx hx) = p := by
    ext t
    exact congrFun hG t
  have hr : (((Path.refl (G 0)).map (projection_continuous X)).cast hx hx) = Path.refl x := by
    ext t
    exact hx.symm
  rw [he, hr] at hh
  exact hp hh

/-- An essential loop has some representative in the actual deck group. -/
theorem exists_nonidentity_represents (p : Path x x)
    (hp : ¬ p.Homotopic (Path.refl x)) :
    ∃ g : X.group, g ≠ 1 ∧ Represents X g p := by
  obtain ⟨z, hz⟩ := projection_surjective X x
  let cov := projection_covering X
  let G := cov.liftPath p.toContinuousMap z (p.source.trans hz.symm)
  have hG : X.projection ∘ G = p :=
    ((cov.eq_liftPath_iff' (p.source.trans hz.symm)).mp (show G = _ from rfl)).1
  obtain ⟨g, hg⟩ := (projection_eq_iff_deck X (G 0) (G 1)).mp
    ((congrFun hG 0).trans (p.source.trans (p.target.symm.trans (congrFun hG 1).symm)))
  have hrep : Represents X g p := ⟨G, hG, hg.symm⟩
  exact ⟨g, nonidentity_of_represents p hp hrep, hrep⟩

private theorem reduce_lift (G : ℝ → ℍ)
    (hG : ∀ t : ℝ, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t)) (t : ℝ) :
    ∃ (u : unitInterval) (n : ℤ), (u : ℝ) < 1 ∧ t = (u : ℝ) + (n : ℝ) ∧
      G t = ((g ^ n : X.group) : ℍ ≃ᵢ ℍ) (G (u : ℝ)) := by
  obtain ⟨r, n, hr, ht⟩ := reduce_period 0 t
  rw [zero_add] at hr
  refine ⟨⟨r, hr.1, hr.2.le⟩, n, hr.2, ht, ?_⟩
  change G t = ((g ^ n : X.group) : ℍ ≃ᵢ ℍ) (G r)
  rw [ht]
  exact lift_add_int G hG r n

/-- Deck translates of an embedded lifted loop can meet only when the
translating element is an integral power of the endpoint motion. -/
theorem deck_eq_zpow_of_lift_eq (p : Path x x)
    (hp : InjOn p {t : unitInterval | (t : ℝ) < 1}) (G : ℝ → ℍ)
    (hproj : ∀ t : unitInterval, X.projection (G (t : ℝ)) = p t)
    (hG : ∀ t : ℝ, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t))
    (k : X.group) {s t : ℝ} (he : (k : ℍ ≃ᵢ ℍ) (G s) = G t) :
    ∃ n : ℤ, k = g ^ n := by
  obtain ⟨u, m, hu, _, hs⟩ := reduce_lift G hG s
  obtain ⟨v, n, hv, _, ht⟩ := reduce_lift G hG t
  rw [hs, ht] at he
  have h := congrArg X.projection he
  rw [projection_invariant, projection_invariant, projection_invariant, hproj, hproj] at h
  have huv : u = v := hp hu hv h
  subst v
  have hpow : k * g ^ m = g ^ n := deck_eval_injective X (G (u : ℝ)) he
  refine ⟨n - m, ?_⟩
  rw [zpow_sub, ← hpow, mul_inv_cancel_right]

/-- The real-line lift of an embedded essential loop is injective. -/
theorem injective_equivariant_lift (p : Path x x)
    (hp : InjOn p {t : unitInterval | (t : ℝ) < 1}) (hg : g ≠ 1) (G : ℝ → ℍ)
    (hproj : ∀ t : unitInterval, X.projection (G (t : ℝ)) = p t)
    (hG : ∀ t : ℝ, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t)) :
    Function.Injective G := by
  intro s t he
  obtain ⟨u, m, hu, hsu, hs⟩ := reduce_lift G hG s
  obtain ⟨v, n, hv, htv, ht⟩ := reduce_lift G hG t
  rw [hs, ht] at he
  have h := congrArg X.projection he
  rw [projection_invariant, projection_invariant, hproj, hproj] at h
  have huv := hp hu hv h
  subst v
  have hpow : g ^ m = g ^ n := deck_eval_injective X (G (u : ℝ)) he
  obtain ⟨a⟩ := axisData_nonempty X g hg
  have heq := congrArg (fun k : X.group => (k : ℍ ≃ᵢ ℍ) (axisLift a 0)) hpow
  rw [← axisLift_add_int a 0 m, ← axisLift_add_int a 0 n, zero_add, zero_add] at heq
  rw [hsu, htv, axisLift_injective a heq]

/-- Equivariant lifts of two loops with disjoint images remain disjoint. -/
theorem disjoint_lifts (p : Path x x) (q : Path y y) (hd : Disjoint (range p) (range q))
    {h : X.group} (G K : ℝ → ℍ)
    (hprojG : ∀ t : unitInterval, X.projection (G (t : ℝ)) = p t)
    (hprojK : ∀ t : unitInterval, X.projection (K (t : ℝ)) = q t)
    (hG : ∀ t : ℝ, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t))
    (hK : ∀ t : ℝ, K (t + 1) = (h : ℍ ≃ᵢ ℍ) (K t)) (k : X.group) :
    Disjoint (range G) ((k : ℍ ≃ᵢ ℍ) '' range K) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨s, rfl⟩ ⟨_, ⟨t, rfl⟩, he⟩
  obtain ⟨u, _, _, _, hs⟩ := reduce_lift G hG s
  obtain ⟨v, _, _, _, ht⟩ := reduce_lift K hK t
  have he' := congrArg X.projection he
  rw [hs, ht, projection_invariant, projection_invariant, projection_invariant,
    hprojG, hprojK] at he'
  exact Set.disjoint_left.mp hd (mem_range_self u) ⟨v, he'⟩

end Bolza.PaperSkeleton.Straightening.CrosscutLift
