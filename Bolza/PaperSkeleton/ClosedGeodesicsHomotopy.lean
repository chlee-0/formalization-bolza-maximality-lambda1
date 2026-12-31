/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.ClosedGeodesicsLoops
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ClosedGeodesicsHomotopy

open Model ClosedGeodesics ClosedGeodesicsLoops Topology Set
open scoped UpperHalfPlane ENNReal
open ThinPartFermi ThinPartFermiQuotient ThinPartUniformizingAction

/-- A homotopy of loops with moving basepoint, expressed on the square with its
two vertical edges identified at each homotopy parameter. -/
def FreeHomotopic (X : Surface) {x y : X.carrier} (p : Path x x) (q : Path y y) : Prop :=
  ContinuousMap.HomotopicWith p.toContinuousMap q.toContinuousMap (fun f => f 1 = f 0)

private theorem lift_square (X : Surface) (H : C(unitInterval × unitInterval, X.carrier))
    (z : ℍ) (hz : X.projection z = H (0, 0)) :
    ∃ K : C(unitInterval × unitInterval, ℍ), K (0, 0) = z ∧ X.projection ∘ K = H := by
  let clamp := Set.projIcc (0 : ℝ) 1 zero_le_one
  let extend : C(ℝ × ℝ, X.carrier) :=
    ⟨fun w => H (clamp w.1, clamp w.2),
      H.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk
        (continuous_projIcc.comp continuous_snd))⟩
  have hcl (t : unitInterval) : clamp (t : ℝ) = t := by
    exact Set.projIcc_of_mem zero_le_one t.property
  have he (s t : unitInterval) : extend (s, t) = H (s, t) := by
    change H (clamp (s : ℝ), clamp (t : ℝ)) = H (s, t)
    rw [hcl, hcl]
  obtain ⟨K, ⟨h0, hK⟩, _⟩ := (projection_covering X).existsUnique_continuousMap_lifts
    extend (0, 0) z (hz.trans (he 0 0).symm)
  refine ⟨⟨fun w => K (w.1, w.2), K.continuous.comp
    ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd))⟩, h0, ?_⟩
  funext w
  exact (congrFun hK ((w.1 : ℝ), (w.2 : ℝ))).trans (he w.1 w.2)

/-- The same endpoint motion works throughout any actual free homotopy. -/
theorem represents_of_freeHomotopic (X : Surface) (g : X.group) {x y : X.carrier}
    (p : Path x x) (q : Path y y) (hp : Represents X g p)
    (h : FreeHomotopic X p q) : Represents X g q := by
  obtain ⟨G, hG, hg⟩ := hp
  obtain ⟨H⟩ := h
  obtain ⟨K, h0, hK⟩ := lift_square X H.toHomotopy.toContinuousMap (G 0)
    ((congrFun hG 0).trans (H.apply_zero 0).symm)
  have hproj (s t : unitInterval) : X.projection (K (s, t)) = H (s, t) :=
    congrFun hK (s, t)
  have hedge (s : unitInterval) : H (s, 1) = H (s, 0) := H.prop' s
  have hleft : (fun t : unitInterval => K (0, t)) = G :=
    (projection_covering X).eq_of_comp_eq
      (K.continuous.comp (continuous_const.prodMk continuous_id)) G.continuous
      (funext fun t => (hproj 0 t).trans ((H.apply_zero t).trans (congrFun hG t).symm))
      0 h0
  have hside : (fun s : unitInterval => K (s, 1)) =
      (fun s : unitInterval => (g : ℍ ≃ᵢ ℍ) (K (s, 0))) :=
    (projection_covering X).eq_of_comp_eq
      (K.continuous.comp (continuous_id.prodMk continuous_const))
      ((g : ℍ ≃ᵢ ℍ).continuous.comp
        (K.continuous.comp (continuous_id.prodMk continuous_const)))
      (funext fun s => (hproj s 1).trans
        ((hedge s).trans ((hproj s 0).symm.trans (projection_invariant X g _).symm)))
      0 ((congrFun hleft 1).trans (hg.trans (congrArg (g : ℍ ≃ᵢ ℍ) h0.symm)))
  exact ⟨⟨fun t => K (1, t), K.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    funext (fun t => (hproj 1 t).trans (H.apply_one t)), congrFun hside 1⟩

private theorem normalized_coordinates_period (X : Surface) (g : X.group) (a : AxisData X g)
    (z : ℍ) :
    let q := inverse (translationLength X g) ∘ (nativeSL2 a.matrix).symm
    q ((g : ℍ ≃ᵢ ℍ) z) = q z + (0, 1) := by
  let ell := translationLength X g
  letI : NeZero ell := ⟨ne_of_gt a.positive⟩
  let e := nativeSL2 a.matrix
  have he : e⁻¹ * (g : ℍ ≃ᵢ ℍ) = nativeSL2 (periodMatrix ell) * e⁻¹ := by
    calc
      _ = (e⁻¹ * (g : ℍ ≃ᵢ ℍ) * e) * e⁻¹ := by group
      _ = _ := congrArg (fun k => k * e⁻¹) a.conjugacy
  have hz := congrArg (fun k : ℍ ≃ᵢ ℍ => k z) he
  change e.symm ((g : ℍ ≃ᵢ ℍ) z) = nativeSL2 (periodMatrix ell) (e.symm z) at hz
  change inverse ell (e.symm ((g : ℍ ≃ᵢ ℍ) z)) = inverse ell (e.symm z) + (0, 1)
  rw [hz, periodMatrix_native]
  change inverse ell (shift ell 1 (e.symm z)) = _
  rw [inverse_shift ell (NeZero.ne ell)]
  exact Prod.ext (add_zero _).symm rfl

/-- Lifts with the same deck endpoint motion can be interpolated in normalized
Fermi coordinates. Translation of both endpoints preserves the edge condition. -/
theorem freeHomotopic_of_represents (X : Surface) (g : X.group) (hg : g ≠ 1)
    {x y : X.carrier} (p : Path x x) (q : Path y y)
    (hp : Represents X g p) (hq : Represents X g q) : FreeHomotopic X p q := by
  obtain ⟨a⟩ := axisData_nonempty X g hg
  obtain ⟨G, hG, hG₁⟩ := hp
  obtain ⟨K, hK, hK₁⟩ := hq
  let ell := translationLength X g
  let e := nativeSL2 a.matrix
  let coord : ℍ ≃ₜ Plane := e.toHomeomorph.symm.trans (homeomorph ell a.positive.ne').symm
  have hperiod (z : ℍ) : coord ((g : ℍ ≃ᵢ ℍ) z) = coord z + (0, 1) :=
    normalized_coordinates_period X g a z
  let A : unitInterval × unitInterval → Plane := fun w =>
    (1 - (w.1 : ℝ)) • coord (G w.2) + (w.1 : ℝ) • coord (K w.2)
  have hA : Continuous A := by
    have htime : Continuous (fun w : unitInterval × unitInterval => (w.1 : ℝ)) :=
      continuous_subtypeVal.comp continuous_fst
    exact ((continuous_const.sub htime).smul
      (coord.continuous.comp (G.continuous.comp continuous_snd))).add
        (htime.smul (coord.continuous.comp (K.continuous.comp continuous_snd)))
  have hshift (s : unitInterval) : A (s, 1) = A (s, 0) + (0, 1) := by
    change (1 - (s : ℝ)) • coord (G 1) + (s : ℝ) • coord (K 1) =
      (1 - (s : ℝ)) • coord (G 0) + (s : ℝ) • coord (K 0) + (0, 1)
    rw [hG₁, hK₁, hperiod, hperiod]
    apply Prod.ext <;> simp <;> ring
  refine ⟨{ toFun := fun w => X.projection (coord.symm (A w))
            continuous_toFun := (projection_continuous X).comp (coord.symm.continuous.comp hA)
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro t
    have h0 : A (0, t) = coord (G t) := by simp [A]
    change X.projection (coord.symm (A (0, t))) = p t
    rw [h0, coord.symm_apply_apply]
    exact congrFun hG t
  · intro t
    have h1 : A (1, t) = coord (K t) := by simp [A]
    change X.projection (coord.symm (A (1, t))) = q t
    rw [h1, coord.symm_apply_apply]
    exact congrFun hK t
  · intro s
    change X.projection (coord.symm (A (s, 1))) = X.projection (coord.symm (A (s, 0)))
    have h₁ : coord.symm (A (s, 1)) = (g : ℍ ≃ᵢ ℍ) (coord.symm (A (s, 0))) := by
      apply coord.injective
      rw [coord.apply_symm_apply, hperiod, coord.apply_symm_apply, hshift]
    rw [h₁, projection_invariant]

theorem represents_iff_freeHomotopic (X : Surface) (g : X.group) (hg : g ≠ 1)
    {x y : X.carrier} (p : Path x x) (q : Path y y) (hp : Represents X g p) :
    Represents X g q ↔ FreeHomotopic X p q :=
  ⟨freeHomotopic_of_represents X g hg p q hp, represents_of_freeHomotopic X g p q hp⟩

theorem variation_lower_of_freeHomotopic (X : Surface) (g : X.group) {x y : X.carrier}
    (p : Path x x) (q : Path y y) (hp : Represents X g p)
    (h : FreeHomotopic X p q) :
    ENNReal.ofReal (translationLength X g) ≤ variation X q :=
  variation_lower_of_represents X g q (represents_of_freeHomotopic X g p q hp h)

end Bolza.PaperSkeleton.ClosedGeodesicsHomotopy
