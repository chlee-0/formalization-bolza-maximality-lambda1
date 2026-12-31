/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesEmptyRegionProjection
import all Bolza.PaperSkeleton.Straightening.Simplicity
import Mathlib.Tactic.Linarith

@[expose] public section
set_option autoImplicit false

namespace Bolza.G4TorusSidesEmptyReturnSpan

open Set
open PaperSkeleton.Model PaperSkeleton.ClosedGeodesics
open PaperSkeleton.Straightening.Simplicity (reduce_period eq_of_int_difference)
open G4AmbientBridgeCylinder

private theorem period_injOn {Y : Type*} (p : ℝ → Y) (hper : Function.Periodic p 1)
    (hι : InjOn p (Ico (0 : ℝ) 1)) (a : ℝ) : InjOn p (Ico a (a + 1)) := by
  intro s hs t ht he
  obtain ⟨u, m, hu, hsm⟩ := reduce_period 0 s
  obtain ⟨v, n, hv, htn⟩ := reduce_period 0 t
  rw [zero_add] at hu hv
  have he₁ : p s = p u := by
    rw [hsm]
    simpa only [zsmul_eq_mul, mul_one] using hper.zsmul m u
  have he₂ : p t = p v := by
    rw [htn]
    simpa only [zsmul_eq_mul, mul_one] using hper.zsmul n v
  have huv := hι hu hv (he₁.symm.trans (he.trans he₂))
  apply (eq_of_int_difference hs ht (n := n - m) ?_).symm
  rw [Int.cast_sub]
  linarith only [hsm, htn, huv]

/-- In a lifted empty return region the fixed bank is shorter than
one period. Otherwise the first bank endpoint projects to a further
contact on the bank, which must lie on the moving mark as well. -/
theorem span_lt_one_of_empty_return {Y Z : Type*} (f : Y → Z) (H : ℝ → Y)
    (hH : Function.Injective H) (hper : Function.Periodic (f ∘ H) 1)
    {P A : Set Y} {L : Set Z} (hP : f ⁻¹' L ∩ A = P)
    {s t : ℝ} (hst : s < t) (hs : H s ∈ P) (hA : H '' Icc s t ⊆ A)
    (hcontact : P ∩ H '' Icc s t ⊆ {H s, H t})
    (hne : f (H s) ≠ f (H t)) : t < s + 1 := by
  by_contra hn
  have hle : s + 1 ≤ t := le_of_not_gt hn
  have hproj : f (H (s + 1)) = f (H s) := hper s
  have hne' : s + 1 ≠ t := fun h => hne (hproj.symm.trans (congrArg (f ∘ H) h))
  have hmem : H (s + 1) ∈ H '' Icc s t := ⟨s + 1, ⟨by linarith, hle⟩, rfl⟩
  have hl : f (H s) ∈ L := (hP.symm.subset hs).1
  have hl' : f (H (s + 1)) ∈ L := hproj.symm ▸ hl
  have hp : H (s + 1) ∈ P := hP.subset ⟨hl', hA hmem⟩
  rcases hcontact ⟨hp, hmem⟩ with ha | ha
  · have he := hH ha
    linarith
  · exact hne' (hH (mem_singleton_iff.mp ha))

/-- For an empty return disk, the moving mark lies on an injectively
projecting trace and the fixed mark projects injectively by the
one-period bound. The entire region consequently projects injectively. -/
theorem injOn_empty_return_region {X : Surface} {g : X.group} (a : AxisData X g)
    {A P Q : Set Cylinder} {L M : Set X.carrier}
    (hA : IsCompact A) (hc : IsPreconnected A)
    (hQ : P ⊆ Q) (hiQ : InjOn (cylinderProjection a) Q)
    (hP : cylinderProjection a ⁻¹' L ∩ A = P)
    (H : ℝ → Cylinder) (hiH : Function.Injective H)
    (hper : Function.Periodic (cylinderProjection a ∘ H) 1)
    (hone : InjOn (cylinderProjection a ∘ H) (Ico (0 : ℝ) 1))
    {s t : ℝ} (hst : s < t) (hs : H s ∈ P)
    (hne : cylinderProjection a (H s) ≠ cylinderProjection a (H t))
    (hface : frontier A = P ∪ H '' Icc s t)
    (hK : cylinderProjection a ⁻¹' M ∩ A = H '' Icc s t)
    (hcorner : P ∩ H '' Icc s t ⊆ {H s, H t}) : InjOn (cylinderProjection a) A := by
  have hshort := span_lt_one_of_empty_return (cylinderProjection a) H hiH hper hP hst hs
    (hK.symm.subset.trans inter_subset_right) hcorner hne
  have hI : Icc s t ⊆ Ico s (s + 1) := fun _ hz => ⟨hz.1, hz.2.trans_lt hshort⟩
  have hiK : InjOn (cylinderProjection a) (H '' Icc s t) := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ he
    exact congrArg H ((period_injOn (cylinderProjection a ∘ H) hper hone s) (hI hu) (hI hv) he)
  have hn : (frontier A).Nonempty := ⟨H s, hface.symm.subset (Or.inl hs)⟩
  exact G4TorusSidesEmptyRegionProjection.injOn_region_of_full_boundary_marks
    a hA hc hn hface hP hK (hiQ.mono hQ) hiK

end Bolza.G4TorusSidesEmptyReturnSpan
