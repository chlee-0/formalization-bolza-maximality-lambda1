/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesEmptyReturnSpan
import all Bolza.G4TorusSidesEmptyReturnSpan

@[expose] public section
set_option autoImplicit false

namespace Bolza.G4TorusSidesPeriodicBankProjection

open Set
open G4TorusSidesEmptyReturnSpan (period_injOn span_lt_one_of_empty_return)

private theorem ordered_bank_injective {Y Z : Type*} (f : Y → Z) (H : ℝ → Y)
    (hH : Function.Injective H) (hper : Function.Periodic (f ∘ H) 1)
    (hone : InjOn (f ∘ H) (Ico (0 : ℝ) 1))
    {A P : Set Y} {K : Set Z} (hP : f ⁻¹' K ∩ A = P)
    {s t : ℝ} (hst : s < t) (hs : H s ∈ P) (hA : H '' Icc s t ⊆ A)
    (hcontact : P ∩ H '' Icc s t ⊆ {H s, H t}) (hne : f (H s) ≠ f (H t)) :
    InjOn f (H '' Icc s t) := by
  have hl := span_lt_one_of_empty_return f H hH hper hP hst hs hA hcontact hne
  have hsub : Icc s t ⊆ Ico s (s + 1) := fun _ h => ⟨h.1, h.2.trans_lt hl⟩
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ he
  exact congrArg H (period_injOn (f ∘ H) hper hone s (hsub hu) (hsub hv) he)

/-- Either orientation of a marked bank has injective projection.
The exact opposite mark and distinct corners force a span shorter
than one native period. -/
theorem injective_on_return_bank {Y Z : Type*} (f : Y → Z) (H : ℝ → Y)
    (hH : Function.Injective H) (hper : Function.Periodic (f ∘ H) 1)
    (hone : InjOn (f ∘ H) (Ico (0 : ℝ) 1))
    {A P : Set Y} {K : Set Z} (hP : f ⁻¹' K ∩ A = P)
    {s t : ℝ} (hs : H s ∈ P) (ht : H t ∈ P) (hA : H '' uIcc s t ⊆ A)
    (hcontact : P ∩ H '' uIcc s t ⊆ {H s, H t}) (hne : f (H s) ≠ f (H t)) :
    InjOn f (H '' uIcc s t) := by
  have hst : s ≠ t := fun h => hne (congrArg (f ∘ H) h)
  rcases lt_or_gt_of_ne hst with hlt | hlt
  · rw [uIcc_of_le hlt.le] at hA hcontact ⊢
    exact ordered_bank_injective f H hH hper hone hP hlt hs hA hcontact hne
  · rw [uIcc_comm s t, uIcc_of_le hlt.le] at hA hcontact ⊢
    rw [pair_comm] at hcontact
    exact ordered_bank_injective f H hH hper hone hP hlt ht hA hcontact (Ne.symm hne)

end Bolza.G4TorusSidesPeriodicBankProjection
