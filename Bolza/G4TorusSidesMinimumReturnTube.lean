/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesMinimumBankMarks
public import Bolza.G4TorusSidesReturnInjectiveTube
import Bolza.G4TorusSidesPositiveMinimum
import Bolza.G4TorusSidesCollapsedReturn

@[expose] public section
set_option autoImplicit false

namespace Bolza.G4TorusSidesMinimumReturnTube

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics PaperSkeleton.ClosedGeodesicsHomotopy
open G4TorusSidesReturnRegion G4TorusSidesContactMinimum
open G4TorusSidesMinimumBankMarks G4TorusSidesPositiveMinimum
open G4TorusSidesCollapsedReturn G4TorusSidesReturnInjectiveTube

variable {ι κ : Type*} {L : ι → C(ℝ, ℂ)} {M : κ → C(ℝ, ℂ)}

/-- At a finite positive minimum the marked innermost disk has both
exact marks, distinct projected corners and an injective open tube. -/
theorem minimum_return_has_injective_tube {X : Surface} {x : X.carrier}
    (p : Path x x) (ξ : SimpleGeodesic X) (hp : InjOn p {t : unitInterval | (t : ℝ) < 1})
    (hh : FreeHomotopic X p ξ.path) (hfin : (range p ∩ range ξ.path).Finite)
    (hmin : IsContactMinimum p (range ξ.path)) (hn : (range p ∩ range ξ.path).Nonempty)
    (D : ReturnRegion L M) (hiL : ∀ i, Function.Injective (L i))
    (hiM : ∀ i, Function.Injective (M i)) {f : ℂ → X.carrier}
    (hf : Continuous f) (ho : IsOpenMap f)
    (hloc : ∀ z : ℂ, ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ InjOn f U)
    (hL : range (f ∘ L D.i) = range p) (hM : range (f ∘ M D.j) = range ξ.path)
    (hpL : Function.Periodic (f ∘ L D.i) 1) (hpM : Function.Periodic (f ∘ M D.j) 1)
    (hiLp : InjOn (f ∘ L D.i) (Ico (0 : ℝ) 1)) (hiMp : InjOn (f ∘ M D.j) (Ico (0 : ℝ) 1))
    (hfull : f ⁻¹' (range p ∪ range ξ.path) ∩ D.region = D.rim) :
    ∃ U : Set ℂ, IsOpen U ∧ D.region ⊆ U ∧ InjOn f U ∧
      f ⁻¹' range p ∩ D.region = L D.i '' uIcc D.s D.t ∧
      f ⁻¹' range ξ.path ∩ D.region = M D.j '' uIcc D.u D.v ∧
      f (L D.i D.s) ≠ f (L D.i D.t) := by
  obtain ⟨hP, hK⟩ := full_bank_marks_at_minimum p ξ hp hh hfin hmin D hiL hiM
    hf ho hloc hL hM hpL hpM hiLp hiMp hfull
  have hne : f (L D.i D.s) ≠ f (L D.i D.t) := fun he =>
    not_subsingleton_at_positive_minimum p ξ hp hh hfin hmin hn
      (native_contacts_subsingleton_of_collapsed_corners D hL hpL hiLp hK he)
  obtain ⟨U, hU, hAU, hiU⟩ :=
    exists_injective_return_tube D hiL hiM hf ho hloc hP hK hpL hpM hiLp hiMp hne
  exact ⟨U, hU, hAU, hiU, hP, hK, hne⟩

end Bolza.G4TorusSidesMinimumReturnTube
