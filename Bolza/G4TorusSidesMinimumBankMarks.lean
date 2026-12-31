/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesFullBankMark
public import Bolza.G4TorusSidesMinimumTangency
public import Bolza.G4TorusSidesRepresentativeBicollar
import Bolza.G4TorusSidesReverseTangency

@[expose] public section
set_option autoImplicit false

namespace Bolza.G4TorusSidesMinimumBankMarks

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics PaperSkeleton.ClosedGeodesicsHomotopy
open G4TorusSidesReturnRegion G4TorusSidesContactMinimum
open G4TorusSidesMinimumTangency (no_one_sided_contact_at_minimum)
open G4TorusSidesReverseTangency (no_one_sided_contact_in_fixed_chart)
open G4TorusSidesRepresentativeBicollar (exists_representative_bicollar)
open G4TorusSidesFullBankMark (full_second_bank_of_no_one_sided)

variable {ι κ : Type*} {L : ι → C(ℝ, ℂ)} {M : κ → C(ℝ, ℂ)}

/-- Both inverse-image marks on an innermost region are exact at
a finite minimum. Each possible surplus rim contact would be a
removable one-sided contact in the chart of the opposite bank. -/
theorem full_bank_marks_at_minimum {X : Surface} {x : X.carrier} (p : Path x x)
    (ξ : SimpleGeodesic X) (hp : InjOn p {t : unitInterval | (t : ℝ) < 1})
    (hh : FreeHomotopic X p ξ.path) (hfin : (range p ∩ range ξ.path).Finite)
    (hmin : IsContactMinimum p (range ξ.path))
    (D : ReturnRegion L M) (hiL : ∀ i, Function.Injective (L i))
    (hiM : ∀ i, Function.Injective (M i)) {f : ℂ → X.carrier}
    (hf : Continuous f) (ho : IsOpenMap f)
    (hloc : ∀ z : ℂ, ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ InjOn f U)
    (hL : range (f ∘ L D.i) = range p) (hM : range (f ∘ M D.j) = range ξ.path)
    (hpL : Function.Periodic (f ∘ L D.i) 1) (hpM : Function.Periodic (f ∘ M D.j) 1)
    (hiLp : InjOn (f ∘ L D.i) (Ico (0 : ℝ) 1)) (hiMp : InjOn (f ∘ M D.j) (Ico (0 : ℝ) 1))
    (hfull : f ⁻¹' (range p ∪ range ξ.path) ∩ D.region = D.rim) :
    f ⁻¹' range p ∩ D.region = L D.i '' uIcc D.s D.t ∧
      f ⁻¹' range ξ.path ∩ D.region = M D.j '' uIcc D.u D.v := by
  obtain ⟨C, hC, hCcore⟩ := exists_representative_bicollar ξ p hp hh
  have hξξ : FreeHomotopic X ξ.path ξ.path :=
    ContinuousMap.HomotopicWith.refl _ (ξ.path.target.trans ξ.path.source.symm)
  obtain ⟨K, hK, hKcore⟩ := exists_representative_bicollar ξ ξ.path ξ.simple hξξ
  have hright := full_second_bank_of_no_one_sided D hiL hiM hf ho hloc hL hM hpL hiLp hfull
    C hC hCcore (no_one_sided_contact_at_minimum p hp hfin hmin)
  let E := D.swap hiL
  have hregion : E.region = D.region := D.region_swap hiL
  have hrim : E.rim = D.rim := union_comm _ _
  have hE : f ⁻¹' (range ξ.path ∪ range p) ∩ E.region = E.rim := by
    rwa [union_comm (range ξ.path) (range p), hregion, hrim]
  have hleft := full_second_bank_of_no_one_sided E hiM hiL hf ho hloc hM hL hpM hiMp hE
    K hK hKcore (fun z hz => no_one_sided_contact_in_fixed_chart p hfin hmin ⟨hz.2, hz.1⟩)
  rw [hregion] at hleft
  exact ⟨hleft, hright⟩

end Bolza.G4TorusSidesMinimumBankMarks
