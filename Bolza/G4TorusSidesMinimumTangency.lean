/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesContactMinimum
public import Bolza.G4TorusSidesIsolatedTangency
import Bolza.G4TorusSidesTangencyIteration

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesMinimumTangency

open Set Topology PaperSkeleton.Model
open G4TorusSidesContactMinimum G4TorusSidesIsolatedTangency G4TorusSidesTangencyIteration

/-- All contacts at a finite minimum survive the one-sided deletion.
Thus none has a one-sided chart. -/
theorem no_one_sided_contact_at_minimum {X : Surface} {x : X.carrier} (p : Path x x)
    (hp : InjOn p {t : unitInterval | (t : ℝ) < 1}) {K : Set X.carrier}
    (hfinite : (range p ∩ K).Finite) (hmin : IsContactMinimum p K) :
    ∀ z ∈ range p ∩ K, ¬ OneSidedContact (range p) K z := by
  intro z hz htan
  obtain ⟨F, hclass, _, htrace, _⟩ := exists_remove_all_one_sided_contacts p K hp hfinite
  have hsub : range (p.map F.continuous) ∩ K ⊆ range p ∩ K := by
    rw [htrace]
    exact sep_subset _ _
  have hproper : range (p.map F.continuous) ∩ K ⊂ range p ∩ K := by
    rw [ssubset_def]
    refine ⟨hsub, fun h => ?_⟩
    have hz' := h hz
    rw [htrace] at hz'
    exact hz'.2 htan
  exact (not_lt_of_ge (hmin F hclass (hfinite.subset hsub))) (ncard_lt_ncard hproper hfinite)

end Bolza.G4TorusSidesMinimumTangency
