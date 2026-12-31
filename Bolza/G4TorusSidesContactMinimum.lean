/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.ClosedGeodesicsHomotopy
public import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Find

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesContactMinimum

open Set Topology PaperSkeleton.Model PaperSkeleton.ClosedGeodesicsHomotopy

/-- No ambient move preserving the free class lowers the finite number
of contacts with the fixed trace. -/
def IsContactMinimum {X : Surface} {x : X.carrier} (p : Path x x) (K : Set X.carrier) : Prop :=
  ∀ F : X.carrier ≃ₜ X.carrier,
    FreeHomotopic X p (p.map F.continuous) → (range (p.map F.continuous) ∩ K).Finite →
    (range p ∩ K).ncard ≤ (range (p.map F.continuous) ∩ K).ncard

/-- Starting at finite position, minimize the number of contacts among
ambient images of the moving loop in its free homotopy class. -/
theorem exists_contact_minimum {X : Surface} {x : X.carrier} (p : Path x x)
    (hp : InjOn p {t : unitInterval | (t : ℝ) < 1}) {K : Set X.carrier}
    (hfinite : (range p ∩ K).Finite) :
    ∃ F : X.carrier ≃ₜ X.carrier,
      FreeHomotopic X p (p.map F.continuous) ∧
      InjOn (p.map F.continuous) {t : unitInterval | (t : ℝ) < 1} ∧
      (range (p.map F.continuous) ∩ K).Finite ∧ IsContactMinimum (p.map F.continuous) K := by
  classical
  let R (n : ℕ) : Prop :=
    ∃ F : X.carrier ≃ₜ X.carrier,
      FreeHomotopic X p (p.map F.continuous) ∧
      (range (p.map F.continuous) ∩ K).Finite ∧ (range (p.map F.continuous) ∩ K).ncard = n
  have hex : ∃ n, R n := by
    let E := Homeomorph.refl X.carrier
    have he : p.map E.continuous = p := p.map_id
    refine ⟨(range p ∩ K).ncard, E, ?_, ?_, ?_⟩
    · rw [he]
      exact ContinuousMap.HomotopicWith.refl _ (p.target.trans p.source.symm)
    · rwa [he]
    · exact congrArg (fun q : Path x x => (range q ∩ K).ncard) he
  obtain ⟨F, hclass, hf, hn⟩ := Nat.find_spec hex
  refine ⟨F, hclass, ?_, hf, ?_⟩
  · intro s hs t ht he
    change F (p s) = F (p t) at he
    exact hp hs ht (F.injective he)
  · intro G hg hfg
    let q := p.map F.continuous
    have hclass' : FreeHomotopic X p (p.map (F.trans G).continuous) :=
      ContinuousMap.HomotopicWith.trans hclass hg
    have hR : R (range (q.map G.continuous) ∩ K).ncard :=
      ⟨F.trans G, hclass', hfg, rfl⟩
    exact hn.trans_le (Nat.find_min' hex hR)

end Bolza.G4TorusSidesContactMinimum
