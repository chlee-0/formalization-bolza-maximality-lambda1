/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientJointDiskSectorPreparation

@[expose] public section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskRimReturnFeet

open Set TauCeti
open PeakTriple.AnnularCut (Cut)
open G4AmbientJointDiskArmBracket (ArmBracket)
open G4TorusSidesReturnRegion (ReturnRegion)

private theorem shared_feet {F G : ℝ → ℂ} {s t u v : ℝ}
    (h₀ : F s = G u) (h₁ : F t = G v) :
    ({F (min s t), F (max s t)} : Set ℂ) = {G (min u v), G (max u v)} := by
  rcases le_total s t with h | h <;> rcases le_total u v with k | k
  · rw [min_eq_left h, max_eq_right h, min_eq_left k, max_eq_right k, h₀, h₁]
  · rw [min_eq_left h, max_eq_right h, min_eq_right k, max_eq_left k, h₀, h₁]
    exact pair_comm _ _
  · rw [min_eq_right h, max_eq_left h, min_eq_left k, max_eq_right k, h₀, h₁]
    exact pair_comm _ _
  · rw [min_eq_right h, max_eq_left h, min_eq_right k, max_eq_left k, h₀, h₁]

/-- The two actual corner feet of the first sector cut are exactly the
two inner ends of the second lift. The outer ends of both second-lift
arms lie outside the retained window. -/
theorem read_return_feet {ι κ : Type*} {F : ι → C(ℝ, ℂ)} {G : κ → C(ℝ, ℂ)}
    (E : ReturnRegion F G) (P : Cut)
    (A : ArmBracket (F E.i) E.s E.t (filledHull P.outer))
    (B : ArmBracket (G E.j) E.u E.v (filledHull P.outer))
    (hinner : P.inner = E.rim)
    (hpre : F E.i ⁻¹' E.region = uIcc E.s E.t)
    (hp : range P.first.path = F E.i '' Icc A.low (min E.s E.t))
    (hq : range P.second.path = F E.i '' Icc (max E.s E.t) A.high)
    {W : Set ℂ} (hW : G E.j ⁻¹' W ⊆ Ioo B.low B.high) :
    ({P.x₁, P.y₁} : Set ℂ) = {G E.j (min E.u E.v), G E.j (max E.u E.v)} ∧
      G E.j B.low ∉ W ∧ G E.j B.high ∉ W := by
  have hsub : P.inner ⊆ E.region := by
    rw [hinner]
    exact subset_filledHull
  have hx : P.x₁ = F E.i (min E.s E.t) := by
    obtain ⟨t, ht, he⟩ := hp.subset P.first.path.target_mem_range
    have hreg : F E.i t ∈ E.region := he.symm ▸ hsub P.innerArcs.source_mem
    have ht' : t ∈ uIcc E.s E.t := hpre.subset hreg
    rw [le_antisymm ht.2 ht'.1] at he
    exact he.symm
  have hy : P.y₁ = F E.i (max E.s E.t) := by
    obtain ⟨t, ht, he⟩ := hq.subset P.second.path.source_mem_range
    have hreg : F E.i t ∈ E.region := he.symm ▸ hsub P.innerArcs.target_mem
    have ht' : t ∈ uIcc E.s E.t := hpre.subset hreg
    rw [le_antisymm ht'.2 ht.1] at he
    exact he.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hx, hy]
    exact shared_feet E.start E.finish
  · intro h
    exact lt_irrefl _ (hW (show B.low ∈ G E.j ⁻¹' W from h)).1
  · intro h
    exact lt_irrefl _ (hW (show B.high ∈ G E.j ⁻¹' W from h)).2

end Bolza.G4AmbientJointDiskRimReturnFeet
