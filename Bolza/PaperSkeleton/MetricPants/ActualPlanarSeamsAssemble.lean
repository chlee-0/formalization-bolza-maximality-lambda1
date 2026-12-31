/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.ActualPlanarSeamsBase

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ActualPlanarSeamsAssemble

open Set TauCeti
open MetricPants.ActualPlanarSeamsBase
open MetricPants.PlanarCrosscutExhaustion.Domain MetricPants.PlanarCrosscutExhaustion.Inputs

variable {C : Fin 3 → Set ℂ} {U : Set ℂ}

/-- Transport properness along an equality of interiors while retaining the path. -/
def changeInterior {V : Set ℂ} {x y : ℂ} (p : Seam U x y) (h : U = V) : Seam V x y :=
  ⟨p.path, p.injective, fun _ hp => h ▸ p.proper hp⟩

def toPant (O : Cycle C U) (hU : U = pantInterior (C 0) (C 1) (C 2))
    (h₁ : filledHull (C 1) ⊆ inside (C 0)) (h₂ : filledHull (C 2) ⊆ inside (C 0))
    (hd : Disjoint (filledHull (C 1)) (filledHull (C 2))) : PlanarPantSeams where
  C₀ := C 0
  C₁ := C 1
  C₂ := C 2
  x₀ := O.exit 0
  y₀ := O.entry 0
  x₁ := O.entry 1
  y₁ := O.exit 1
  x₂ := O.entry 2
  y₂ := O.exit 2
  cuff₀ := reverseCuff (O.cuff 0)
  cuff₁ := O.cuff 1
  cuff₂ := O.cuff 2
  hole₁_subset := h₁
  hole₂_subset := h₂
  holes_disjoint := hd
  seam₀₁ := changeInterior (O.seam 0) hU
  seam₁₂ := changeInterior (O.seam 1) hU
  seam₂₀ := changeInterior (O.seam 2) hU
  seams₀₁₁₂ := O.disjoint (show (0 : Fin 3) ≠ 1 by decide +kernel)
  seams₀₁₂₀ := O.disjoint (show (0 : Fin 3) ≠ 2 by decide +kernel)
  seams₁₂₂₀ := O.disjoint (show (1 : Fin 3) ≠ 2 by decide +kernel)

private theorem iUnion_relabel (S : Fin 3 → Set ℂ) (σ : Equiv.Perm (Fin 3)) :
    (⋃ i, S (σ i)) = ⋃ i, S i := by
  ext x
  simp only [mem_iUnion]
  exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨i, hi⟩ =>
    ⟨σ.symm i, by simpa only [σ.apply_symm_apply] using hi⟩⟩

theorem realizes_toPant (O : Cycle C U) (hU : U = pantInterior (C 0) (C 1) (C 2))
    (h₁ : filledHull (C 1) ⊆ inside (C 0)) (h₂ : filledHull (C 2) ⊆ inside (C 0))
    (hd : Disjoint (filledHull (C 1)) (filledHull (C 2)))
    {feet : Fin 3 → Set ℂ} {arcs : Fin 3 → Bool → Set ℂ} {seams : Fin 3 → Set ℂ}
    (σ : Equiv.Perm (Fin 3))
    (hf : ∀ i, ({O.entry i, O.exit i} : Set ℂ) = feet i)
    (hc : ∀ i bit, range ((O.cuff i).arc bit) = arcs i bit)
    (hs : ∀ i, range (O.seam i).path = seams (σ i)) :
    Realizes (toPant O hU h₁ h₂ hd) C U feet arcs seams := by
  refine ⟨⟨rfl, rfl, rfl⟩, ⟨(pair_comm _ _).trans (hf 0), hf 1, hf 2⟩,
    ⟨(O.feet_ne 0).symm, O.feet_ne 1, O.feet_ne 2⟩,
    fun bit => ⟨(Path.symm_range _).trans (hc 0 bit), hc 1 bit, hc 2 bit⟩,
    ⟨σ, hs 0, hs 1, hs 2⟩, ?_, hU.symm⟩
  change range (O.seam 0).path ∪ (range (O.seam 1).path ∪ range (O.seam 2).path) = _
  rw [hs 0, hs 1, hs 2]
  change (seams ∘ σ) 0 ∪ ((seams ∘ σ) 1 ∪ (seams ∘ σ) 2) = _
  exact (iUnion_three (seams ∘ σ)).symm.trans (iUnion_relabel seams σ)

end Bolza.PaperSkeleton.MetricPants.ActualPlanarSeamsAssemble
