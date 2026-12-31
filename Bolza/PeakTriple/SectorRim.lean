/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakTriple.SectorDisk
import all Bolza.ThetaFamily.DoubleAtlasClosedSewing

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakTriple.SectorRim

open Set Function Topology SectorDisk

/-- The four boundary arcs in cyclic order, including the two banks. -/
structure Marking (R : Set ℂ) where
  vertex : Fin 4 → R
  edge : Fin 4 → unitInterval → R
  start : ∀ i, edge i 0 = vertex i
  finish : ∀ i, edge i 1 = vertex (i + 1)
  vertices : Injective vertex
  injective : ∀ i, Injective (edge i)
  continuous : ∀ i, Continuous (edge i)
  cover : ∀ p, ∃ i t, edge i t = p
  contact : ∀ {i j t u}, i ≠ j → edge i t = edge j u → t = 0 ∨ t = 1

/-- Restrict four ambient arcs to the common marked frontier. -/
def of_ambient {R : Set ℂ} (v : Fin 4 → ℂ) (edge : Fin 4 → unitInterval → ℂ)
    (hv : ∀ i, v i ∈ R) (he : ∀ i t, edge i t ∈ R)
    (hs : ∀ i, edge i 0 = v i) (hf : ∀ i, edge i 1 = v (i + 1))
    (hvi : Injective v) (hei : ∀ i, Injective (edge i)) (hc : ∀ i, Continuous (edge i))
    (hcover : ∀ z ∈ R, ∃ i t, edge i t = z)
    (hcontact : ∀ {i j t u}, i ≠ j → edge i t = edge j u → t = 0 ∨ t = 1) : Marking R where
  vertex i := ⟨v i, hv i⟩
  edge i t := ⟨edge i t, he i t⟩
  start i := Subtype.ext (hs i)
  finish i := Subtype.ext (hf i)
  vertices := fun _ _ h => hvi (congrArg (fun z : R => z.val) h)
  injective i := fun _ _ h => hei i (congrArg (fun z : R => z.val) h)
  continuous i := (hc i).subtype_mk _
  cover p := by
    obtain ⟨i, t, h⟩ := hcover p.val p.property
    exact ⟨i, t, Subtype.ext h⟩
  contact hij h := hcontact hij (congrArg (fun z : R => z.val) h)

private def evaluate {R : Set ℂ} (M : Marking R) (p : Σ _ : Fin 4, unitInterval) : R := M.edge p.1 p.2

private theorem same_values {R S : Set ℂ} (M : Marking R) (N : Marking S)
    {i j : Fin 4} {t u : unitInterval} (h : M.edge i t = M.edge j u) : N.edge i t = N.edge j u := by
  by_cases hij : i = j
  · subst j
    rw [M.injective i h]
  · rcases M.contact hij h with rfl | rfl <;>
      rcases M.contact (Ne.symm hij) h.symm with rfl | rfl <;>
      simp only [M.start, M.finish] at h <;>
      simp only [N.start, N.finish] <;>
      exact congrArg N.vertex (M.vertices h)

private theorem quotient {R : Set ℂ} (M : Marking R) : IsQuotientMap (evaluate M) := by
  refine IsQuotientMap.of_surjective_continuous ?_ (continuous_sigma M.continuous)
  intro x
  obtain ⟨i, t, h⟩ := M.cover x
  exact ⟨⟨i, t⟩, h⟩

/-- Match all four parameters of two rims and extend over the disks. -/
theorem extend_marking {K L R S : Set ℂ} (A : MarkedDisk K R) (B : MarkedDisk L S)
    (M : Marking R) (N : Marking S) :
    ∃ G : K ≃ₜ L, ∀ i t, (G ⟨(M.edge i t).val, A.rim_subset (M.edge i t).property⟩).val =
      (N.edge i t).val := by
  have hker (u v : Σ _ : Fin 4, unitInterval) : evaluate M u = evaluate M v ↔ evaluate N u = evaluate N v :=
    ⟨same_values M N, same_values N M⟩
  obtain ⟨f, hf⟩ := ThetaFamily.DoubleAtlasClosedSewing.compare_maps (quotient M) (quotient N) hker
  obtain ⟨G, hG⟩ := extend_rim A B f
  refine ⟨G, fun i t => (hG (M.edge i t)).trans ?_⟩
  exact congrArg (fun z : S => z.val) (hf ⟨i, t⟩)

end Bolza.PeakTriple.SectorRim
