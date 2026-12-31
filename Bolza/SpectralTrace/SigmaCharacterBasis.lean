/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.NativeOctahedralRowsRepresentation
import Mathlib.Tactic.NormNum

/-! Signed permutations of the coordinate basis of the geometric rotation representation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaCharacterBasis

open TauCeti GeneratorTransport
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeOctahedralRowsRepresentation
open NativeTraceCovariance (axes trialSign trialSign_sq)
open NativeQuarterCovariance (framePerm frameSign frameSign_sq)
open BolzaTriangleGeometryIndex (reduceDeck)

local notation "T" => TriangleGroup 2 3 4
local notation "e" => Pi.basisFun ℝ (Fin 3)

variable {N : Normalization} (B : BiholomorphicComparison (octagonQuotient N))

def BasisLaw (g : T) (p : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ) : Prop :=
  ∀ i, rho B g (e i) = s i • e (p i)

theorem basisLaw_mul {g h : T} {p q : Equiv.Perm (Fin 3)} {s t : Fin 3 → ℝ}
    (hg : BasisLaw B g p s) (hh : BasisLaw B h q t) :
    BasisLaw B (g * h) (p * q) (fun i => t i * s (q i)) := by
  intro i
  rw [map_mul, Module.End.mul_apply, hh, map_smul, hg, smul_smul, Equiv.Perm.mul_apply]

theorem basisLaw_inv {g : T} {p : Equiv.Perm (Fin 3)} {s : Fin 3 → ℝ}
    (hs : ∀ i, s i ^ 2 = 1) (hg : BasisLaw B g p s) :
    BasisLaw B g⁻¹ p⁻¹ (fun i => s (p⁻¹ i)) := by
  intro i
  have he := congrArg (rho B g⁻¹) (hg (p⁻¹ i))
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
    map_smul, show p (p⁻¹ i) = i from p.apply_symm_apply i] at he
  calc
    _ = s (p⁻¹ i) • (s (p⁻¹ i) • rho B g⁻¹ (e i)) := by
      rw [smul_smul, ← pow_two, hs, one_smul]
    _ = _ := congrArg (fun v => s (p⁻¹ i) • v) he.symm

theorem exists_signed_basis (g : T) :
    ∃ (p : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ),
      (∀ i, s i ^ 2 = 1) ∧ BasisLaw B g p s := by
  obtain ⟨lift, q, hlift, hq, _⟩ := NativeDeckLift.exists_native_lifts B
  let A := reduceDeck '' insert q (Set.range lift)
  have hA := NativeOctahedralRowsGeneration.himages B lift q hlift hq
  have hg : g ∈ Subgroup.closure A := hA.symm ▸ Subgroup.mem_top g
  refine Subgroup.closure_induction
    (p := fun a _ => ∃ (p : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ),
      (∀ i, s i ^ 2 = 1) ∧ BasisLaw B a p s) ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨a, ha, rfl⟩
    rcases Set.mem_insert_iff.mp ha with hqa | ⟨j, hja⟩
    · rw [hqa]
      have h : BasisLaw B (reduceDeck q)⁻¹ framePerm frameSign := by
        intro i
        simpa only [map_inv] using hqrow B q hq i
      refine ⟨framePerm⁻¹, (fun i => frameSign (framePerm⁻¹ i)),
        (fun i => frameSign_sq (framePerm⁻¹ i)), ?_⟩
      simpa only [inv_inv] using basisLaw_inv B frameSign_sq h
    · rw [← hja]
      have h : BasisLaw B (reduceDeck (lift j))⁻¹ (axes j) (trialSign j) := by
        intro i
        simpa only [map_inv] using hgen B j (lift j) (hlift j) i
      refine ⟨(axes j)⁻¹, (fun i => trialSign j ((axes j)⁻¹ i)),
        (fun i => trialSign_sq j ((axes j)⁻¹ i)), ?_⟩
      simpa only [inv_inv] using basisLaw_inv B (trialSign_sq j) h
  · exact ⟨1, fun _ => 1, fun _ => by simp, fun i => by simp⟩
  · rintro a b _ _ ⟨p, s, hs, ha⟩ ⟨q', t, ht, hb⟩
    exact ⟨p * q', (fun i => t i * s (q' i)),
      (fun i => by rw [mul_pow, ht, hs, one_mul]), basisLaw_mul B ha hb⟩
  · rintro a _ ⟨p, s, hs, ha⟩
    exact ⟨p⁻¹, (fun i => s (p⁻¹ i)), (fun i => hs (p⁻¹ i)), basisLaw_inv B hs ha⟩

theorem basisLaw_perm_unique {g : T} {p q : Equiv.Perm (Fin 3)} {s t : Fin 3 → ℝ}
    (hs : ∀ i, s i ^ 2 = 1) (hp : BasisLaw B g p s) (hq : BasisLaw B g q t) : p = q := by
  apply Equiv.ext
  intro i
  by_contra hne
  have h := congrFun ((hp i).symm.trans (hq i)) (p i)
  have hz : s i = 0 := by
    simpa [Pi.single_apply, hne, Ne.symm hne] using h
  have hs₀ := hs i
  rw [hz] at hs₀
  norm_num at hs₀

/-- The permutation of the three unoriented coordinate axes. -/
def axisPerm : T →* Equiv.Perm (Fin 3) where
  toFun g := (exists_signed_basis B g).choose
  map_one' := by
    have h := (exists_signed_basis B 1).choose_spec.choose_spec
    have h₁ : BasisLaw B 1 1 (fun _ => 1) := fun i => by simp
    exact basisLaw_perm_unique B h.1 h.2 h₁
  map_mul' g h := by
    have ha := (exists_signed_basis B (g * h)).choose_spec.choose_spec
    have hg := (exists_signed_basis B g).choose_spec.choose_spec
    have hh := (exists_signed_basis B h).choose_spec.choose_spec
    exact basisLaw_perm_unique B ha.1 ha.2 (basisLaw_mul B hg.2 hh.2)

theorem axisPerm_of_basisLaw {g : T} {p : Equiv.Perm (Fin 3)} {s : Fin 3 → ℝ}
    (h : BasisLaw B g p s) : axisPerm B g = p := by
  have hg := (exists_signed_basis B g).choose_spec.choose_spec
  exact basisLaw_perm_unique B hg.1 hg.2 h

end Bolza.SpectralTrace.SigmaCharacterBasis
