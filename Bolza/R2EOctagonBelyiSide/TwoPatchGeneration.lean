/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.Connected.PathConnected

/-! The generation part of van Kampen for two open, path-connected patches. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.TwoPatchGeneration

open Set Topology
open Path.Homotopic.Quotient (mk)

universe u

variable {X : Type u} [TopologicalSpace X] {b x y z : X}

theorem connectors {A B : Set X} (hbA : b ∈ A) (hbB : b ∈ B)
    (hA : IsPathConnected A) (hB : IsPathConnected B) (hAB : IsPathConnected (A ∩ B))
    (hcover : A ∪ B = univ) :
    ∃ c : (x : X) → Path b x, c b = Path.refl b ∧
      (∀ x ∈ A, range (c x) ⊆ A) ∧ (∀ x ∈ B, range (c x) ⊆ B) := by
  classical
  have hex (x : X) : ∃ p : Path b x,
      (x = b → ∀ t, p t = b) ∧ (x ∈ A → range p ⊆ A) ∧ (x ∈ B → range p ⊆ B) := by
    by_cases hxb : x = b
    · subst x
      exact ⟨Path.refl b, fun _ _ => rfl, fun _ => range_subset_iff.mpr (fun _ => hbA),
        fun _ => range_subset_iff.mpr (fun _ => hbB)⟩
    · by_cases ha : x ∈ A
      · by_cases hd : x ∈ B
        · let j := hAB.joinedIn b ⟨hbA, hbB⟩ x ⟨ha, hd⟩
          exact ⟨j.somePath, fun hx => (hxb hx).elim,
            fun _ => range_subset_iff.mpr (fun t => (j.somePath_mem t).1),
            fun _ => range_subset_iff.mpr (fun t => (j.somePath_mem t).2)⟩
        · let j := hA.joinedIn b hbA x ha
          exact ⟨j.somePath, fun hx => (hxb hx).elim,
            fun _ => range_subset_iff.mpr j.somePath_mem, fun hx => (hd hx).elim⟩
      · have hx : x ∈ A ∪ B := by rw [hcover]; exact mem_univ x
        have hd : x ∈ B := hx.resolve_left ha
        let j := hB.joinedIn b hbB x hd
        exact ⟨j.somePath, fun hx => (hxb hx).elim,
          fun hx => (ha hx).elim, fun _ => range_subset_iff.mpr j.somePath_mem⟩
  choose c hc using hex
  refine ⟨c, ?_, fun x hx => (hc x).2.1 hx, fun x hx => (hc x).2.2 hx⟩
  exact Path.ext (funext ((hc b).1 rfl))

def based (c : Path b x) (p : Path x y) (d : Path b y) : FundamentalGroup X b :=
  FundamentalGroup.fromPath (mk ((c.trans p).trans d.symm))

private theorem based_refl (c : Path b x) : based c (Path.refl x) c = 1 := by
  unfold based
  rw [FundamentalGroup.one_def]
  apply congrArg (fun q : Path.Homotopic.Quotient b b => FundamentalGroup.fromPath q)
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_refl,
    Path.Homotopic.Quotient.trans_symm]

private theorem based_end_refl (p : Path b b) :
    based (Path.refl b) p (Path.refl b) = FundamentalGroup.fromPath (mk p) := by
  unfold based
  apply congrArg (fun q : Path.Homotopic.Quotient b b => FundamentalGroup.fromPath q)
  simp only [Path.refl_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.trans_refl]

private theorem based_cast {x' y' : X} (hx : x' = x) (hy : y' = y)
    (c : Path b x) (p : Path x y) (d : Path b y) :
    based (c.cast rfl hx) (p.cast hx hy) (d.cast rfl hy) = based c p d := by
  cases hx
  cases hy
  rfl

private theorem cancel_connector (c : Path.Homotopic.Quotient b x)
    (p : Path.Homotopic.Quotient x y) : c.symm.trans (c.trans p) = p := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

private theorem based_trans (c : Path b x) (p : Path x y) (d : Path b y)
    (q : Path y z) (e : Path b z) :
    based c (p.trans q) e = based d q e * based c p d := by
  unfold based
  rw [FundamentalGroup.mul_def]
  apply congrArg (fun q : Path.Homotopic.Quotient b b => FundamentalGroup.fromPath q)
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, cancel_connector]

private theorem based_mem (S : Subgroup (FundamentalGroup X b)) {A : Set X}
    (h : ∀ p : Path b b, range p ⊆ A → FundamentalGroup.fromPath (mk p) ∈ S)
    (c : Path b x) (p : Path x y) (d : Path b y)
    (hc : range c ⊆ A) (hp : range p ⊆ A) (hd : range d ⊆ A) :
    based c p d ∈ S := by
  apply h
  rw [Path.trans_range, Path.trans_range, Path.symm_range]
  exact union_subset (union_subset hc hp) hd

private theorem based_subpath_mem (S : Subgroup (FundamentalGroup X b))
    (γ : Path b b) (t : ℕ → unitInterval) (c : (x : X) → Path b x)
    (h : ∀ n, based (c (γ (t n))) (γ.subpath (t n) (t (n + 1))) (c (γ (t (n + 1)))) ∈ S)
    (n : ℕ) : based (c (γ (t 0))) (γ.subpath (t 0) (t n)) (c (γ (t n))) ∈ S := by
  induction n with
  | zero => rw [Path.subpath_self, based_refl]; exact S.one_mem
  | succ n ih =>
    have hh := S.mul_mem (h n) ih
    rw [← based_trans] at hh
    have he :
        based (c (γ (t 0))) ((γ.subpath (t 0) (t n)).trans (γ.subpath (t n) (t (n + 1))))
          (c (γ (t (n + 1)))) =
        based (c (γ (t 0))) (γ.subpath (t 0) (t (n + 1))) (c (γ (t (n + 1)))) := by
      unfold based
      simp only [Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.mk_subpath_trans_mk_subpath]
    exact he ▸ hh

/-- A subgroup containing the based loops in either patch contains every loop
in their union. This uses open-cover subdivision and cancellation of the
connectors at adjoining subintervals. -/
theorem eq_top_of_open_cover (S : Subgroup (FundamentalGroup X b)) {A B : Set X}
    (hoA : IsOpen A) (hoB : IsOpen B) (hbA : b ∈ A) (hbB : b ∈ B)
    (hA : IsPathConnected A) (hB : IsPathConnected B) (hAB : IsPathConnected (A ∩ B))
    (hcover : A ∪ B = univ)
    (hleft : ∀ p : Path b b, range p ⊆ A → FundamentalGroup.fromPath (mk p) ∈ S)
    (hright : ∀ p : Path b b, range p ⊆ B → FundamentalGroup.fromPath (mk p) ∈ S) : S = ⊤ := by
  apply top_unique
  intro g _
  obtain ⟨g⟩ := g
  change FundamentalGroup.fromPath g ∈ S
  refine Quotient.inductionOn g ?_
  intro γ
  obtain ⟨c, hcb, hcA, hcB⟩ := connectors hbA hbB hA hB hAB hcover
  let U (i : Bool) : Set unitInterval := γ ⁻¹' (if i then B else A)
  have ho (i : Bool) : IsOpen (U i) := by
    cases i
    · exact hoA.preimage γ.continuous
    · exact hoB.preimage γ.continuous
  have hU : univ ⊆ ⋃ i, U i := by
    intro s _
    have hs : γ s ∈ A ∪ B := by rw [hcover]; exact mem_univ _
    rcases hs with hs | hs
    · exact mem_iUnion.mpr ⟨false, hs⟩
    · exact mem_iUnion.mpr ⟨true, hs⟩
  obtain ⟨t, ht0, htmono, ⟨n, htn⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval ho hU
  have hpiece (k : ℕ) :
      based (c (γ (t k))) (γ.subpath (t k) (t (k + 1))) (c (γ (t (k + 1)))) ∈ S := by
    obtain ⟨i, hi⟩ := hsub k
    have hle := htmono (Nat.le_succ k)
    have hp : range (γ.subpath (t k) (t (k + 1))) ⊆ (if i then B else A) := by
      rw [Path.range_subpath_of_le γ _ _ hle]
      rintro _ ⟨s, hs, rfl⟩
      exact hi hs
    cases i
    · exact based_mem S hleft _ _ _ (hcA _ (hi ⟨le_rfl, hle⟩)) hp (hcA _ (hi ⟨hle, le_rfl⟩))
    · exact based_mem S hright _ _ _ (hcB _ (hi ⟨le_rfl, hle⟩)) hp (hcB _ (hi ⟨hle, le_rfl⟩))
  let P (s u : unitInterval) : Prop := based (c (γ s)) (γ.subpath s u) (c (γ u)) ∈ S
  have hends : P (t 0) (t n) = P 0 1 := congrArg₂ P ht0 (htn n le_rfl)
  have hh' : based (c (γ 0)) (γ.subpath 0 1) (c (γ 1)) ∈ S :=
    Eq.mp hends (based_subpath_mem S γ t c hpiece n)
  have hc (x : X) (hx : x = b) : c x = (Path.refl b).cast rfl hx := by
    subst x
    exact hcb
  rw [hc (γ 0) γ.source, hc (γ 1) γ.target, Path.subpath_zero_one,
    based_cast, based_end_refl] at hh'
  exact hh'

end Bolza.R2EOctagonBelyiSide.TwoPatchGeneration
