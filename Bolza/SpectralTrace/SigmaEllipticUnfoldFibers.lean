/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SigmaCapClasses
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.Group

/-! Each conjugate in the window indexes one coset of the centralizer. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaEllipticUnfoldFibers

open BolzaTriangleGeometryNormalizer (orientedGroup)
open SigmaCapClasses (shortMotions)

def shortClass (r : orientedGroup) : Finset orientedGroup := by
  classical
  exact shortMotions.filter (fun γ => ConjClasses.mk γ = ConjClasses.mk r)

theorem mem_shortClass {r γ : orientedGroup} :
    γ ∈ shortClass r ↔ γ ∈ shortMotions ∧ ConjClasses.mk γ = ConjClasses.mk r := by
  classical
  unfold shortClass
  exact Finset.mem_filter

private theorem exists_conjugator (r : orientedGroup) (γ : shortClass r) :
    ∃ a : orientedGroup, a⁻¹ * r * a = γ.val := by
  have h := (ConjClasses.mk_eq_mk_iff_isConj.mp (mem_shortClass.mp γ.property).2).symm
  obtain ⟨a, ha⟩ := isConj_iff.mp h
  exact ⟨a⁻¹, by simpa only [inv_inv] using ha⟩

private def conjugator (r : orientedGroup) (γ : shortClass r) : orientedGroup :=
  (exists_conjugator r γ).choose

private theorem conjugator_spec (r : orientedGroup) (γ : shortClass r) :
    (conjugator r γ)⁻¹ * r * conjugator r γ = γ.val :=
  (exists_conjugator r γ).choose_spec

private theorem mem_centralizer_iff {c r : orientedGroup} :
    c ∈ Subgroup.centralizer ({r} : Set orientedGroup) ↔ c⁻¹ * r * c = r := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    calc
      c⁻¹ * r * c = c⁻¹ * (r * c) := mul_assoc _ _ _
      _ = c⁻¹ * (c * r) := by rw [h]
      _ = r := by group
  · intro h
    calc
      c * r = c * (c⁻¹ * r * c) := congrArg (c * ·) h.symm
      _ = r * c := by group

private theorem conj_mul_conjugator (r : orientedGroup) (γ : shortClass r)
    (c : Subgroup.centralizer ({r} : Set orientedGroup)) :
    (c.val * conjugator r γ)⁻¹ * r * (c.val * conjugator r γ) = γ.val := by
  calc
    _ = (conjugator r γ)⁻¹ * (c.val⁻¹ * r * c.val) * conjugator r γ := by group
    _ = _ := by rw [mem_centralizer_iff.mp c.property, conjugator_spec]

/-- The translate indices over a short conjugate are a full centralizer coset. -/
def tileIndex (r : orientedGroup) :
    (shortClass r × Subgroup.centralizer ({r} : Set orientedGroup)) ↪ orientedGroup where
  toFun p := p.2.val * conjugator r p.1
  inj' := by
    rintro ⟨γ, c⟩ ⟨η, d⟩ h
    change c.val * conjugator r γ = d.val * conjugator r η at h
    have he : γ = η := Subtype.ext (calc
      γ.val = (c.val * conjugator r γ)⁻¹ * r * (c.val * conjugator r γ) :=
        (conj_mul_conjugator r γ c).symm
      _ = η.val := by rw [h, conj_mul_conjugator])
    subst η
    exact Prod.ext rfl (Subtype.ext (mul_right_cancel h))

theorem tileIndex_conjugates (r : orientedGroup)
    (p : shortClass r × Subgroup.centralizer ({r} : Set orientedGroup)) :
    (tileIndex r p)⁻¹ * r * tileIndex r p = p.1.val :=
  conj_mul_conjugator r p.1 p.2

theorem exists_tileIndex (r g : orientedGroup) (hg : g⁻¹ * r * g ∈ shortMotions) :
    ∃ p : shortClass r × Subgroup.centralizer ({r} : Set orientedGroup), tileIndex r p = g := by
  have hconj : IsConj r (g⁻¹ * r * g) := isConj_iff.mpr ⟨g⁻¹, by rw [inv_inv]⟩
  let γ : shortClass r := ⟨g⁻¹ * r * g,
    mem_shortClass.mpr ⟨hg, ConjClasses.mk_eq_mk_iff_isConj.mpr hconj.symm⟩⟩
  let a := conjugator r γ
  have ha : a⁻¹ * r * a = g⁻¹ * r * g := conjugator_spec r γ
  have hc : g * a⁻¹ ∈ Subgroup.centralizer ({r} : Set orientedGroup) := by
    apply mem_centralizer_iff.mpr
    calc
      (g * a⁻¹)⁻¹ * r * (g * a⁻¹) = a * (g⁻¹ * r * g) * a⁻¹ := by group
      _ = a * (a⁻¹ * r * a) * a⁻¹ := by rw [ha]
      _ = r := by group
  refine ⟨(γ, ⟨g * a⁻¹, hc⟩), ?_⟩
  change (g * a⁻¹) * a = g
  group

end Bolza.SpectralTrace.SigmaEllipticUnfoldFibers
