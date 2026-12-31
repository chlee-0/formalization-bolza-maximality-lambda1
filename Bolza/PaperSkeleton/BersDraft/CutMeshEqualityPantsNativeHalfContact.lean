/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeContact
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeChildSide
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeHalfContact

open Set
open ThinPartNativeHalfspaces ThinPartFanMeasure
open CutMeshTriangleBoundary
open CutMeshEqualityPantsNativeChildSide CutMeshEqualityPantsNativeContact
open CutMeshEqualityPantsNativeHeight CutMeshEqualityPantsNativeMidpoint CutMeshEqualityPantsNativeRefinement
open HyperellipticMidpoint
open scoped UpperHalfPlane

theorem midpoint_halves_inter {p q : ℍ} (hpq : p ≠ q) :
    spoke p (midpoint p q) ∩ spoke (midpoint p q) q = {midpoint p q} := by
  obtain ⟨t, ht, ht', hm⟩ := midpoint_affine p q
  ext w
  constructor
  · rintro ⟨⟨a, _, ha, hwa⟩, ⟨b, hb, _, hwb⟩⟩
    rw [hm] at hwa hwb
    have hl : (a * t - (t + b * (1 - t))) • (coordinates q - coordinates p) = 0 := by
      have he := hwa.symm.trans hwb
      apply Prod.ext
      · have hf := congrArg Prod.fst he
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hf
        simp only [Prod.smul_fst, Prod.fst_sub, smul_eq_mul, Prod.fst_zero]
        linear_combination hf
      · have hf := congrArg Prod.snd he
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hf
        simp only [Prod.smul_snd, Prod.snd_sub, smul_eq_mul, Prod.snd_zero]
        linear_combination hf
    have hz := (smul_eq_zero.mp hl).resolve_right
      (sub_ne_zero.mpr (coordinates_injective.ne hpq.symm))
    have ha' : a = 1 := by
      by_contra hne
      have hpos := mul_pos (sub_pos.mpr (lt_of_le_of_ne ha hne)) ht
      have hnon := mul_nonneg hb (sub_nonneg.mpr ht'.le)
      nlinarith only [hz, hpos, hnon]
    apply mem_singleton_iff.mpr
    apply coordinates_injective
    rw [ha'] at hwa
    rw [hm]
    simpa only [sub_self, zero_smul, one_smul, zero_add] using hwa
  · intro hw
    obtain rfl := mem_singleton_iff.mp hw
    exact ⟨spoke_right _ _, spoke_left _ _⟩

private theorem inter_self_traces {S T : NativeTriangle} {p q : ℍ}
    (h : S.region ∩ T.region ⊆ spoke p q) :
    S.region ∩ T.region = (S.region ∩ spoke p q) ∩ (T.region ∩ spoke p q) :=
  subset_antisymm (fun _ hw => ⟨⟨hw.1, h hw⟩, ⟨hw.2, h hw⟩⟩)
    (fun _ hw => ⟨hw.1.1, hw.2.1⟩)

theorem contact_of_side_traces {S T : NativeTriangle} {p q : ℍ} (hpq : p ≠ q)
    (h : S.region ∩ T.region ⊆ spoke p q) (hs : SideTrace S p q) (ht : SideTrace T p q) :
    Contact S T := by
  let m := midpoint p q
  have hI := inter_self_traces h
  have hsL : ({m} : Set ℍ) ⊆ spoke p m := singleton_subset_iff.mpr (spoke_right _ _)
  have hsR : ({m} : Set ℍ) ⊆ spoke m q := singleton_subset_iff.mpr (spoke_left _ _)
  rcases hs with hs | ⟨hs, hsV⟩ | ⟨hs, hsE⟩ | ⟨hs, hsE⟩ <;>
    rcases ht with ht | ⟨ht, htV⟩ | ⟨ht, htE⟩ | ⟨ht, htE⟩ <;>
    rw [hs, ht] at hI
  all_goals first
    | exact .empty (by simpa using hI)
    | exact .edge p m (by simpa using hI) hsE htE
    | exact .edge m q (by simpa using hI) hsE htE
    | exact .vertex m (by simpa using hI) hsV htV
    | exact .vertex m (hI.trans (inter_eq_left.mpr hsL)) hsV (edge_vertices htE).2
    | exact .vertex m (hI.trans (inter_eq_left.mpr hsR)) hsV (edge_vertices htE).1
    | exact .vertex m (hI.trans (inter_eq_right.mpr hsL)) (edge_vertices hsE).2 htV
    | exact .vertex m (hI.trans (inter_eq_right.mpr hsR)) (edge_vertices hsE).1 htV
    | exact .vertex m (hI.trans (midpoint_halves_inter hpq)) (edge_vertices hsE).2 (edge_vertices htE).1
    | exact .vertex m (hI.trans ((inter_comm _ _).trans (midpoint_halves_inter hpq)))
        (edge_vertices hsE).1 (edge_vertices htE).2

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeHalfContact
