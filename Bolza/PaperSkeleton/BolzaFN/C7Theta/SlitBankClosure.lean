/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitBankLabels
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitFrontiers

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitBankClosure

open Set Topology
open GluedCurve (Space)
open BranchMarks (quotientMap)
open SlitIndexedCap (lifted chart chart_cuff_iff)
open SlitCapPolar (outerBank)
open SlitStrictBank (strictBank)
open SlitBankInversion (bankMap bankMap_embedding inverse inverse_involutive
  inverse_strict_outer inverse_on_cuff)
open SlitSideSets (Trivialization uncutPreimage side side_open sides_disjoint)
open SlitSphericalCaps (height)

def capSide (E : Trivialization) (b : Bool) (d : ℝ) (i : Fin 3) : Set Space :=
  closure (side E b) ∩ lifted d i

abbrev outerLevel : ℝ := 3 / 4

abbrev innerLevel : ℝ := 4 / 5

def trimmedCap (E : Trivialization) (b : Bool) (i : Fin 3) : Set Space :=
  capSide E b outerLevel i ∩ {x | height i (quotientMap x) ≤ innerLevel}

private theorem mem_closure_of_cuff (E : Trivialization)
    (hE : ∀ p : uncutPreimage, (E p).1.val = quotientMap p.val)
    (b : Bool) (i : Fin 3) {p : Space} (hp : quotientMap p ∈ Matching.edge i) :
    p ∈ closure (side E b) := by
  apply frontier_subset_closure
  rw [SlitFrontiers.side_frontier E hE b]
  exact mem_iUnion.mpr ⟨i, hp⟩

private theorem bank_on_closure {d : ℝ} (hd : 3 / 4 ≤ d) (h₁ : d < 1)
    (E : Trivialization) (hE : ∀ p : uncutPreimage, (E p).1.val = quotientMap p.val)
    (b : Bool) (i : Fin 3) (k : Bool)
    (hb : ∀ w : outerBank d, w ∈ strictBank d → bankMap hd h₁ i k w ∈ side E b)
    (w : outerBank d) : bankMap hd h₁ i k w ∈ capSide E b d i := by
  refine ⟨?_, (chart hd h₁ i (SlitBankInversion.switch d k w.val)).property⟩
  have hw : 1 ≤ ‖w.val.val.val‖ := w.property
  rcases lt_or_eq_of_le hw with h | h
  · exact subset_closure (hb w h)
  · let v := SlitBankInversion.switch d k w.val
    have hv : ‖v.val.val‖ = 1 := by
      cases k
      · exact h.symm
      · exact inverse_on_cuff (w := w.val) h.symm
    exact mem_closure_of_cuff E hE b i ((chart_cuff_iff hd h₁ i v).mpr hv)

private theorem closure_disjoint_side (E : Trivialization) (b : Bool) :
    Disjoint (closure (side E b)) (side E (!b)) := by
  have hd : Disjoint (side E b) (side E (!b)) := by
    cases b
    · exact sides_disjoint E
    · exact (sides_disjoint E).symm
  exact hd.closure_left (side_open E (!b))

private theorem capSide_in_two_banks {d : ℝ} (hd : 3 / 4 ≤ d) (h₁ : d < 1)
    (E : Trivialization) (i : Fin 3) (b l : Bool)
    (hl : ∀ w : outerBank d, w ∈ strictBank d →
      bankMap hd h₁ i false w ∈ side E l ∧ bankMap hd h₁ i true w ∈ side E (!l))
    {p : Space} (hp : p ∈ capSide E b d i) :
    (b = l ∧ p ∈ range (bankMap hd h₁ i false)) ∨
    (b = !l ∧ p ∈ range (bankMap hd h₁ i true)) := by
  obtain ⟨w, hw⟩ := (chart hd h₁ i).surjective ⟨p, hp.2⟩
  have hv : (chart hd h₁ i w).val = p := congrArg Subtype.val hw
  rcases lt_trichotomy ‖w.val.val‖ 1 with ht | ht | ht
  · let v : outerBank d := ⟨inverse w, (inverse_strict_outer ht).le⟩
    have hmap : bankMap hd h₁ i true v = p := by
      change (chart hd h₁ i (inverse (inverse w))).val = p
      rw [inverse_involutive d w]
      exact hv
    have hlabel : p ∈ side E (!l) := hmap ▸ (hl v (inverse_strict_outer ht)).2
    have he : b = !l := by
      cases b <;> cases l <;> first | rfl |
        exact (disjoint_left.mp (closure_disjoint_side E _) hp.1 hlabel).elim
    exact Or.inr ⟨he, v, hmap⟩
  · let v : outerBank d := ⟨w, ht.ge⟩
    let u : outerBank d := ⟨inverse w, (inverse_on_cuff ht).ge⟩
    have hu : bankMap hd h₁ i true u = p := by
      change (chart hd h₁ i (inverse (inverse w))).val = p
      rw [inverse_involutive d w]
      exact hv
    cases l <;> cases b
    · exact Or.inl ⟨rfl, v, hv⟩
    · exact Or.inr ⟨rfl, u, hu⟩
    · exact Or.inr ⟨rfl, u, hu⟩
    · exact Or.inl ⟨rfl, v, hv⟩
  · let v : outerBank d := ⟨w, ht.le⟩
    have hmap : bankMap hd h₁ i false v = p := hv
    have hlabel : p ∈ side E l := hmap ▸ (hl v ht).1
    have he : b = l := by
      cases b <;> cases l <;> first | rfl |
        exact (disjoint_left.mp (closure_disjoint_side E _) hp.1 hlabel).elim
    exact Or.inl ⟨he, v, hmap⟩

/-- Exactly one bank is the closed side over the cap. At the cuff both bank
images contain the same unit-circle preimage. -/
theorem exists_closedBankChart {d : ℝ} (hd : 3 / 4 ≤ d) (h₁ : d < 1)
    (E : Trivialization) (hE : ∀ p : uncutPreimage, (E p).1.val = quotientMap p.val)
    (b : Bool) (i : Fin 3) :
    ∃ (k : Bool) (H : outerBank d ≃ₜ capSide E b d i),
      ∀ w, (H w).val = bankMap hd h₁ i k w := by
  obtain ⟨l, hl⟩ := SlitBankLabels.bank_labels hd h₁ E hE i
  let k : Bool := b != l
  have hk (w : outerBank d) (hw : w ∈ strictBank d) : bankMap hd h₁ i k w ∈ side E b := by
    cases b <;> cases l
    · exact (hl w hw).1
    · exact (hl w hw).2
    · exact (hl w hw).2
    · exact (hl w hw).1
  have he : range (bankMap hd h₁ i k) = capSide E b d i := by
    apply Subset.antisymm
    · rintro _ ⟨w, rfl⟩
      exact bank_on_closure hd h₁ E hE b i k hk w
    · intro p hp
      rcases capSide_in_two_banks hd h₁ E i b l hl hp with ⟨hb, h⟩ | ⟨hb, h⟩
      · have hk' : k = false := by simp [k, hb]
        rwa [hk']
      · have hk' : k = true := by cases l <;> simp [k, hb]
        rwa [hk']
  exact ⟨k, (bankMap_embedding hd h₁ i k).toHomeomorph.trans (Homeomorph.setCongr he), fun _ => rfl⟩

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitBankClosure
