/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesSewBands
public import Bolza.G4TorusSidesAnnularMove
public import Bolza.G4AnnulusRadial
public import Bolza.HyperellipticQuotientG9SeparatorNeighborhood
import Mathlib.Tactic.NormNum

@[expose] public section
set_option autoImplicit false

namespace Bolza.G4TorusSidesEnlargedAnnulus

open Set PaperSkeleton.Model PaperSkeleton.Geodesics
open G4TorusSidesAnnulusBank G4TorusSidesBandHeight
open G4TorusSidesSewBands (sew_bands)

private theorem height_upper_one : height true 1 = 1 := by
  apply Subtype.ext
  change ((1 : ℝ) + 1) / 2 = 1
  norm_num

private theorem union_inter_outer {Y : Type*} {A B R : Set Y}
    (hd : Disjoint A R) : (A ∪ B) ∩ R = B ∩ R := by
  rw [union_inter_distrib_right, hd.inter_eq, empty_union]

/-- Sew the exterior half collars to the bridge annulus. The two
original end circles now occur at interior levels of the enlarged
annulus. All three charts lie in the actual surface. -/
theorem exists_enlarged_annulus {X : Surface} {L A R : Set X.carrier}
    (C : unitInterval × UnitAddCircle ≃ₜ L) (E : unitInterval × UnitAddCircle ≃ₜ A)
    (D : unitInterval × UnitAddCircle ≃ₜ R)
    (h₀ : L ∩ A = level E 0) (h₁ : A ∩ R = level E 1)
    (hL : level C 1 = level E 0) (hR : level D 0 = level E 1)
    (hd : Disjoint L R) :
    ∃ F : unitInterval × UnitAddCircle ≃ₜ ((L ∪ A) ∪ R : Set X.carrier),
      level F (height false (height false 1)) = level E 0 ∧
      level F (height false 1) = level E 1 := by
  obtain ⟨G, hg₀, hg₁⟩ := sew_bands C E (h₀.trans hL.symm) h₀
  have htop := hg₁ 1
  rw [height_upper_one] at htop
  have hj : (L ∪ A) ∩ R = level E 1 := (union_inter_outer hd).trans h₁
  obtain ⟨F, hf₀, _⟩ := sew_bands G D (hj.trans htop.symm) (hj.trans hR.symm)
  exact ⟨F, (hf₀ _).trans ((hg₀ 1).trans hL), (hf₀ 1).trans htop⟩

/-- The ambient step for the marked annular bridge. Its two exterior
half collars may be given independently, with only trace matching at
the seams. The move is the identity outside their union with the bridge. -/
theorem ambient_straightening_of_bridge {X : GenusTwo} {x : X.val.carrier}
    (p : Path x x) (ξ : SimpleGeodesic X.val) {L A R : Set X.val.carrier}
    (C : unitInterval × UnitAddCircle ≃ₜ L) (E : unitInterval × UnitAddCircle ≃ₜ A)
    (D : unitInterval × UnitAddCircle ≃ₜ R)
    (h₀ : L ∩ A = range p) (h₁ : A ∩ R = range ξ.path)
    (hp : level C 1 = range p) (hξ : level D 0 = range ξ.path)
    (hE₀ : level E 0 = range p) (hE₁ : level E 1 = range ξ.path)
    (hd : Disjoint L R) :
    ∃ F : X.val.carrier ≃ₜ X.val.carrier, F '' range p = range ξ.path ∧
      ∀ y ∉ (L ∪ A) ∪ R, F y = y := by
  obtain ⟨G, hg₀, hg₁⟩ := exists_enlarged_annulus C E D
    (h₀.trans hE₀.symm) (h₁.trans hE₁.symm) (hp.trans hE₀.symm) (hξ.trans hE₁.symm) hd
  let s := height false (height false 1)
  let t := height false 1
  have hs₀ : 0 < (s : ℝ) := by change (0 : ℝ) < ((1 + 0) / 2 + 0) / 2; norm_num
  have hs₁ : (s : ℝ) < 1 := by change ((1 + 0) / 2 + 0) / 2 < (1 : ℝ); norm_num
  have ht₀ : 0 < (t : ℝ) := by change (0 : ℝ) < (1 + 0) / 2; norm_num
  have ht₁ : (t : ℝ) < 1 := by change (1 + 0) / 2 < (1 : ℝ); norm_num
  letI positiveCirclePeriod : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have hclosed : IsClosed ((L ∪ A) ∪ R) := by
    have he : range ((Subtype.val : ((L ∪ A) ∪ R : Set X.val.carrier) → X.val.carrier) ∘ G) =
        (L ∪ A) ∪ R := by
      rw [G.surjective.range_comp, Subtype.range_val]
    rw [← he]
    exact (isCompact_range (continuous_subtypeVal.comp G.continuous)).isClosed
  obtain ⟨F, htrace, hfix⟩ := G4TorusSidesAnnularMove.ambient_move_of_annular_levels hclosed G
    (fun z hz => (G4AnnulusRadial.mem_frontier_iff_on_bank (X := X.val) hclosed G z).mp hz)
    s t hs₀ hs₁ ht₀ ht₁
  change F '' level G (height false (height false 1)) =
    level G (height false 1) at htrace
  rw [hg₀, hg₁, hE₀, hE₁] at htrace
  exact ⟨F, htrace, hfix⟩

end Bolza.G4TorusSidesEnlargedAnnulus
