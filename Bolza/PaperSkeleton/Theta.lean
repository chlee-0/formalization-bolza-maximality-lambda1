/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Geodesics

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.Theta
open Model Constants Geodesics Topology

abbrev Triple := Fin 3 → ℝ
abbrev Lengths := {l : Triple // ∀ i, 0 < l i}

structure Point where
  lengths : Lengths
  ratios : Triple

def twist (p : Point) : Triple := fun i => p.lengths.val i * p.ratios i

def Point.mirror (p : Point) : Point := ⟨p.lengths, fun i => -p.ratios i⟩

/-- Interface for the folded orbifold and its genus-two double cover.
The orbifold, marking and twist deformation constructions are not in this file. -/
structure ThetaFamily where
  surface : Lengths → Triple → GenusTwo
  Orbifold : Type
  folded : Lengths → Triple → Orbifold
  orbifoldIsometric : Orbifold → Orbifold → Prop
  orbifoldLambda : Orbifold → ℝ
  deckIsHyperelliptic : Lengths → Triple → Prop
  isTwistDeformation : Lengths → Triple → Fin 3 → Prop

def atPoint (T : ThetaFamily) (p : Point) : GenusTwo := T.surface p.lengths (twist p)

def permute (l : Lengths) (σ : Equiv.Perm (Fin 3)) : Lengths :=
  ⟨l.val ∘ σ, fun i => l.property (σ i)⟩

/-- A compact topological pair of pants with two open disks removed. -/
def pantsRegion : Set ThinPartFermi.Plane :=
  {p | ‖p‖ ≤ 3 ∧ (1 / 2 : ℝ) ≤ ‖p - (1, 0)‖ ∧ (1 / 2 : ℝ) ≤ ‖p - (-1, 0)‖}

def PantsPieces (X : GenusTwo) (side : Bool → Set X.val.carrier) : Prop :=
  ∀ b, Nonempty (closure (side b) ≃ₜ pantsRegion)

/-- Two pairs of pants meet along the same three cuffs. -/
structure ThetaDecomposition (X : GenusTwo) (l : Lengths) where
  cut : BalancedCut X.val
  three : cut.count = 3
  lengths : ∀ i, (cut.curves (i.cast three.symm)).length = l.val i
  pants : PantsPieces X cut.side

/-- Cuffs and open complementary pieces of a general Bers decomposition.
A self-glued cuff in the dumbbell case can identify two boundary circles
in the ambient closure while the open piece remains a pants interior. -/
structure PantsDecomposition (X : GenusTwo) (l : Lengths) where
  curves : Fin 3 → SimpleGeodesic X.val
  lengths : ∀ i, (curves i).length = l.val i
  disjoint : Pairwise (fun i j => Disjoint (Set.range (curves i).path) (Set.range (curves j).path))
  side : Bool → Set X.val.carrier
  sides_disjoint : Disjoint (side false) (side true)
  openSide : ∀ b, IsOpen (side b)
  connectedSide : ∀ b, IsConnected (side b)
  complement : side false ∪ side true = (⋃ i, Set.range (curves i).path)ᶜ
  pants : ∀ b, Nonempty (side b ≃ₜ interior pantsRegion)

def ThetaModel (T : ThetaFamily) : Prop :=
  (∀ l t, Nonempty (ThetaDecomposition (T.surface l t) l) ∧
    T.deckIsHyperelliptic l t ∧ lambda1 (T.surface l t).val ≤ T.orbifoldLambda (T.folded l t)) ∧
  (∀ X l, Nonempty (ThetaDecomposition X l) →
    ∃ t, Isometric X.val (T.surface l t).val) ∧
  (∀ l t i, T.folded l (fun j => t j + if j = i then l.val i else 0) = T.folded l t ∧
    T.isTwistDeformation l t i) ∧
  (∀ (l : Lengths) (t : Triple) (n : Fin 3 → ℤ),
    Isometric (T.surface l t).val (T.surface l (fun i => t i - (n i : ℝ) * l.val i)).val)

def ThetaSym (T : ThetaFamily) : Prop :=
  ∀ (l : Lengths) (t : Triple) (σ : Equiv.Perm (Fin 3)) (s : ℝ), (s = 1 ∨ s = -1) →
    T.orbifoldIsometric (T.folded l t) (T.folded (permute l σ) (fun i => s * t (σ i))) ∧
    Isometric (T.surface l t).val (T.surface (permute l σ) (fun i => s * t (σ i))).val

theorem mirror_isometric {T : ThetaFamily} (h : ThetaSym T) (p : Point) :
    Isometric (atPoint T p.mirror).val (atPoint T p).val := by
  have hs := (h p.lengths (twist p) (Equiv.refl _) (-1) (Or.inr rfl)).2
  have ht : (fun i => (-1 : ℝ) * twist p ((Equiv.refl _) i)) = twist p.mirror := by
    funext i
    simp [twist, Point.mirror]
  rw [ht] at hs
  exact hs.symm

def bersCap : ℝ := 44458 / 10000

def bersPoly (x : ℝ) : ℝ := 32 * x^5 - 32 * x^4 - 24 * x^3 + 24 * x^2 - 1

/-- Bounded pants decomposition with its theta/dumbbell dual graph case. -/
def ThetaBers (B : ℝ) : Prop :=
  (∃! x : ℝ, 1 < x ∧ bersPoly x = 0) ∧
  1 < Real.cosh (B / 12) ∧ bersPoly (Real.cosh (B / 12)) = 0 ∧ B < bersCap ∧
  ∀ X : GenusTwo, ∃ l : Lengths, (∀ i, l.val i ≤ B) ∧
    (Nonempty (ThetaDecomposition X l) ∨
      Nonempty (PantsDecomposition X l) ∧
        ∃ c : BalancedCut X.val, c.count = 1 ∧ ∃ i, c.total = l.val i)

def Bounded (B : ℝ) (p : Point) : Prop :=
  Monotone p.lengths.val ∧
  (∀ i, epsilon < p.lengths.val i ∧ p.lengths.val i ≤ B) ∧
  ∀ i, -(1 / 2 : ℝ) ≤ p.ratios i ∧ p.ratios i ≤ 1 / 2

def ThetaReduction (T : ThetaFamily) (B : ℝ) : Prop :=
  B < bersCap ∧ ∀ X : GenusTwo, threshold ≤ lambda1 X.val →
    ∃ p : Point, Bounded B p ∧ Isometric X.val (atPoint T p).val

end Bolza.PaperSkeleton.Theta
