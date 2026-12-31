/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesJordanBanks

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesReturnRegion

open Set Metric Topology TauCeti
open G4TorusSidesJordanBanks

variable {ι κ : Type*}

/-- A pair of compact banks with exactly their two endpoints in common.
The parameters keep the two banks on their original lines. -/
structure ReturnRegion (L : ι → C(ℝ, ℂ)) (M : κ → C(ℝ, ℂ)) where
  i : ι
  j : κ
  s : ℝ
  t : ℝ
  u : ℝ
  v : ℝ
  distinct : s ≠ t
  start : L i s = M j u
  finish : L i t = M j v
  meet : L i '' uIcc s t ∩ M j '' uIcc u v = {L i s, L i t}

namespace ReturnRegion

variable {L : ι → C(ℝ, ℂ)} {M : κ → C(ℝ, ℂ)}

def rim (D : ReturnRegion L M) : Set ℂ := L D.i '' uIcc D.s D.t ∪ M D.j '' uIcc D.u D.v

def region (D : ReturnRegion L M) : Set ℂ := filledHull D.rim

theorem jordan (D : ReturnRegion L M) (hiL : ∀ i, Function.Injective (L i))
    (hiM : ∀ j, Function.Injective (M j)) : IsJordanCurve D.rim :=
  span_union_isJordanCurve _ _ (hiL _) (hiM _) D.distinct D.start D.finish D.meet

theorem region_properties (D : ReturnRegion L M) (hiL : ∀ i, Function.Injective (L i))
    (hiM : ∀ j, Function.Injective (M j)) :
    IsCompact D.region ∧ frontier D.region = D.rim ∧
      Nonempty (PeakTriple.SectorDisk.MarkedDisk D.region D.rim) :=
  filledHull_marked_banks (D.jordan hiL hiM)

def swap (D : ReturnRegion L M) (hiL : ∀ i, Function.Injective (L i)) : ReturnRegion M L where
  i := D.j
  j := D.i
  s := D.u
  t := D.v
  u := D.s
  v := D.t
  distinct := fun he => D.distinct (hiL _ (D.start.trans ((congrArg (M D.j) he).trans D.finish.symm)))
  start := D.start.symm
  finish := D.finish.symm
  meet := by rw [inter_comm, D.meet, D.start, D.finish]

theorem region_swap (D : ReturnRegion L M) (hiL : ∀ i, Function.Injective (L i)) :
    (D.swap hiL).region = D.region :=
  congrArg filledHull (union_comm _ _)

end ReturnRegion

end Bolza.G4TorusSidesReturnRegion
