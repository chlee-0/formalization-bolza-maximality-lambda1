/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalNormalizedSectorSource
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Constructions.SumProd

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalSectorMapFactor

open Set Topology
open CutMeshPlanarNormalNormalizedSectorSource

/-- A continuous chamber patch map descends to its normalized source
when its prescribed inner angular identifications hold. The full range
and the values at every original parameter are retained. -/
theorem exists_normalizedSectorMap {Y : Type} [TopologicalSpace Y]
    (g : unitInterval → unitInterval) (hg : Continuous g) (hm : Monotone g)
    (capped : Bool) (f : unitInterval × unitInterval → Y) (hf : Continuous f)
    (h0 : ∀ u v, (capped = false ∨ g u = g v) → f (0, u) = f (0, v)) :
    ∃ G : NormalizedSectorSource capped g → Y, Continuous G ∧ range G = range f ∧
      ∀ t u, G (normalizedSectorParameter g hm capped t u) = f (t, u) := by
  let Q : C(unitInterval × unitInterval, NormalizedSectorSource capped g) :=
    ⟨fun z => normalizedSectorParameter g hm capped z.1 z.2,
      normalizedSectorParameter_continuous g hg hm capped⟩
  have hQs : Function.Surjective Q := normalizedSectorParameter_surjective g hg hm capped
  have hquot : IsQuotientMap Q := Q.continuous.isClosedMap.isQuotientMap Q.continuous hQs
  let V : C(unitInterval × unitInterval, Y) := ⟨f, hf⟩
  have hfib : Function.FactorsThrough V Q := by
    intro x y h
    obtain ⟨t, u⟩ := x
    obtain ⟨s, v⟩ := y
    rcases (normalizedSectorParameter_fibre g hm capped t u s v).mp h with
      ⟨rfl, ⟨rfl, hh⟩ | ⟨_, rfl⟩⟩
    · exact h0 u v hh
    · rfl
  let G := IsQuotientMap.lift (f := Q) hquot V hfib
  have hG (z : unitInterval × unitInterval) : G (Q z) = f z :=
    DFunLike.congr_fun (IsQuotientMap.lift_comp (f := Q) hquot V hfib) z
  refine ⟨G, G.continuous, ?_, fun t u => hG (t, u)⟩
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := hQs x
    exact ⟨z, (hG z).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨Q z, hG z⟩

end Bolza.CutMeshPlanarNormalSectorMapFactor
