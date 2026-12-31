/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.LoopLength
public import Bolza.PaperSkeleton.BersDraft.FiniteTraces.Realization
public import Bolza.PaperSkeleton.Straightening.MixedStraightening
public import Bolza.PaperSkeleton.Straightening.Disjointness

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusOneHoledTrial

open Set PaperSkeleton.Model PaperSkeleton.Geodesics PaperSkeleton.ClosedGeodesics
open PaperSkeleton.ClosedGeodesicsHomotopy
open PaperSkeleton.Straightening.CrosscutBridge PaperSkeleton.Straightening.AnnulusPrimitivity
open PaperSkeleton.Straightening.SimpleGeodesics PaperSkeleton.Straightening.Simplicity
open PaperSkeleton.Straightening.MixedStraightening PaperSkeleton.Straightening.Disjointness
open PaperSkeleton.BersDraft.FiniteTraces.Realization PaperSkeleton.BersDraft.LoopLength

/-- Tighten an essential embedded loop in its oriented free class. -/
theorem straighten (X : Surface) {x : X.carrier} (p : Path x x)
    (he : ¬ p.Homotopic (Path.refl x)) (hs : InjOn p {t : unitInterval | (t : ℝ) < 1}) :
    ∃ c : SimpleGeodesic X, FreeHomotopic X p c.path := by
  obtain ⟨g, hrep, hcross⟩ := exists_represents_no_crossing X p he hs
  have hpr := primitive_of_embedded p he hs hrep
  obtain ⟨c, hc, _⟩ := exists_simpleGeodesic_of_primitive_non_crossing X g hpr hcross
  exact ⟨c, (represents_iff_freeHomotopic X g hpr.1 p c.path hrep).mp hc⟩

/-- The specified cuff is retained. Essentiality and distinctness from both
orientations of the cuff are needed even for piecewise-geodesic trial loops. -/
theorem straighten_disjoint (X : Surface) (c₀ : SimpleGeodesic X) {x : X.carrier}
    (p : Path x x) (he : ¬ p.Homotopic (Path.refl x))
    (hs : InjOn p {t : unitInterval | (t : ℝ) < 1})
    (hd : Disjoint (range p) (range c₀.path))
    (hne : ¬ (FreeHomotopic X p c₀.path ∨ FreeHomotopic X p c₀.path.symm)) :
    ∃ c : SimpleGeodesic X, FreeHomotopic X p c.path ∧
      Disjoint (range c.path) (range c₀.path) ∧ ENNReal.ofReal c.length ≤ variation X p := by
  obtain ⟨g, hrep, hcross⟩ := exists_represents_no_crossing X p he hs
  have hpr := primitive_of_embedded p he hs hrep
  obtain ⟨k, hk, _, hkrep, hklen⟩ := simpleGeodesic_class X c₀
  obtain ⟨c, hc, hlen⟩ := exists_simpleGeodesic_of_primitive_non_crossing X g hpr hcross
  obtain ⟨hcross', hcarrier⟩ :=
    mixed_conditions_of_disjoint_embedded p c₀.path he c₀.essential hs c₀.simple hd hne hrep hkrep
  have hdis :=
    (simpleGeodesics_disjoint_iff c c₀ hpr.1 hk.1 hc hkrep hlen hklen).mpr ⟨hcarrier, hcross'⟩
  have hh := (represents_iff_freeHomotopic X g hpr.1 p c.path hrep).mp hc
  refine ⟨c, hh, ?_, simpleGeodesic_length_le_variation_of_freeHomotopic X c p hh.symm⟩
  simpa only [← path_range_eq_periodic_range c, ← path_range_eq_periodic_range c₀] using hdis

/-- The trial and tightened curve can also be compared in real lengths when
the intrinsic variation has a given finite upper bound. -/
theorem straighten_disjoint_of_variation_le (X : Surface) (c₀ : SimpleGeodesic X)
    {x : X.carrier} (p : Path x x) (he : ¬ p.Homotopic (Path.refl x))
    (hs : InjOn p {t : unitInterval | (t : ℝ) < 1})
    (hd : Disjoint (range p) (range c₀.path))
    (hne : ¬ (FreeHomotopic X p c₀.path ∨ FreeHomotopic X p c₀.path.symm))
    {L : ℝ} (hL : 0 ≤ L) (hv : variation X p ≤ ENNReal.ofReal L) :
    ∃ c : SimpleGeodesic X, FreeHomotopic X p c.path ∧
      Disjoint (range c.path) (range c₀.path) ∧ c.length ≤ L := by
  obtain ⟨c, hc, hdis, hlen⟩ := straighten_disjoint X c₀ p he hs hd hne
  exact ⟨c, hc, hdis, (ENNReal.ofReal_le_ofReal_iff hL).mp (hlen.trans hv)⟩

end Bolza.TorusOneHoledTrial
