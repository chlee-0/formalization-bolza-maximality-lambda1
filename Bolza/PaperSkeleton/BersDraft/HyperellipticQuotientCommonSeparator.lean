/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientLemmaU
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffUniqueness
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffSideExchange
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffComponents
import Bolza.PaperSkeleton.ClosedGeodesicsLoops

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCommonSeparator

open Set Topology Model Geodesics ClosedGeodesicsLoops Hyperelliptic HyperellipticQuotientBasic
open HyperellipticQuotientSingleCuff HyperellipticQuotientCuffComponents
open HyperellipticQuotientCuffSideExchange HyperellipticQuotientCuffUniqueness HyperellipticQuotientLemmaU

variable {X : GenusTwo}

/-- A half-turn at a cuff point would exchange the complementary
components of a separating cuff. The involution has a fixed point
off the cuff, so no such half-turn can be centered on it. -/
theorem invariant_separating_fixedFree (h : Hyperelliptic X) (c : SimpleGeodesic X.val)
    (hsep : ¬ IsPreconnected (range c.path)ᶜ)
    (hi : h.ι '' range c.path = range c.path) :
    Disjoint (fixedPoints h) (range c.path) := by
  apply disjoint_left.mpr
  intro p hpf hpc
  obtain ⟨A⟩ := exists_cuffStrip c
  obtain ⟨x, hx, hfx⟩ := exists_exchanged_strip_point h c A ⟨p, hpf, hpc⟩
  obtain ⟨q, hqf, hqc⟩ := exists_fixed_off_cuff h c
  letI localSurface : LocallyConnectedSpace X.val.carrier :=
    ChartedSpace.locallyConnectedSpace ThinPartFermi.Plane X.val.carrier
  letI connectedSurface : ConnectedSpace X.val.carrier :=
    (projection_surjective X.val).connectedSpace (projection_continuous X.val)
  have hK : IsClosed (range c.path) := (isCompact_range c.path.continuous).isClosed
  have hc : Continuous (fun w : X.val.carrier => h.ι w) :=
    @Isometry.continuous _ _ (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric X.val)
      (fun w : X.val.carrier => h.ι w) h.ι_isometry
  have hm : MapsTo (fun w : X.val.carrier => h.ι w) (range c.path)ᶜ (range c.path)ᶜ := by
    intro w hw hhw
    have he : h.ι w ∈ h.ι '' range c.path := by rwa [hi]
    obtain ⟨y, hy, heq⟩ := he
    have hwy : y = w := h.ι.injective heq
    exact hw (hwy ▸ hy)
  have hno := no_fixed_of_exchanged_sides hK ⟨c.path 0, mem_range_self _⟩
    (stripTube_open A) (trace_subset_stripTube A) (by
      simpa only [union_comm] using stripTube_compl_subset A)
    (stripSide_connected A true) (stripSide_connected A false)
    (stripSide_subset_compl A true) (stripSide_subset_compl A false)
    hsep (fun w => h.ι w) hc h.ι_invol hm hx hfx
  exact hno q hqc hqf

/-- Lemma U for the actual common invariant separating geodesic. -/
theorem lemmaU (X : GenusTwo) : LemmaU X := by
  intro h k c hsep hh hk
  exact involutions_eq_of_invariant_fixedFree_cuff h k c hh hk
    (invariant_separating_fixedFree h c hsep hh) (invariant_separating_fixedFree k c hsep hk)

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCommonSeparator
