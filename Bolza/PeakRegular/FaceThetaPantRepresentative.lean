/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PeakRegular.FacePantOrbit
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaMarkedSide
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientOpen

noncomputable section
set_option autoImplicit false

namespace Bolza.PeakRegular.FaceThetaPantRepresentative

open Set Topology PaperSkeleton.Model PaperSkeleton.Theta
open PaperSkeleton.BersDraft.Hyperelliptic
open PaperSkeleton.BersDraft.HyperellipticQuotientBasic
open PaperSkeleton.BersDraft.HyperellipticQuotientOpen
open PaperSkeleton.BersDraft.HyperellipticQuotientThetaMarkedSide
open PaperSkeleton.MetricPants.ActualCollars PaperSkeleton.BersDraft.Incidence
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open HyperbolicPants.Gluing
open Bolza.PeakRegular.FacePantOrbit

variable {X : GenusTwo} {l : Lengths} {P : PantsDecomposition X l}
variable {A : Collars P} {h : Hyperelliptic X}

theorem closed_pant_eq (A : Collars P) (hm : ∀ i, Mixed A i) (b : Bool) :
    closure (P.side b) = P.side b ∪ (⋃ i, range (P.curves i).path) := by
  rw [closure_eq_interior_union_frontier, (P.openSide b).interior_eq, theta_side_frontier A hm b]

/-- Use one closed pant as representatives for the whole quotient. -/
def nativePantMap (M : MarkedSide A false) (h : Hyperelliptic X) :
    Pants (thetaHexagon l) → Space h := project h ∘ M.map

theorem nativePantMap_continuous (M : MarkedSide A false) (h : Hyperelliptic X) :
    Continuous (nativePantMap M h) :=
  (project_continuous h).comp M.embedding.continuous

theorem nativePantMap_surjective (M : MarkedSide A false) (hm : ∀ i, Mixed A i)
    (hs : ∀ b, h.ι '' P.side b = P.side (!b)) : Function.Surjective (nativePantMap M h) := by
  exact pant_orbit_surjective (P := P) M.map (M.image.trans (closed_pant_eq A hm false)) hs

/-- Distinct orbit-related addresses in the single pant lie on its cuffs. -/
theorem cuff_of_pant_orbit (M : MarkedSide A false) (hm : ∀ i, Mixed A i)
    (hs : ∀ b, h.ι '' P.side b = P.side (!b))
    {p q : Pants (thetaHexagon l)} (he : M.map q = h.ι (M.map p)) :
    ∃ i, M.map p ∈ range (P.curves i).path := by
  have hr : range M.map = P.side false ∪ (⋃ i, range (P.curves i).path) :=
    M.image.trans (closed_pant_eq A hm false)
  exact cuff_of_closed_pant_orbit hs (hr ▸ mem_range_self p) (hr ▸ mem_range_self q) he

end Bolza.PeakRegular.FaceThetaPantRepresentative
