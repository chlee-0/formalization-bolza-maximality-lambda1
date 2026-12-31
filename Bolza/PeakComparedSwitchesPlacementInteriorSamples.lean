/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PeakComparedSwitchesHexagonInterior
import Bolza.ThetaFamily.DoubleAtlasOverlapDisk

noncomputable section
set_option autoImplicit false

namespace Bolza.PeakComparedSwitchesPlacementInteriorSamples

open Set Topology
open PeakComparedSwitchesHexagonInterior
open ThetaFamily.DoubleAtlasOverlapDisk (complex_disk_in)
open scoped UpperHalfPlane

/-- Interior sampling supplies a connected domain and two distinct
sample points for analytic continuation. -/
theorem hexagon_interior_nontrivial (H : HyperbolicPolygons.Hexagon.RightAngledHexagon) :
    Nontrivial (hexagonInterior H) := by
  obtain ⟨p, hp⟩ := (hexagonInterior_connected H).1
  let p₀ : hexagonInterior H := ⟨p, hp⟩
  have hsub := (hexagonInterior_open H).isOpenEmbedding_subtypeVal
  obtain ⟨e, he, _, _⟩ := complex_disk_in hsub isOpen_univ (mem_univ p₀)
  exact nontrivial_of_ne (e 0) (e 1) (fun h => zero_ne_one (he.injective h))

end Bolza.PeakComparedSwitchesPlacementInteriorSamples
