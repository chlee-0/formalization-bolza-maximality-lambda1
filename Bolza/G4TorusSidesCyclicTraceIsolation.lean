/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesCyclicDeckHits
import Bolza.PaperSkeleton.Straightening.CrosscutLift
import Bolza.PaperSkeleton.Straightening.Simplicity
import Mathlib.Topology.Compactness.LocallyCompact

@[expose] public section
set_option autoImplicit false

namespace Bolza.G4TorusSidesCyclicTraceIsolation

open Set Metric Topology
open PaperSkeleton.Model PaperSkeleton.ClosedGeodesics
open PaperSkeleton.Straightening.CrosscutLift (lift_add_int)
open PaperSkeleton.Straightening.Simplicity (reduce_period)
open G4AmbientBridgeCylinder
open G4TorusSidesCyclicDeckHits (exists_finite_period_transporters)
open scoped UpperHalfPlane

section
variable {X : Surface} {g : X.group} (a : AxisData X g) (G : C(ℝ, ℍ))

/-- The image in the cyclic cylinder of the lifts indexed by `T`. -/
def translatedTraces (T : Set X.group) : Set Cylinder :=
  {z | ∃ k ∈ T, ∃ t : ℝ, cylinderPoint a ((k : ℍ ≃ᵢ ℍ) (G t)) = z}

private theorem point_of_period_transporter (k : X.group) (m n : ℤ) (u : ℝ)
    (hG : ∀ t : ℝ, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t)) :
    cylinderPoint a (((g ^ m * k * g ^ n : X.group) : ℍ ≃ᵢ ℍ) (G u)) =
      cylinderPoint a ((k : ℍ ≃ᵢ ℍ) (G (u + n))) := by
  symm
  apply (cylinderPoint_fibres a _ _).mpr
  refine ⟨m, ?_⟩
  rw [lift_add_int G hG u n, mul_assoc] <;> rfl

/-- Every selected family of translated lifts has compact intersection
with a compact cylinder region. The family need not be finite. -/
theorem isCompact_translatedTraces_inter
    (hG : ∀ t : ℝ, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t))
    (T : Set X.group) {K : Set Cylinder} (hK : IsCompact K) :
    IsCompact (translatedTraces a G T ∩ K) := by
  obtain ⟨B, hB, hhit⟩ := exists_finite_period_transporters a G hG hK
  let B' := {d : X.group | d ∈ B ∧ ∃ k ∈ T, ∃ m n : ℤ, d = g ^ m * k * g ^ n}
  let J (d : X.group) := (fun u : ℝ => cylinderPoint a ((d : ℍ ≃ᵢ ℍ) (G u))) '' Icc (0 : ℝ) 1
  have hJ : ∀ d, IsCompact (J d) := fun d => isCompact_Icc.image
    ((cylinderPoint_openQuotient a).continuous.comp ((d : ℍ ≃ᵢ ℍ).continuous.comp G.continuous))
  have hB' : B'.Finite := hB.subset (fun _ hd => hd.1)
  have he : translatedTraces a G T ∩ K = (⋃ d ∈ B', J d) ∩ K := by
    ext z
    constructor
    · rintro ⟨⟨k, hk, t, rfl⟩, hz⟩
      obtain ⟨u, n, hu, rfl⟩ := reduce_period 0 t
      rw [zero_add] at hu
      have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.le⟩
      obtain ⟨m, hm⟩ := hhit k n u hu' hz
      exact ⟨mem_iUnion₂.mpr ⟨g ^ m * k * g ^ n, ⟨hm, k, hk, m, n, rfl⟩,
        u, hu', point_of_period_transporter a G k m n u hG⟩, hz⟩
    · rintro ⟨hz, hzK⟩
      obtain ⟨d, hd, hzD⟩ := mem_iUnion₂.mp hz
      obtain ⟨u, _, rfl⟩ := hzD
      obtain ⟨k, hk, m, n, rfl⟩ := hd.2
      exact ⟨⟨k, hk, u + n, (point_of_period_transporter a G k m n u hG).symm⟩, hzK⟩
  rw [he]
  exact (hB'.isCompact_biUnion (fun d _ => hJ d)).inter_right hK.isClosed

/-- A point outside all selected translated lifts has a cylinder
neighborhood missing the full selected family. -/
theorem isClosed_translatedTraces
    (hG : ∀ t : ℝ, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t)) (T : Set X.group) :
    IsClosed (translatedTraces a G T) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  letI periodPositive : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  obtain ⟨K, hK, hKz⟩ := exists_compact_mem_nhds z
  have hc := (isCompact_translatedTraces_inter a G hG T hK).isClosed
  have hzc : z ∈ (translatedTraces a G T ∩ K)ᶜ := fun h => hz h.1
  apply Filter.mem_of_superset
    (Filter.inter_mem hKz (hc.isOpen_compl.mem_nhds hzc))
  exact fun _ h hs => h.2 ⟨hs, h.1⟩

end

end Bolza.G4TorusSidesCyclicTraceIsolation
