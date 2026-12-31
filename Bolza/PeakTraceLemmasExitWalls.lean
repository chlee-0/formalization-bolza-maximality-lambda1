/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Geodesics
public import Bolza.PaperSkeleton.ClosedGeodesics
public import Bolza.PaperSkeleton.Straightening.Carriers
public import Mathlib.Topology.Path
import all Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientWindingSlideConsecutive
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientWindingOrder
import Bolza.PaperSkeleton.MetricPants.AxisSeparation
import Bolza.PaperSkeleton.Straightening.CrosscutLift
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Group

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakTraceLemmasExitWalls

open Set Metric PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.ClosedGeodesics
open PaperSkeleton.Straightening.Carriers PaperSkeleton.Straightening.CrosscutLift
open PaperSkeleton.MetricPants.AxisSeparation
open PaperSkeleton.BersDraft.HyperellipticQuotientWindingOrder
open PaperSkeleton.BersDraft.HyperellipticQuotientWindingSlideConsecutive
open scoped UpperHalfPlane Topology

variable {X : GenusTwo}

private theorem conjugate_nonidentity {g : X.val.group} (hg : g ≠ 1) (i : X.val.group) :
    i * g * i⁻¹ ≠ 1 := by
  intro he
  apply hg
  calc
    g = i⁻¹ * (i * g * i⁻¹) * i := by group
    _ = 1 := by rw [he]; group

/-- A continuous line in the separator preimage cannot leave the
specific cuff lift it meets. A simple cuff has positively separated
distinct lifts. -/
theorem separator_lift_of_connected_line (ξ : SimpleGeodesic X.val)
    {g : X.val.group} (hrep : Represents X.val g ξ.path) (hlen : ξ.length = translationLength X.val g)
    (i : X.val.group) (F : ℝ → ℍ) (hF : Continuous F)
    (hπ : ∀ t, X.val.projection (F t) ∈ range ξ.path) {t₀ : ℝ}
    (ht₀ : F t₀ ∈ carrier (i * g * i⁻¹)) :
    ∀ t, F t ∈ carrier (i * g * i⁻¹) := by
  have hg := nonidentity_of_represents ξ.path ξ.essential hrep
  obtain ⟨a⟩ := axisData_nonempty X.val g hg
  obtain ⟨b⟩ := axisData_nonempty X.val _ (conjugate_nonidentity hg i)
  obtain ⟨r, hr, hsep⟩ := @separated_translates X.val (i * g * i⁻¹) g b
  let S := F ⁻¹' carrier (i * g * i⁻¹)
  have hclosed : IsClosed S := (carrier_closed _).preimage hF
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have hball : F ⁻¹' ball (F t) r ∈ 𝓝 t :=
      hF.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
    apply Filter.mem_of_superset hball
    intro u hu
    change F u ∈ carrier (i * g * i⁻¹)
    obtain ⟨j, hj⟩ := (cuff_preimage ξ a hrep hlen (F u)).mp (hπ u)
    by_cases he : carrier (i * g * i⁻¹) = carrier (j * g * j⁻¹)
    · exact he.symm ▸ hj
    · have hd := disjoint_translates_of_simple ξ hrep i j he
      have hle := hsep j hd (F t) ht (F u) hj
      exact ((mem_ball.mp hu).not_ge ((dist_comm (F t) (F u)) ▸ hle)).elim
  have he : S = univ := (show IsClopen S from ⟨hclosed, hopen⟩).eq_univ ⟨t₀, ht₀⟩
  intro t
  change t ∈ S
  rw [he]
  exact mem_univ t

end Bolza.PeakTraceLemmasExitWalls
