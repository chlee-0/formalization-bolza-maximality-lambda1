/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import TauCeti.Topology.Covering.LocalSection

@[expose] public section

namespace Bolza.ThetaFamily.Developing.UniformSections

open Function Set Metric Topology

/-- The uniform-section criterion in metric coordinates with sections
defined on the ball subtype. -/
theorem covering_of_ball_sections {E Y : Type*} [TopologicalSpace E] [T2Space E]
    [PseudoMetricSpace Y] [LocallyConnectedSpace Y] {p : E → Y}
    (hp : Continuous p) {r : ℝ} (hr : 0 < r)
    (hs : ∀ e, ∃ s : ball (p e) r → E, Continuous s ∧ range s ∈ 𝓝 e ∧
      ∀ y, p (s y) = y.val) : IsCoveringMap p := by
  classical
  apply IsCoveringMap.of_forall_exists_section hp (T2Space.isSeparatedMap p)
    (Metric.dist_mem_uniformity hr)
  intro e
  have hb : SetRel.ball {q : Y × Y | dist q.1 q.2 < r} (p e) = ball (p e) r := by
    ext y
    simp [SetRel.mem_ball, Metric.mem_ball, dist_comm]
  rw [hb]
  obtain ⟨s, hsc, hsn, hps⟩ := hs e
  let f : Y → E := extend Subtype.val s (fun _ => e)
  have hf (y : ball (p e) r) : f y.val = s y :=
    Subtype.val_injective.extend_apply s _ y
  refine ⟨f, ?_, ?_, fun y hy => ?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    have he : (ball (p e) r).domRestrict f = s := funext hf
    rwa [he]
  · have he : f '' ball (p e) r = range s := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, hz⟩, (hf ⟨z, hz⟩).symm⟩
      · rintro ⟨z, rfl⟩
        exact ⟨z.val, z.property, hf z⟩
    rwa [he]
  · exact (congrArg p (hf ⟨y, hy⟩)).trans (hps ⟨y, hy⟩)

end Bolza.ThetaFamily.Developing.UniformSections
