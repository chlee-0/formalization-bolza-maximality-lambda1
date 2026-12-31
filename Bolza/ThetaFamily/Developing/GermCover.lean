/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Developing.GermSeparation
public import Bolza.ThetaFamily.Developing.BallCoords
public import Bolza.ThetaFamily.Developing.UniformSections
public import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.Developing.GermCover

open scoped UpperHalfPlane MatrixGroups
open Filter Set Metric Topology
open ThetaFamily.MobiusAtlas
open ThetaFamily.Developing.Germs
open ThetaFamily.Developing.GermSeparation
open ThetaFamily.Developing.UniformCharts
open ThetaFamily.Developing.BallCoords
open ThetaFamily.Developing.UniformSections
open ThinPartUniformizingAction (nativeSL2)

universe u v
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
variable (A : MobiusAtlas.{u, v} X)

/-- A chart and a positive germ at its center give a whole sheet of the
evaluation map over the corresponding native ball. -/
theorem eval_ball_section {r : ℝ} (hr : 0 < r) (e : Germs A)
    (c : BallChart A (base A e) r) :
    ∃ (a : SL(2, ℝ)) (s : ball (eval A e) r → Germs A),
      Continuous s ∧ range s ∈ 𝓝 e ∧ s ⟨eval A e, mem_ball_self hr⟩ = e ∧
      (∀ y, eval A (s y) = y.val) ∧
      (∀ y, base A (s y) ∈ atlasBall A (base A e) r ∧
        nativeSL2 a (A.chart c.index (base A (s y))) = y.val) := by
  have hx := base_mem_atlasBall A (base A e) hr
  obtain ⟨a, ha⟩ := exists_mark A e c.index (c.subset_dom hx)
  have hz : eval A e = nativeSL2 a (A.chart c.index (base A e)) :=
    (congrArg (eval A) ha).trans (eval_mark A _ _ _)
  let b := ballCoords A c a
  let inc : atlasBall A (base A e) r → A.dom c.index := Set.inclusion c.subset_dom
  have hic : Continuous inc := continuous_subtype_val.subtype_mk _
  rw [hz]
  let s := mark A c.index a ∘ inc ∘ b.symm
  have hcoord (y : ball (nativeSL2 a (A.chart c.index (base A e))) r) :
      nativeSL2 a (A.chart c.index (base A (s y))) = y.val :=
    (ballCoords_apply A c a (b.symm y)).symm.trans
      (congrArg Subtype.val (b.apply_symm_apply y))
  have hcenter : s (b ⟨_, hx⟩) = e := by
    change mark A c.index a (inc (b.symm (b ⟨_, hx⟩))) = e
    rw [b.symm_apply_apply]
    exact ha.symm
  refine ⟨a, s, (continuous_mark A _ _).comp (hic.comp b.symm.continuous), ?_, ?_,
    fun y => (eval_mark A _ _ _).trans (hcoord y),
    fun y => ⟨(b.symm y).property, hcoord y⟩⟩
  · have hopen : IsOpen (range s) := by
      have hio : IsOpen (range inc) := by
        have he : range inc = Subtype.val ⁻¹' atlasBall A (base A e) r := by
          ext p
          exact ⟨fun ⟨y, he⟩ => by
            change p.val ∈ atlasBall A (base A e) r
            rw [← congrArg Subtype.val he]
            exact y.property,
            fun hp => ⟨⟨p.val, hp⟩, Subtype.ext rfl⟩⟩
        rw [he]
        exact (isOpen_atlasBall A _ _).preimage continuous_subtype_val
      have he : range s = mark A c.index a '' range inc := by
        rw [show s = (mark A c.index a ∘ inc) ∘ b.symm from rfl,
          b.symm.surjective.range_comp, range_comp]
      rw [he]
      exact isOpenMap_mark A _ _ _ hio
    exact hopen.mem_nhds ⟨b ⟨_, hx⟩, hcenter⟩
  · have he : (⟨_, mem_ball_self hr⟩ :
        ball (nativeSL2 a (A.chart c.index (base A e))) r) = b ⟨_, hx⟩ :=
      Subtype.ext (ballCoords_apply A c a ⟨_, hx⟩).symm
    exact (congrArg s he).trans hcenter

/-- Compactness and the uniform atlas balls allow positive germs to
continue along every path in the model plane. -/
theorem eval_covering [CompactSpace X] : IsCoveringMap (eval A) := by
  obtain ⟨r, hr, hc⟩ := exists_uniform_ballChart A
  apply covering_of_ball_sections (continuous_eval A) hr
  intro e
  obtain ⟨c⟩ := hc (base A e)
  obtain ⟨_, s, hsc, hsn, _, hps, _⟩ := eval_ball_section A hr e c
  exact ⟨s, hsc, hsn, hps⟩

/-- The identity of the simply connected model plane lifts through germ
evaluation, starting at any chosen germ. -/
theorem exists_development [CompactSpace X] (e : Germs A) :
    ∃ F : C(ℍ, Germs A), F (eval A e) = e ∧ eval A ∘ F = id := by
  obtain ⟨F, hF, _⟩ := (eval_covering A).existsUnique_continuousMap_lifts
    (ContinuousMap.id ℍ) (eval A e) e rfl
  exact ⟨F, hF⟩

end Bolza.ThetaFamily.Developing.GermCover
