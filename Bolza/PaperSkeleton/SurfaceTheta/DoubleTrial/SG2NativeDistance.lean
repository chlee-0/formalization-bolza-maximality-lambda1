/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Model
import Mathlib.Topology.UnitInterval

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.SG2NativeDistance

open PaperSkeleton.Model (Surface intrinsicPseudoMetric Isometric)
open ThinPartFermi (Plane)
open Set Topology
open scoped Bundle ContDiff ENNReal Manifold

local notation "P" => 𝓘(ℝ, Plane)

/-- On a full open neighborhood of each point the map preserves the intrinsic
edistance of every pair. At a cuff this includes pairs on opposite sides and
pairs with an endpoint on the cuff. The distances are those of the uncut
surfaces. For a homeomorphism the image neighborhood gives the inverse law. -/
def LocallyIntrinsicIsometric (X Y : Surface) (f : X.carrier → Y.carrier) : Prop :=
  ∀ x, ∃ U : Set X.carrier, IsOpen U ∧ x ∈ U ∧
    ∀ p ∈ U, ∀ q ∈ U,
      @edist Y.carrier (intrinsicPseudoMetric Y).toEDist (f p) (f q) =
        @edist X.carrier (intrinsicPseudoMetric X).toEDist p q

private theorem locallyIntrinsicIsometric_symm {X Y : Surface}
    (f : X.carrier ≃ₜ Y.carrier) (hf : LocallyIntrinsicIsometric X Y f) :
    LocallyIntrinsicIsometric Y X f.symm := by
  intro y
  obtain ⟨U, hU, hy, hEq⟩ := hf (f.symm y)
  refine ⟨f '' U, f.isOpenMap U hU, ⟨f.symm y, hy, f.apply_symm_apply y⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  simpa only [f.symm_apply_apply] using (hEq p hp q hq).symm

private theorem image_edist_le_pathELength {X Y : Surface}
    (f : X.carrier → Y.carrier) (hf : LocallyIntrinsicIsometric X Y f)
    (γ : ℝ → X.carrier) (hγ : ContMDiff 𝓘(ℝ, ℝ) P 1 γ) :
    @edist Y.carrier (intrinsicPseudoMetric Y).toEDist (f (γ 0)) (f (γ 1)) ≤
      Manifold.pathELength P γ 0 1 := by
  let dY := @edist Y.carrier (intrinsicPseudoMetric Y).toEDist
  let g : unitInterval → X.carrier := fun t => γ (t : ℝ)
  have hg : Continuous g := hγ.continuous.comp continuous_subtype_val
  unfold LocallyIntrinsicIsometric at hf
  choose U hU hmem hEq using hf
  let V (t : unitInterval) : Set unitInterval := g ⁻¹' U (g t)
  have hcover : (univ : Set unitInterval) ⊆ ⋃ t, V t :=
    fun t _ => mem_iUnion.mpr ⟨t, hmem (g t)⟩
  obtain ⟨s, hs₀, hs, ⟨n, hn⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := V)
      (fun t => (hU (g t)).preimage hg) hcover
  have hstep (k : ℕ) : dY (f (g (s k))) (f (g (s (k + 1)))) ≤
      Manifold.pathELength P γ (s k) (s (k + 1)) := by
    obtain ⟨j, hj⟩ := hsub k
    have hk := hs (Nat.le_succ k)
    calc
      _ = @edist X.carrier (intrinsicPseudoMetric X).toEDist (g (s k)) (g (s (k + 1))) :=
        hEq (g j) _ (hj ⟨le_rfl, hk⟩) _ (hj ⟨hk, le_rfl⟩)
      _ ≤ _ := by
        change Manifold.riemannianEDist P (γ (s k)) (γ (s (k + 1))) ≤ _
        exact Manifold.riemannianEDist_le_pathELength hγ.contMDiffOn rfl rfl hk
  have hsum (k : ℕ) : dY (f (g (s 0))) (f (g (s k))) ≤
      Manifold.pathELength P γ (s 0) (s k) := by
    induction k with
    | zero =>
      simp only [dY, (intrinsicPseudoMetric Y).edist_self, Manifold.pathELength_self, le_refl]
    | succ k ih =>
      calc
        _ ≤ dY (f (g (s 0))) (f (g (s k))) + dY (f (g (s k))) (f (g (s (k + 1)))) :=
          (intrinsicPseudoMetric Y).edist_triangle _ _ _
        _ ≤ Manifold.pathELength P γ (s 0) (s k) +
            Manifold.pathELength P γ (s k) (s (k + 1)) := add_le_add ih (hstep k)
        _ = _ := Manifold.pathELength_add (hs (Nat.zero_le k)) (hs (Nat.le_succ k))
  have hend := hsum n
  rw [hs₀, hn n le_rfl] at hend
  exact hend

private theorem edist_map_le {X Y : Surface} (f : X.carrier → Y.carrier)
    (hf : LocallyIntrinsicIsometric X Y f) (x y : X.carrier) :
    @edist Y.carrier (intrinsicPseudoMetric Y).toEDist (f x) (f y) ≤
      @edist X.carrier (intrinsicPseudoMetric X).toEDist x y := by
  apply le_of_forall_gt
  intro r hr
  have hr' : Manifold.riemannianEDist P x y < r := hr
  obtain ⟨γ, h₀, h₁, hγ, hL, _, _⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hr' zero_lt_one
  have h := (image_edist_le_pathELength f hf γ hγ).trans_lt hL
  simpa only [h₀, h₁] using h

/-- Subdivision of arbitrarily short source paths controls image distance.
The same argument on inverse images gives the opposite bound. -/
theorem intrinsic_edist_eq {X Y : Surface} (f : X.carrier ≃ₜ Y.carrier)
    (hf : LocallyIntrinsicIsometric X Y f) (x y : X.carrier) :
    @edist Y.carrier (intrinsicPseudoMetric Y).toEDist (f x) (f y) =
      @edist X.carrier (intrinsicPseudoMetric X).toEDist x y := by
  apply le_antisymm (edist_map_le f hf x y)
  simpa only [f.symm_apply_apply] using
    edist_map_le f.symm (locallyIntrinsicIsometric_symm f hf) (f x) (f y)

theorem isometric_of_locallyIntrinsicIsometric {X Y : Surface}
    (f : X.carrier ≃ₜ Y.carrier) (hf : LocallyIntrinsicIsometric X Y f) :
    Isometric X Y :=
  ⟨@IsometryEquiv.mk _ _ (intrinsicPseudoMetric X) (intrinsicPseudoMetric Y)
    f.toEquiv (intrinsic_edist_eq f hf)⟩

end Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.SG2NativeDistance
