/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.SG2NativeDistance
import Mathlib.Topology.Order.Monotone

/-!
Centred distance comparisons along smooth paths, for Fenchel–Nielsen coordinates.
This supplies the metric step for the sewing route to the theta model.
The sewn homeomorphism and the comparisons on its closed pieces are inputs here.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.FNDraft.Radial

open Model (Surface intrinsicPseudoMetric Isometric)
open ThinPartFermi (Plane)
open Set Topology
open scoped Bundle ContDiff ENNReal Manifold

local notation "P" => 𝓘(ℝ, Plane)

/-- At the supremum of the reachable times, use the neighbourhood of the right
endpoint to reach the supremum. Use the same neighbourhood to extend from it. -/
theorem reach_one (A : ℝ → Prop) (h0 : A 0)
    (step : ∀ c : ℝ, ∃ U : Set ℝ, IsOpen U ∧ c ∈ U ∧
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → (a = c ∧ b ∈ U ∨ b = c ∧ a ∈ U) → A a → A b) :
    A 1 := by
  let T := {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ A s}
  have hz : (0 : ℝ) ∈ T := ⟨⟨le_rfl, zero_le_one⟩, h0⟩
  have hn : T.Nonempty := ⟨0, hz⟩
  have hb : BddAbove T := ⟨1, fun _ h => h.1.2⟩
  let c := sSup T
  have hc0 : 0 ≤ c := le_csSup hb hz
  have hc1 : c ≤ 1 := csSup_le hn (fun _ h => h.1.2)
  obtain ⟨U, hU, hcu, hstep⟩ := step c
  have hc : c ∈ closure T := csSup_mem_closure hn hb
  obtain ⟨a, hau, ha⟩ := mem_closure_iff.mp hc U hU hcu
  have hac : a ≤ c := le_csSup hb ha
  have hAc : A c := hstep a c ha.1.1 hac (Or.inr ⟨rfl, hau⟩) ha.2
  have heq : c = 1 := by
    apply eq_of_le_of_not_lt hc1
    intro hlt
    obtain ⟨u, v, huv, huvU⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hcu)
    obtain ⟨b, hcb, hbm⟩ := exists_between (lt_min huv.2 hlt)
    have hbu : b ∈ U := huvU ⟨huv.1.trans hcb, hbm.trans_le (min_le_left _ _)⟩
    have hAb := hstep c b hc0 hcb.le (Or.inl ⟨rfl, hbu⟩) hAc
    have hbt : b ∈ T :=
      ⟨⟨hc0.trans hcb.le, hbm.le.trans (min_le_right _ _)⟩, hAb⟩
    exact hcb.not_ge (le_csSup hb hbt)
  exact heq ▸ hAc

/-- Edistance in the native Riemannian metric of the uncut surface. -/
abbrev d (X : Surface) (x y : X.carrier) : ℝ≥0∞ :=
  @edist X.carrier (intrinsicPseudoMetric X).toEDist x y

/-- Preserve native edistance from each centre to points in its neighbourhood. -/
def AtCentre (X Y : Surface) (f : X.carrier → Y.carrier) : Prop :=
  ∀ x, ∃ U : Set X.carrier, IsOpen U ∧ x ∈ U ∧
    ∀ y ∈ U, d Y (f x) (f y) = d X x y

/-- Bound the edistance between the image endpoints by the source path length. -/
theorem image_le {X Y : Surface} (f : X.carrier → Y.carrier)
    (hf : AtCentre X Y f) (γ : ℝ → X.carrier) (hγ : ContMDiff 𝓘(ℝ, ℝ) P 1 γ) :
    d Y (f (γ 0)) (f (γ 1)) ≤ Manifold.pathELength P γ 0 1 := by
  apply reach_one (fun b => d Y (f (γ 0)) (f (γ b)) ≤ Manifold.pathELength P γ 0 b)
  · simp only [d, (intrinsicPseudoMetric Y).edist_self, Manifold.pathELength_self, le_refl]
  intro c
  obtain ⟨U, ho, hc, h⟩ := hf (γ c)
  refine ⟨γ ⁻¹' U, ho.preimage hγ.continuous, hc, ?_⟩
  intro a b ha hab hends hstart
  have heq : d Y (f (γ a)) (f (γ b)) = d X (γ a) (γ b) := by
    rcases hends with ⟨hac, hb⟩ | ⟨hbc, ha'⟩
    · subst a
      exact h _ hb
    · subst b
      calc
        d Y (f (γ a)) (f (γ c)) = d Y (f (γ c)) (f (γ a)) :=
          (intrinsicPseudoMetric Y).edist_comm _ _
        _ = d X (γ c) (γ a) := h _ ha'
        _ = d X (γ a) (γ c) := (intrinsicPseudoMetric X).edist_comm _ _
  have hseg : d X (γ a) (γ b) ≤ Manifold.pathELength P γ a b := by
    change Manifold.riemannianEDist P (γ a) (γ b) ≤ _
    exact Manifold.riemannianEDist_le_pathELength hγ.contMDiffOn rfl rfl hab
  calc
    _ ≤ d Y (f (γ 0)) (f (γ a)) + d Y (f (γ a)) (f (γ b)) :=
      (intrinsicPseudoMetric Y).edist_triangle _ _ _
    _ ≤ Manifold.pathELength P γ 0 a + Manifold.pathELength P γ a b :=
      add_le_add hstart (heq.trans_le hseg)
    _ = _ := Manifold.pathELength_add ha hab

theorem map_le {X Y : Surface} (f : X.carrier → Y.carrier)
    (hf : AtCentre X Y f) (x y : X.carrier) : d Y (f x) (f y) ≤ d X x y := by
  apply le_of_forall_gt
  intro r hr
  have hr' : Manifold.riemannianEDist P x y < r := hr
  obtain ⟨γ, h₀, h₁, hγ, hL, _, _⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hr' zero_lt_one
  simpa only [h₀, h₁] using (image_le f hf γ hγ).trans_lt hL

theorem inverse {X Y : Surface} (f : X.carrier ≃ₜ Y.carrier) (hf : AtCentre X Y f) :
    AtCentre Y X f.symm := by
  intro y
  obtain ⟨U, ho, hy, h⟩ := hf (f.symm y)
  refine ⟨f '' U, f.isOpenMap U ho, ⟨f.symm y, hy, f.apply_symm_apply y⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  simpa only [f.symm_apply_apply, f.apply_symm_apply] using (h x hx).symm

theorem edist_eq {X Y : Surface} (f : X.carrier ≃ₜ Y.carrier) (hf : AtCentre X Y f)
    (x y : X.carrier) : d Y (f x) (f y) = d X x y := by
  apply le_antisymm (map_le f hf x y)
  simpa only [f.symm_apply_apply] using map_le f.symm (inverse f hf) (f x) (f y)

/-- Supply the native isometry endpoint of SG2 from the centred law. -/
theorem isometric {X Y : Surface} (f : X.carrier ≃ₜ Y.carrier)
    (hf : AtCentre X Y f) : Isometric X Y := by
  apply SurfaceTheta.DoubleTrial.SG2NativeDistance.isometric_of_locallyIntrinsicIsometric f
  intro x
  exact ⟨univ, isOpen_univ, mem_univ _, fun p _ q _ => edist_eq f hf p q⟩

/-- Compare each centre in a piece to nearby points of that piece, including
points on the cuff. Both distances are measured on the uncut surfaces. -/
def OnPiece (X Y : Surface) (f : X.carrier → Y.carrier) (K : Set X.carrier) : Prop :=
  ∀ x ∈ K, ∃ U : Set X.carrier, IsOpen U ∧ x ∈ U ∧
    ∀ y ∈ U, y ∈ K → d Y (f x) (f y) = d X x y

theorem of_finite_closed {ι : Type*} [Finite ι] {X Y : Surface}
    {f : X.carrier → Y.carrier} (K : ι → Set X.carrier) (hc : ∀ i, IsClosed (K i))
    (hu : (⋃ i, K i) = univ) (hp : ∀ i, OnPiece X Y f (K i)) :
    AtCentre X Y f := by
  classical
  intro x
  have hlocal (i : ι) : ∃ U : Set X.carrier, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, y ∈ K i → d Y (f x) (f y) = d X x y := by
    by_cases hxi : x ∈ K i
    · exact hp i x hxi
    · exact ⟨(K i)ᶜ, (hc i).isOpen_compl, hxi, fun _ hy hyi => (hy hyi).elim⟩
  choose U ho hx hcompare using hlocal
  refine ⟨⋂ i, U i, isOpen_iInter_of_finite ho, mem_iInter.mpr hx, ?_⟩
  intro y hy
  have hycover : y ∈ ⋃ i, K i := by
    rw [hu]
    exact mem_univ y
  obtain ⟨i, hyi⟩ := mem_iUnion.mp hycover
  exact hcompare i y (mem_iInter.mp hy i) hyi

theorem of_two_closed {X Y : Surface} {f : X.carrier → Y.carrier}
    (K : Bool → Set X.carrier) (hc : ∀ b, IsClosed (K b))
    (hu : K false ∪ K true = univ) (hp : ∀ b, OnPiece X Y f (K b)) :
    AtCentre X Y f := by
  refine of_finite_closed K hc (eq_univ_of_forall fun y => ?_) hp
  have hy : y ∈ K false ∪ K true := by
    rw [hu]
    exact mem_univ y
  rcases hy with hy | hy
  · exact mem_iUnion.mpr ⟨false, hy⟩
  · exact mem_iUnion.mpr ⟨true, hy⟩

end Bolza.PaperSkeleton.FNDraft.Radial
