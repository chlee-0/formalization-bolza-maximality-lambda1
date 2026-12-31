/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorBasedAxis
public import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Homotopy.Product
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.Analysis.Convex.Contractible

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorAnnularObstruction

open Set Topology Bolza.PaperSkeleton.Model Bolza.PaperSkeleton.Geodesics
open Bolza.PaperSkeleton.ClosedGeodesicsHomotopy
open HyperellipticQuotientG9SeparatorBasedAxis

private theorem circle_commutator_null {x : UnitAddCircle} (a b : Path x x) :
    (((a.trans b).trans a.symm).trans b.symm).Homotopic (Path.refl x) := by
  obtain ⟨r, hr⟩ := Quotient.mk_surjective x
  let e : ((↑) : ℝ → UnitAddCircle) ⁻¹' {x} := ⟨r, hr⟩
  letI realUnivContractible : ContractibleSpace ↥(univ : Set ℝ) :=
    (convex_univ : Convex ℝ (univ : Set ℝ)).contractibleSpace ⟨0, mem_univ _⟩
  letI realContractible : ContractibleSpace ℝ := (Homeomorph.Set.univ ℝ).symm.contractibleSpace
  let F := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).fundamentalGroupEquiv e
  let A := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a)
  let B := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk b)
  have h : B⁻¹ * (A⁻¹ * (B * A)) = 1 := by
    apply F.injective
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_one, mul_comm (F B) (F A),
      ← mul_assoc (F A)⁻¹, inv_mul_cancel, one_mul, inv_mul_cancel]
  exact Path.Homotopic.Quotient.exact (congrArg FundamentalGroup.toPath h)

/-- The commutator of two based loops in a closed annulus contracts. -/
theorem annulus_commutator_null {x : unitInterval × UnitAddCircle} (a b : Path x x) :
    (((a.trans b).trans a.symm).trans b.symm).Homotopic (Path.refl x) := by
  letI intervalContractible : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, unitInterval.zero_mem⟩
  let p := ((a.trans b).trans a.symm).trans b.symm
  have hfirst : (p.map continuous_fst).Homotopic (Path.refl x.1) :=
    SimplyConnectedSpace.paths_homotopic _ _
  have hsecond : (p.map continuous_snd).Homotopic (Path.refl x.2) := by
    simpa only [p, Path.map_trans, ← Path.map_symm] using
      circle_commutator_null (a.map continuous_snd) (b.map continuous_snd)
  obtain ⟨H⟩ := hfirst
  obtain ⟨K⟩ := hsecond
  have hsrc : (p.map continuous_fst).prod (p.map continuous_snd) = p := by
    ext t <;> rfl
  have htgt : (Path.refl x.1).prod (Path.refl x.2) = Path.refl x := by
    ext t <;> rfl
  exact ⟨(Path.Homotopic.prodHomotopy H K).cast hsrc htgt⟩

private def restrictPath {S : Type*} [TopologicalSpace S] {A : Set S} {x : S}
    (p : Path x x) (hp : range p ⊆ A) (hx : x ∈ A) : Path (⟨x, hx⟩ : A) ⟨x, hx⟩ :=
  ⟨⟨fun t => ⟨p t, hp (mem_range_self t)⟩, p.continuous.subtype_mk _⟩,
    Subtype.ext p.source, Subtype.ext p.target⟩

private theorem map_cast_commutator {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
    (F : C(S, T)) {z : S} {x : T} (hx : x = F z) (a b : Path z z) :
    (((((a.trans b).trans a.symm).trans b.symm).map F.continuous).cast hx hx) =
      let a₀ := (a.map F.continuous).cast hx hx
      let b₀ := (b.map F.continuous).cast hx hx
      ((a₀.trans b₀).trans a₀.symm).trans b₀.symm := by
  subst x
  simp only [Path.cast_rfl_rfl, Path.map_trans, ← Path.map_symm]

/-- An embedded annulus cannot contain both members of an intersecting
pair of distinct simple geodesics. Essentiality is detected by the
actual deck commutator, with no intersection-number premise. -/
theorem crossing_pair_not_in_annulus {X : GenusTwo} (α β : SimpleGeodesic X.val)
    {x : X.val.carrier} (hx : x ∈ range α.path ∩ range β.path)
    (hne : range α.path ≠ range β.path) {A : Set X.val.carrier}
    (E : unitInterval × UnitAddCircle ≃ₜ A)
    (hA : range α.path ∪ range β.path ⊆ A) : False := by
  obtain ⟨a, b, ha, hb, hessential⟩ := exists_essential_commutator_class α β hx.1 hx.2 hne
  have hxa : x ∈ A := hA (Or.inl hx.1)
  have haA : range a ⊆ A := fun _ hy => hA (Or.inl (ha ▸ hy))
  have hbA : range b ⊆ A := fun _ hy => hA (Or.inr (hb ▸ hy))
  let base : A := ⟨x, hxa⟩
  let ax : Path base base := restrictPath a haA hxa
  let bx : Path base base := restrictPath b hbA hxa
  let F : C(unitInterval × UnitAddCircle, X.val.carrier) :=
    ⟨fun z => (E z).val, continuous_subtypeVal.comp E.continuous⟩
  let a' : Path (E.symm base) (E.symm base) := ax.map E.symm.continuous
  let b' : Path (E.symm base) (E.symm base) := bx.map E.symm.continuous
  have hx' : x = F (E.symm base) :=
    (congrArg (fun v : A => v.val) (E.apply_symm_apply base)).symm
  have h (a'' : Path (E.symm base) (E.symm base)) (orig : Path x x)
      (ha'' : ∀ t : unitInterval, F (a'' t) = orig t) :
      (a''.map F.continuous).cast hx' hx' = orig := by
    ext t
    exact ha'' t
  have ha' : (a'.map F.continuous).cast hx' hx' = a :=
    h a' a (fun t => congrArg (fun v : A => v.val) (E.apply_symm_apply (ax t)))
  have hb' : (b'.map F.continuous).cast hx' hx' = b :=
    h b' b (fun t => congrArg (fun v : A => v.val) (E.apply_symm_apply (bx t)))
  let word (c d : Path x x) := ((c.trans d).trans c.symm).trans d.symm
  have hword :
      (((((a'.trans b').trans a'.symm).trans b'.symm).map F.continuous).cast hx' hx') =
        word a b := by
    calc
      _ = word ((a'.map F.continuous).cast hx' hx') ((b'.map F.continuous).cast hx' hx') :=
        map_cast_commutator F hx' a' b'
      _ = word a b := congrArg₂ word ha' hb'
  have hconst : (((Path.refl (E.symm base)).map F.continuous).cast hx' hx') = Path.refl x := by
    ext t
    exact hx'.symm
  obtain ⟨H⟩ := ((annulus_commutator_null a' b').map F).pathCast hx' hx'
  let p := word a b
  exact hessential x p (ContinuousMap.HomotopicWith.refl _ (p.target.trans p.source.symm))
    ⟨H.cast hword hconst⟩

end Bolza.HyperellipticQuotientG9SeparatorAnnularObstruction
