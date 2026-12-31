/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.PlanarCoreCompression
public import Bolza.PaperSkeleton.MetricPants.ClosedCollarWidth
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.PlanarCuffsChart

open Set Topology Model Theta
open ThinPartFermi (Plane)
open MetricPants.ActualCollars MetricPants.ActualEnds MetricPants.EndComparison
open MetricPants.CutArcLift MetricPants.CutCollarLift MetricPants.CutClosedCollar
open MetricPants.CutCollarTails MetricPants.CompactCollarCore
open MetricPants.ClosedCollarWidth MetricPants.CollarCompressionMap MetricPants.PlanarCoreCompression
open MetricPants.SignedCollarBoundary MetricPants.SignedCuffPeriodCut MetricPants.SignedCuffArcLengths
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b}

def complexCoordinate : Plane ≃ₜ ℂ := Complex.equivRealProdCLM.symm.toHomeomorph

def sideChart (e : D.side b ≃ₜ interior pantsRegion) (x : D.side b) : ℂ :=
  complexCoordinate (e x).val

theorem sideChart_openEmbedding (e : D.side b ≃ₜ interior pantsRegion) :
    IsOpenEmbedding (sideChart e) :=
  complexCoordinate.isOpenEmbedding.comp
    (isOpen_interior.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding)

theorem range_sideChart (e : D.side b ≃ₜ interior pantsRegion) :
    range (sideChart e) = complexCoordinate '' interior pantsRegion := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(e x).val, (e x).property, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨x, he⟩ := e.surjective ⟨p, hp⟩
    exact ⟨x, congrArg (fun u : interior pantsRegion => complexCoordinate u.val) he⟩

def core (A : Collars D) (b : Bool) (e : D.side b ≃ₜ interior pantsRegion) (δ : Width) : Set ℂ :=
  complexCoordinate '' planarCore A b e δ

def tailImage (e : D.side b ≃ₜ interior pantsRegion) (δ : Width) (q : Adjacent A b) : Set ℂ :=
  sideChart e '' actualTail A b δ q

def cutChart (T : ∀ q : Adjacent A b, InwardLift hz q) (R : Width) (hR : R.val < A.width)
    (e : D.side b ≃ₜ interior pantsRegion) (p : Cut A b z) : ℂ :=
  complexCoordinate (planarCompression T R hR e p).val

/-- The parametrization uses the actual radius-zero signed cuff and
retains its angular coordinate under compression. -/
def cuffParam (T : ∀ q : Adjacent A b, InwardLift hz q) (R : Width) (hR : R.val < A.width)
    (e : D.side b ≃ₜ interior pantsRegion) (q : Adjacent A b) (θ : UnitAddCircle) : ℂ :=
  cutChart T R hR e (collarFoot (T q) R hR θ)

theorem cutChart_embedding (T : ∀ q : Adjacent A b, InwardLift hz q) (R : Width)
    (hR : R.val < A.width) (e : D.side b ≃ₜ interior pantsRegion) :
    IsEmbedding (cutChart T R hR e) :=
  complexCoordinate.isEmbedding.comp
    (IsEmbedding.subtypeVal.comp (planarCompression T R hR e).isEmbedding)

theorem cuffParam_continuous_injective (T : ∀ q : Adjacent A b, InwardLift hz q) (R : Width)
    (hR : R.val < A.width) (e : D.side b ≃ₜ interior pantsRegion) (q : Adjacent A b) :
    Continuous (cuffParam T R hR e q) ∧ Function.Injective (cuffParam T R hR e q) := by
  have hc := cutChart_embedding T R hR e
  have hf := closedCollar_embedding (T q) hR
  refine ⟨hc.continuous.comp (hf.continuous.comp (continuous_const.prodMk continuous_id)), ?_⟩
  intro s t he
  have hfoot : collarFoot (T q) R hR s = collarFoot (T q) R hR t := hc.injective he
  exact congrArg (fun u : CollarCoord R => u.2) (hf.injective hfoot)

theorem cuffParam_at_cutoff (T : ∀ q : Adjacent A b, InwardLift hz q) (R : Width)
    (hR : R.val < A.width) (e : D.side b ≃ₜ interior pantsRegion)
    (q : Adjacent A b) (θ : UnitAddCircle) :
    let u : CollarCoord R := (⟨(halfWidth R).val, (halfWidth R).property.le, halfWidth_le R⟩, θ)
    cuffParam T R hR e q θ =
      sideChart e (view (A := A) hz
        ⟨closedCollar (T q) hR u, closedCollar_positive (T q) hR u (halfWidth R).property⟩) := by
  let r₀ : Icc (0 : ℝ) R.val := ⟨0, le_rfl, R.property.le⟩
  let r₁ : Icc (0 : ℝ) R.val := ⟨(halfWidth R).val, (halfWidth R).property.le, halfWidth_le R⟩
  have hr : pushRadius R r₀ = r₁ := by
    apply Subtype.ext
    change (R.val + 0) / 2 = R.val / 2
    rw [add_zero]
  obtain ⟨hp, he⟩ := planarCompression_collar T R hR e q (r₀, θ)
  change (planarCompression T R hR e (collarFoot (T q) R hR θ)).val =
    planarView (A := A) hz e ⟨closedCollar (T q) hR (pushRadius R r₀, θ), hp⟩ at he
  have hu : (pushRadius R r₀, θ) = (r₁, θ) := Prod.ext hr rfl
  exact (congrArg complexCoordinate he).trans
    (congrArg (fun p : CutInterior A b z => sideChart e (view (A := A) hz p))
      (Subtype.ext (congrArg (closedCollar (T q) hR) hu)))

theorem cuffParam_real (T : ∀ q : Adjacent A b, InwardLift hz q) (R : Width)
    (hR : R.val < A.width) (e : D.side b ≃ₜ interior pantsRegion) (q : Adjacent A b) (t : ℝ) :
    cuffParam T R hR e q (t : UnitAddCircle) = cutChart T R hR e (boundaryAt (T q) t) := by
  exact congrArg (cutChart T R hR e) (closedCollar_at_zero (T q) hR _ rfl t)

theorem range_cuffParam (T : ∀ q : Adjacent A b, InwardLift hz q) (R : Width)
    (hR : R.val < A.width) (e : D.side b ≃ₜ interior pantsRegion) (q : Adjacent A b) :
    range (cuffParam T R hR e q) = cutChart T R hR e '' signedBoundary hz q := by
  ext p
  constructor
  · rintro ⟨θ, rfl⟩
    exact ⟨collarFoot (T q) R hR θ, closedCollar_boundary (T q) hR _ rfl, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨t, rfl⟩ := (mem_signedBoundary_iff (T q) v).mp hv
    exact ⟨(t : UnitAddCircle), cuffParam_real T R hR e q t⟩

theorem cutChart_mem_range_cuffParam_iff (T : ∀ q : Adjacent A b, InwardLift hz q) (R : Width)
    (hR : R.val < A.width) (e : D.side b ≃ₜ interior pantsRegion) (q : Adjacent A b)
    (p : Cut A b z) :
    cutChart T R hR e p ∈ range (cuffParam T R hR e q) ↔ p ∈ signedBoundary hz q := by
  rw [range_cuffParam]
  constructor
  · rintro ⟨v, hv, he⟩
    exact ((cutChart_embedding T R hR e).injective he) ▸ hv
  · intro hp
    exact ⟨p, hp, rfl⟩

theorem pairwise_disjoint_range_cuffParam (T : ∀ q : Adjacent A b, InwardLift hz q) (R : Width)
    (hR : R.val < A.width) (e : D.side b ≃ₜ interior pantsRegion) :
    Pairwise (fun q q' => Disjoint (range (cuffParam T R hR e q)) (range (cuffParam T R hR e q'))) := by
  intro q q' hne
  apply disjoint_left.mpr
  rintro _ ⟨θ, rfl⟩ ⟨θ', hθ'⟩
  have he : collarFoot (T q') R hR θ' = collarFoot (T q) R hR θ :=
    (cutChart_embedding T R hR e).injective hθ'
  exact disjoint_left.mp (closedCollars_disjoint (T q) (T q') hR hne)
    ⟨(⟨0, le_rfl, R.property.le⟩, θ), rfl⟩ ⟨(⟨0, le_rfl, R.property.le⟩, θ'), he⟩

/-- Length here is measured on the lifted native cuff underlying this
parametrization. A whole angular period gives its labelled circumference. -/
theorem cuffParam_native_period (T : ∀ q : Adjacent A b, InwardLift hz q) (R : Width)
    (hR : R.val < A.width) (e : D.side b ≃ₜ interior pantsRegion) (q : Adjacent A b) (s : ℝ) :
    cuffParam T R hR e q (s : UnitAddCircle) =
      cuffParam T R hR e q ((s + 1 : ℝ) : UnitAddCircle) ∧
    dist (rawPoint (T q) 0 s) (rawPoint (T q) 0 (s + 1)) = l.val q.val.1 := by
  constructor
  · apply congrArg (cuffParam T R hR e q)
    exact (ThinPartFermiQuotient.circle_eq_iff _ _).mpr ⟨1, by simp⟩
  · rw [rawPoint_zero_eq_cuffPoint (T q) s, rawPoint_zero_eq_cuffPoint (T q) (s + 1), distance_cuffPoint]
    have h : s - (s + 1) = -1 := by ring
    rw [h, abs_neg, abs_one, mul_one]

end Bolza.PaperSkeleton.MetricPants.PlanarCuffsChart
