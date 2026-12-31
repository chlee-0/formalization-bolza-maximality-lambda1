/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakTriple.SpokeNativePeriod
public import Bolza.PeakMarkedChart.G5Periods

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakTriple.SpokePairPeriods

open Set
open scoped UpperHalfPlane
open Bolza.PaperSkeleton.Model Bolza.PaperSkeleton.Geodesics Bolza.PaperSkeleton.ClosedGeodesics
open Bolza.PaperSkeleton.Straightening.Carriers
open Bolza.PaperSkeleton.BersDraft.FiniteTraces (trace_eq_classTrace)
open Bolza.PaperSkeleton.BersDraft.FiniteTraces.Conjugacy (classTrace_mk)
open Bolza.PaperSkeleton.BersDraft.FiniteTraces.Orientation (carrier_inv)
open Bolza.PaperSkeleton.BersDraft.PeakMarkedClasses (length_eq_translation_of_represents)
open Bolza.PaperSkeleton.BersDraft.Hyperelliptic
open Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchChart
open Bolza.HyperellipticQuotientG9SeparatorDeckCommutator (BasedLift)
open Bolza.HyperellipticQuotientG9SeparatorCrossingPair
open Bolza.PeakMarkedChart.G5Periods
open Bolza.PeakTriple.SpokeNativePeriod (MarkedPeriod)

variable {X : GenusTwo} {h : Hyperelliptic X}

private theorem translation_length_of_inverse (g : X.val.group) :
    translationLength X.val g⁻¹ = translationLength X.val g := by
  let e : ℍ ≃ᵢ ℍ := g
  have hd (z : ℍ) : dist z (e.symm z) = dist z (e z) := by
    calc
      _ = dist (e z) (e (e.symm z)) := (e.dist_eq _ _).symm
      _ = _ := by rw [e.apply_symm_apply, dist_comm]
  unfold translationLength
  exact congrArg (fun f : ℍ → ℝ => ⨅ z : ℍ, f z) (funext hd)

/-- The unoriented marking still fixes the native translation length.
The two orientations have the same axis and displacement on it. -/
theorem marked_translation_length {c : SimpleGeodesic X.val} {p q : ℍ}
    {U : BranchChart h p} {V : BranchChart h q} (M : MarkedPeriod c U V) :
    translationLength X.val M.motion = c.length := by
  rcases M.native with he | he
  · exact (length_eq_translation_of_represents c he).symm
  · exact (translation_length_of_inverse M.motion).symm.trans
      (length_eq_translation_of_represents c he).symm

theorem marked_inverse_translation_length {c : SimpleGeodesic X.val} {p q : ℍ}
    {U : BranchChart h p} {V : BranchChart h q} (M : MarkedPeriod c U V) :
    translationLength X.val M.motion⁻¹ = c.length :=
  (translation_length_of_inverse M.motion).trans (marked_translation_length M)

/-- The marked period's carrier projects onto the trace of the given
native geodesic in either traversal direction. -/
theorem projected_carrier {c : SimpleGeodesic X.val} {p q : ℍ}
    {U : BranchChart h p} {V : BranchChart h q} (M : MarkedPeriod c U V) :
    X.val.projection '' carrier M.motion = range c.path := by
  rcases M.native with he | he
  · exact ((trace_eq_classTrace c he).trans (classTrace_mk X.val M.motion)).symm
  · have hh := ((trace_eq_classTrace c he).trans (classTrace_mk X.val M.motion⁻¹)).symm
    rwa [carrier_inv] at hh

theorem marked_nonidentity {c : SimpleGeodesic X.val} {p q : ℍ}
    {U : BranchChart h p} {V : BranchChart h q} (M : MarkedPeriod c U V) :
    M.motion ≠ 1 := by
  intro he
  have ht := translationLength_le X.val M.motion p
  rw [marked_translation_length M, he] at ht
  have hzero : dist p (((1 : X.val.group) : ℍ ≃ᵢ ℍ) p) = 0 := dist_self _
  exact (not_le_of_gt c.positive) (ht.trans_eq hzero)

/-- Two developed spokes sharing their start at the marked crossing
give the exact based generators used by the commutator boundary proof. -/
def periods_of_marked_spokes (P : CrossingPair X) {z x y : ℍ}
    {O : BranchChart h z} {U : BranchChart h x} {V : BranchChart h y}
    (A : MarkedPeriod P.first O U) (B : MarkedPeriod P.second O V) : Periods P := by
  have hA := projected_carrier A
  have hB := projected_carrier B
  have hc : X.val.projection z = P.center := by
    have hz : X.val.projection z ∈ range P.first.path ∩ range P.second.path := by
      rw [← hA, ← hB]
      exact ⟨mem_image_of_mem _ A.initial, mem_image_of_mem _ B.initial⟩
    rw [P.meeting] at hz
    exact mem_singleton_iff.mp hz
  have hne : carrier A.motion ≠ carrier B.motion := fun he =>
    P.traces_ne (hA.symm.trans ((congrArg (fun K : Set ℍ => X.val.projection '' K) he).trans hB))
  have hcross : Crosses A.motion B.motion :=
    ⟨marked_nonidentity A, marked_nonidentity B, hne, ⟨z, A.initial, B.initial⟩⟩
  have based_cast {g : X.val.group} {p : Path (X.val.projection z) (X.val.projection z)}
      (hp : BasedLift p z g) : BasedLift (p.cast hc.symm hc.symm) z g := by
    obtain ⟨Q, hQ⟩ := hp
    exact ⟨Q, hQ⟩
  exact ⟨z, hc, A.loop.cast hc.symm hc.symm, B.loop.cast hc.symm hc.symm, A.motion, B.motion,
    based_cast A.based, based_cast B.based, A.trace, B.trace, A.embedded, B.embedded, hcross⟩

end Bolza.PeakTriple.SpokePairPeriods
