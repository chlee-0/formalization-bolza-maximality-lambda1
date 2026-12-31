/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakTriple.SpokeDoubledPeriod
public import Bolza.PeakTriple.CuffMarkedPeriod
public import Bolza.PeakTriple.BasedPeriodOrientation
import Bolza.PaperSkeleton.BersDraft.FiniteTraces.Orientation
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakTriple.SpokeNativePeriod

open Set
open scoped UpperHalfPlane
open Bolza.PaperSkeleton.Model Bolza.PaperSkeleton.Geodesics Bolza.PaperSkeleton.ClosedGeodesics
open Bolza.PaperSkeleton.Straightening.Carriers
open Bolza.PaperSkeleton.BersDraft.PeakMarkedClasses (length_eq_translation_of_represents)
open Bolza.PaperSkeleton.BersDraft.FiniteTraces.Orientation (carrier_inv)
open Bolza.PaperSkeleton.BersDraft.Hyperelliptic
open Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBasic
open Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchArc
open Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchChart
open Bolza.PeakTriple.SpokeDevelop (Edge)
open Bolza.PeakTriple.SpokeDoubledPeriod (doubled_edge_period)
open Bolza.PeakTriple.CuffMarkedPeriod (cuff_period_at)
open Bolza.PeakTriple.BasedPeriodOrientation (same_or_inverse)
open Bolza.HyperellipticQuotientG9SeparatorDeckCommutator (BasedLift)

variable {X : GenusTwo} {h : Hyperelliptic X}

/-- The native marking of a doubled edge retains its traversal, the
original closed geodesic, and the initial point on the lifted carrier. -/
structure MarkedPeriod (c : SimpleGeodesic X.val) {p q : ℍ}
    (U : BranchChart h p) (V : BranchChart h q) where
  motion : X.val.group
  loop : Path (X.val.projection p) (X.val.projection p)
  turns : (motion : ℍ ≃ᵢ ℍ) = V.turn * U.turn
  native : Represents X.val motion c.path ∨ Represents X.val motion⁻¹ c.path
  initial : p ∈ carrier motion
  based : BasedLift loop p motion
  embedded : InjOn loop {t | (t : ℝ) < 1}
  trace : range loop = range c.path

private theorem displacement_inverse (e : ℍ ≃ᵢ ℍ) (z : ℍ) :
    dist z (e.symm z) = dist z (e z) := by
  calc
    _ = dist (e z) (e (e.symm z)) := (e.dist_eq _ _).symm
    _ = _ := by rw [e.apply_symm_apply, dist_comm]

private theorem cuff_data_of_orientation {c : SimpleGeodesic X.val}
    {g k : X.val.group} {p : ℍ} (hrep : Represents X.val k c.path) (hp : p ∈ carrier k)
    (ho : g = k ∨ g = k⁻¹) :
    (Represents X.val g c.path ∨ Represents X.val g⁻¹ c.path) ∧
      p ∈ carrier g ∧ c.length = dist p ((g : ℍ ≃ᵢ ℍ) p) := by
  have hdisp : dist p ((k : ℍ ≃ᵢ ℍ) p) = translationLength X.val k := hp
  have hlen : c.length = dist p ((k : ℍ ≃ᵢ ℍ) p) :=
    (length_eq_translation_of_represents c hrep).trans hdisp.symm
  rcases ho with he | he
  · subst g
    exact ⟨Or.inl hrep, hp, hlen⟩
  · subst g
    refine ⟨Or.inr (by simpa only [inv_inv] using hrep), ?_, ?_⟩
    · rwa [carrier_inv]
    · exact hlen.trans (displacement_inverse (k : ℍ ≃ᵢ ℍ) p).symm

/-- Identify the two endpoint turns with a period of the very geodesic
whose trace is the doubled branch edge. The orientation may be opposite
to that of its originally stored path. -/
theorem native_period_of_edge {u v : Space h} {a : BranchArc h u v} {p q : ℍ}
    (E : Edge a p q) (U : BranchChart h p) (V : BranchChart h q)
    (c : SimpleGeodesic X.val) (hc : project h ⁻¹' range a.path = range c.path) :
    Nonempty (MarkedPeriod c U V) ∧ c.length = 2 * a.length := by
  obtain ⟨g, f, hg, hshift, hbased, hi, htrace⟩ := doubled_edge_period E U V
  have htrace' := htrace.trans hc
  have hp : X.val.projection p ∈ range c.path := by
    rw [← htrace']
    exact f.source_mem_range
  obtain ⟨k, γ, hk, hp', hγ, hγi, hγtrace⟩ := cuff_period_at c p hp
  have ho := same_or_inverse hbased hγ hi hγi (htrace'.trans hγtrace.symm)
  obtain ⟨hrep, hcarrier, hlen⟩ := cuff_data_of_orientation hk hp' ho
  refine ⟨⟨⟨g, f, hg, hrep, hcarrier, hbased, hi, htrace'⟩⟩, hlen.trans ?_⟩
  have hend : (g : ℍ ≃ᵢ ℍ) p = E.line (2 * a.length) :=
    (congrArg (g : ℍ ≃ᵢ ℍ) E.start.symm).trans (by simpa only [zero_add] using hshift 0)
  calc
    _ = dist (E.line 0) (E.line (2 * a.length)) := congrArg₂ dist E.start.symm hend
    _ = 2 * a.length := by
      rw [E.unit_speed.dist_eq, Real.dist_eq, zero_sub, abs_neg,
        abs_of_pos (mul_pos zero_lt_two a.positive)]

/-- The prescribed lift of each endpoint is a lift of a fixed point. -/
theorem edge_fixed_endpoints {u v : Space h} {a : BranchArc h u v} {p q : ℍ}
    (E : Edge a p q) :
    X.val.projection p ∈ fixedPoints h ∧ X.val.projection q ∈ fixedPoints h := by
  have h₀ := E.projects 0
  have h₁ := E.projects 1
  change project h (X.val.projection (E.line (a.length * 0))) = a.path 0 at h₀
  change project h (X.val.projection (E.line (a.length * 1))) = a.path 1 at h₁
  rw [mul_zero, E.start] at h₀
  rw [mul_one, E.finish] at h₁
  exact ⟨(project_mem_branch_values h _).mp (h₀.symm ▸ (a.branch_iff 0).mpr (Or.inl rfl)),
    (project_mem_branch_values h _).mp (h₁.symm ▸ (a.branch_iff 1).mpr (Or.inr rfl))⟩

end Bolza.PeakTriple.SpokeNativePeriod
