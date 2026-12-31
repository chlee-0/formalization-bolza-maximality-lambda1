/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.MarkedFibers
public import Bolza.R2EOctagonBelyiSide.MidpointFiber
public import Bolza.R2EOctagonBelyiSide.TriangleProper

/-! Stabilizers of the literal normalized center, midpoint and vertex upstairs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.MarkedStabilizers

open scoped UpperHalfPlane
open Bolza.R2EOctagonBelyiSide.Action
open Bolza.R2EOctagonBelyiSide.Character
open Bolza.R2EOctagonBelyiSide.Deck
open Bolza.R2EOctagonBelyiSide.TriangleProper
open Bolza.R2EOctagonBelyiSide.Points (rotation_center halfTurn_midpoint)
open Bolza.R2EOctagonBelyiSide.Vertex (vertex product_vertex)

private theorem stabilizer_eq_of_deck (z : ℍ) (g : triangleGroup) (hg : g • z = z)
    (hgen : ∀ k : triangleGroup, k • z = z → q k ∈ Subgroup.zpowers (q g)) :
    MulAction.stabilizer triangleGroup z = Subgroup.zpowers g := by
  have hsub : Subgroup.zpowers g ≤ MulAction.stabilizer triangleGroup z :=
    Subgroup.zpowers_le_of_mem (MulAction.mem_stabilizer_iff.mpr hg)
  apply le_antisymm ?_ hsub
  intro k hk
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hgen k hk)
  have hnmem : g ^ n ∈ Subgroup.zpowers g := Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩
  have he : q (g ^ n) = q k := (map_zpow q g n).trans hn
  have hsame : g ^ n = k := stabilizer_injects z (hsub hnmem) hk he
  rwa [← hsame]

theorem center_stabilizer :
    MulAction.stabilizer triangleGroup Points.center = Subgroup.zpowers r :=
  stabilizer_eq_of_deck Points.center r rotation_center (fun k _ => q_generator (q k))

theorem midpoint_stabilizer :
    MulAction.stabilizer triangleGroup Points.midpoint = Subgroup.zpowers h := by
  apply stabilizer_eq_of_deck Points.midpoint h halfTurn_midpoint
  intro k hk
  have hh : q k ∈ MulAction.stabilizer DeckGroup (pOct Points.midpoint) := by
    apply MulAction.mem_stabilizer_iff.mpr
    rw [q_smul_pOct]
    exact congrArg pOct hk
  rwa [MidpointFiber.midpoint_stabilizer] at hh

theorem vertex_stabilizer :
    MulAction.stabilizer triangleGroup vertex = Subgroup.zpowers (r * h) :=
  stabilizer_eq_of_deck vertex (r * h) product_vertex
    (fun k _ => MarkedFibers.vertex_deck_generator (q k))

end Bolza.R2EOctagonBelyiSide.MarkedStabilizers
