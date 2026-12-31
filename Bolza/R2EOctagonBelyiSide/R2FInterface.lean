/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.OctagonComplex
public import Bolza.R2FMetricTransport.Base

/-! The exact R2f presentation once the marked map has been constructed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.R2FInterface

open Topology
open scoped UpperHalfPlane ContDiff Manifold
open Bolza.R2EOctagonBelyiSide.Action
open Bolza.R2EOctagonBelyiSide.OctagonComplex

/-- Supply R2f with the literal octagon orbit quotient, its complex projection,
and the map used for the subsequent marked comparison. -/
def octagonQuotient (β : XOct → OnePoint ℂ) : R2FMetricTransport.Base.OctagonQuotient XOct where
  orbitHomeomorph := Homeomorph.refl XOct
  localDiffeo := by
    change IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω pOct
    exact pOct_complex_localDiffeomorph
  beta := β

theorem octagonQuotient_projection (β : XOct → OnePoint ℂ) :
    (octagonQuotient β).orbitHomeomorph ∘
      ThinPartEmbeddedCollar.ambientProjection R2FMetricTransport.Base.group = pOct :=
  rfl

@[simp] theorem octagonQuotient_beta (β : XOct → OnePoint ℂ) :
    (octagonQuotient β).beta = β :=
  rfl

end Bolza.R2EOctagonBelyiSide.R2FInterface
