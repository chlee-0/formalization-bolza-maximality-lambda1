/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Eigenspace

@[expose] public section
noncomputable section

namespace Bolza.SpectralTrace.NativeCountedSpectrumMultiplicity

open Set
open scoped InnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The full eigenspace is the span of precisely the basis vectors with that eigenvalue. -/
theorem eigenspace_eq_span_fiber (T : E →L[ℝ] E) (_hT : T.IsSymmetric)
    (b : HilbertBasis ι ℝ E) (μ : ι → ℝ) (hb : ∀ i, T (b i) = μ i • b i)
    (ν : ℝ) (hf : {i | μ i = ν}.Finite) :
    Module.End.eigenspace T.toLinearMap ν = Submodule.span ℝ (b '' {i | μ i = ν}) :=
  b.eigenspace_eq_span_image (T := T) (a := μ) hb hf

/-- The multiplicity is the number of positions in the whole Hilbert basis at the same value. -/
theorem eigenspace_finrank_eq_ncard (T : E →L[ℝ] E) (_hT : T.IsSymmetric)
    (b : HilbertBasis ι ℝ E) (μ : ι → ℝ) (hb : ∀ i, T (b i) = μ i • b i)
    (ν : ℝ) (_hf : {i | μ i = ν}.Finite) :
    Module.finrank ℝ (Module.End.eigenspace T.toLinearMap ν) = {i | μ i = ν}.ncard :=
  b.finrank_eigenspace_eq_ncard (T := T) (a := μ) hb ν

end Bolza.SpectralTrace.NativeCountedSpectrumMultiplicity
