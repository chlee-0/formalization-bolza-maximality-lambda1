# Third-party source provenance

The [Lake manifest](lake-manifest.json) pins Mathlib and TauCeti.
The [vendor directory](vendor/) contains selected third-party sources
and their license notices.

## Source notices

The listed files carry explicit Apache-2.0 notices and retain their
copyright lines. [Apache-2.0 license text](LICENSE)

Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.

- [Bolza/R2CCyclicCoverIdentification/Covering.lean](Bolza/R2CCyclicCoverIdentification/Covering.lean)
- [Bolza/R2DCurvePeripheralMonodromy/Fiber.lean](Bolza/R2DCurvePeripheralMonodromy/Fiber.lean)
- [Bolza/R2DCurvePeripheralMonodromy/Lift.lean](Bolza/R2DCurvePeripheralMonodromy/Lift.lean)
- [Bolza/R2DCurvePeripheralMonodromy/Loops.lean](Bolza/R2DCurvePeripheralMonodromy/Loops.lean)
- [Bolza/R2DCurvePeripheralMonodromy/PeripheralActions.lean](Bolza/R2DCurvePeripheralMonodromy/PeripheralActions.lean)

Copyright (c) 2026 Will (Ziang) Li. All rights reserved.

- [Bolza/PaperSkeleton/IntegratedChart/QCComposition.lean](Bolza/PaperSkeleton/IntegratedChart/QCComposition.lean)
- [Bolza/PaperSkeleton/ThetaChart/HolomorphicDerivative.lean](Bolza/PaperSkeleton/ThetaChart/HolomorphicDerivative.lean)
- [Bolza/PaperSkeleton/ThetaChart/QCAffineTransport.lean](Bolza/PaperSkeleton/ThetaChart/QCAffineTransport.lean)
- [Bolza/PaperSkeleton/ThetaChart/QCConformalComposition.lean](Bolza/PaperSkeleton/ThetaChart/QCConformalComposition.lean)
- [Bolza/PaperSkeleton/ThetaChart/QCInversionTransport.lean](Bolza/PaperSkeleton/ThetaChart/QCInversionTransport.lean)
- [Bolza/PaperSkeleton/ThetaChart/QCRemovablePoint.lean](Bolza/PaperSkeleton/ThetaChart/QCRemovablePoint.lean)
- [Bolza/PaperSkeleton/ThetaChart/Variational/AffineFamily.lean](Bolza/PaperSkeleton/ThetaChart/Variational/AffineFamily.lean)
- [Bolza/PaperSkeleton/ThetaChart/Variational/AffineNeumann.lean](Bolza/PaperSkeleton/ThetaChart/Variational/AffineNeumann.lean)
- [Bolza/PaperSkeleton/ThetaChart/Variational/Gronwall.lean](Bolza/PaperSkeleton/ThetaChart/Variational/Gronwall.lean)
- [Bolza/PaperSkeleton/ThetaChart/Variational/Nehari.lean](Bolza/PaperSkeleton/ThetaChart/Variational/Nehari.lean)
- [Bolza/PaperSkeleton/ThetaChart/Variational/Reproducing.lean](Bolza/PaperSkeleton/ThetaChart/Variational/Reproducing.lean)
- [Bolza/PaperSkeleton/ThetaChart/Variational/Schwarzian.lean](Bolza/PaperSkeleton/ThetaChart/Variational/Schwarzian.lean)

## Riemann mapping sources

The Bers chart uses
`TauCeti.riemannMapping` at `c7c4564a2d2b8569c6b0b754ab2de02515355909`.
[Pinned TauCeti theorem](https://github.com/TauCetiProject/TauCeti/blob/c7c4564a2d2b8569c6b0b754ab2de02515355909/TauCeti/Analysis/Complex/Conformal/RiemannMapping/Existence.lean#L88)

## Changes to vendor sources

Compare each path in the vendor directory with the same relative path
at the linked upstream revision. The counts cover the retained Lean
files.

| Library | Upstream revision | Unchanged | Modified | Added |
| --- | --- | ---: | ---: | ---: |
| [Carleson](vendor/carleson/) | [`e91a52f1c545`](https://github.com/fpvandoorn/carleson/tree/e91a52f1c5450c5fae788716d161ccddac6f4391) | 28 | 8 | 0 |
| [RiemannDynamics](vendor/RiemannDynamics/) | [`b3fa37cc0f18`](https://github.com/will1491/RiemannDynamics/tree/b3fa37cc0f18a23ea66b654ea3f73eb472129010) | 29 | 64 | 5 |

The file headers identify modifications and additions. These include
the Lean and Mathlib compatibility changes and the import changes
described below.

## RiemannDynamics sources in Bolza

Twelve files under [PaperSkeleton](Bolza/PaperSkeleton/) retain Will (Ziang)
Li's notices. The six files in [ThetaChart/Variational](Bolza/PaperSkeleton/ThetaChart/Variational/)
adapt the corresponding files from RiemannDynamics
`Teichmuller/Necessity/Variational/`. Six further files extract lemmas from
the Teichmuller sources at `afb723fcbf6c`. These are
`IntegratedChart/QCComposition` and `ThetaChart/{HolomorphicDerivative,
QCAffineTransport, QCConformalComposition, QCInversionTransport, QCRemovablePoint}`.
The table above records the separate vendored dependency.

## RiemannDynamics changes

The import cuts use the gradient and test Weyl modules directly. They
remove unused imports for modulus symmetrization, the Grötzsch ring,
difference quotients and the star-shaped primitive.

`QC.Defs.ContinuousLog` adapts two statements from Will (Ziang) Li's
`Hyperbolic.PathWinding.LogLiftHomotopy` using TauCeti.
[Adapted file](vendor/RiemannDynamics/RiemannDynamics/QC/Defs/ContinuousLog.lean)

The seven files in the first import cut and the eight files omitted below
carry this notice.
[RiemannDynamics license](vendor/RiemannDynamics/LICENSE)

```text
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
```

## Plane domains and quasiconformal transport

[HolomorphicEquiv](vendor/RiemannDynamics/RiemannDynamics/Uniformization/HolomorphicEquiv.lean)
retains the transfer of simple connectivity and the biholomorphism
theorem for plane domains. It omits the sphere and normal family imports.
[RingModulusTransport](vendor/RiemannDynamics/RiemannDynamics/QC/Regularity/RingModulusTransport.lean)
uses the existing equivalence of geometric and analytic quasiconformality.
It omits the import of `GeometricDilatation` and its dependency `GeometricToACL`.
The two changes remove eight RiemannDynamics modules from the proof.

## Carleson imports

A geometric-series proof was moved from `Carleson/Calculations.lean`
to `Carleson/TwoSidedCarleson/Basic.lean` under the retained license.
[DoublingMeasure](vendor/carleson/Carleson/DoublingMeasure.lean)
uses the extended norm definitions directly.
[WNorm](vendor/carleson/Carleson/ToMathlib/WNorm.lean) omits the
rearrangement formula and the `MemLp.memWLp` corollary.
The two changes remove five Carleson modules from the proof.
The omitted file `Carleson/ToMathlib/MeasureTheory/Measure/NoAtoms/Prod.lean`
carries this notice.
[Carleson license](vendor/carleson/LICENSE)

```text
Copyright (c) 2026 Leo Diedering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leo Diedering
```
