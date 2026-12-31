# Formalization of the Bolza surface’s maximality for the first Laplace eigenvalue among hyperbolic surfaces

A Lean formalization of the sharp upper bound for the first positive
Laplace eigenvalue of a closed, connected, orientable hyperbolic surface.
The Bolza surface attains the bound, and equality characterizes it up
to isometry.

We, Keunyoung Jeong and Chul-hee Lee, have been developing a manuscript
and a Lean formalization of this theorem for some time.
Yao Xu recently announced a computer-assisted proof of the genus-two
case, among other results ([Zenodo](https://zenodo.org/records/24730508)).
This prompted us to release our Lean formalization.

## The maximality theorem

Let $X$ be a closed, connected, orientable hyperbolic surface of
curvature $-1$ presented as an oriented quotient of the upper
half-plane, and let $B$ be the Bolza surface. Then

$$
\lambda_1(X) \le \lambda_1(B),
\qquad
\lambda_1(X) = \lambda_1(B) \iff X \text{ is isometric to } B.
$$

The formalization also proves the numerical enclosure

$$
3.83888721 < \lambda_1(B) \le 3.83888726.
$$

### Statements in Lean

All three statements are in [MainResults.lean](MainResults.lean).
The Lean surface type is [Model.Surface](Bolza/PaperSkeleton/Model.lean).
Import `Bolza` to use the theorems.

| Declaration | What it proves |
| --- | --- |
| `Bolza.genusTwoMaximality` | Sharp upper bound and equality criterion for surfaces of genus two |
| `Bolza.allGenusMaximality` | Sharp upper bound and equality criterion for every surface in `Model.Surface` |
| `Bolza.bolzaEigenvalueBounds` | The numerical enclosure for the Bolza eigenvalue |

~~~lean
import Bolza

open Bolza.PaperSkeleton.Model

example (X : Surface) :
    lambda1 X ≤ lambda1 Bolza.bolza ∧
      (lambda1 X = lambda1 Bolza.bolza ↔ Isometric X Bolza.bolza) :=
  Bolza.allGenusMaximality X
~~~

## Axioms and dependencies

The three public theorems depend only on `propext`, `Classical.choice`,
and `Quot.sound`. [MainResults.lean](MainResults.lean) states the
theorems and prints their transitive axioms.

The [Lake manifest](lake-manifest.json) pins Mathlib and TauCeti.
The repository vendors selected Carleson modules for measure theory
and analysis, and RiemannDynamics modules for quasiconformal analysis.
[Vendored sources](vendor/) · [Source revisions, changes, and notices](PROVENANCE.md)

## Verification

With Elan and Git installed, run from the repository root. On Linux,
check the per-process mapping limit with `cat /proc/sys/vm/max_map_count`
before starting. The final imports can exceed 65,530 mappings in one
process. Reducing build parallelism can ease RAM pressure. The mapping
limit applies to each process.

~~~sh
lake build
~~~

Compare the axiom output for each theorem with the three names above.
Keep the checked-in manifest. If Lake warns about Mathlib's input
revision, the resolved revision in the manifest matches the pin in
[lakefile.toml](lakefile.toml).

## License

The project uses the [Apache License 2.0](LICENSE). The
[source notices](PROVENANCE.md) identify the licenses and credits for
the included third-party material.
