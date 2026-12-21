# Analytic number theory tools

Lean 4 libraries on Mathlib: complex analysis, Mahler measure and certified arithmetic. Nothing here is specific to one application.

| Topic | Proves |
|---|---|
| [RealAnalysis](AnalyticTools/RealAnalysis) | Monotonicity lemmas, the radial Poisson kernel, the Fejér kernel, `sinh x / x` |
| [SchurFunctions](AnalyticTools/SchurFunctions) | Schur algorithm, finite Blaschke products, Schur–Cohn reduction, Carlson's coefficient inequalities, distance between Schur functions with a common jet |
| [MahlerMeasure](AnalyticTools/MahlerMeasure) | House and Mahler measure of integer polynomials, the plastic number, resultants, bounds for power sums of roots |
| [Smyth](AnalyticTools/Smyth) | Smyth's theorem: a nonreciprocal irreducible integer polynomial has Mahler measure at least the plastic number |
| [Capacity](AnalyticTools/Capacity) | Chebyshev capacity, Fekete points, Haliste's bound for unions of circular arcs |
| [SlitDisc](AnalyticTools/SlitDisc) | Riemann map of a disc with radial slits, its boundary correspondence, capacity transfer |
| [Rationality](AnalyticTools/Rationality) | Robinson's criterion: an integer power series whose square is a polynomial is rational when its cuts have small capacity; Kronecker's theorem; Graeffe powers |
| [CertifiedArithmetic](AnalyticTools/CertifiedArithmetic) | Interval, ball and Taylor-model arithmetic, a formula checker, Schur–Cohn root tests, irreducibility modulo primes, helpers for commands that emit `decide +kernel` proofs |
| [ThirdParty](AnalyticTools/ThirdParty/DimitrovGraham) | Hankel determinants, Pólya's rationality argument and holomorphic roots, by Michael Graham ([notice](AnalyticTools/ThirdParty/DimitrovGraham/NOTICE.md)) |

Import a topic with `import AnalyticTools.Smyth`, or everything with `import AnalyticTools`.

Lean v4.36.0, Mathlib `fc4f59e5`. Run `lake exe cache get`, then `lake build`.
