# When parallel rows of ellipses can be made round

Dave Goel · [Paper](https://doi.org/10.5281/zenodo.24983270) · [Version 1.03](https://doi.org/10.5281/zenodo.24983271) · [Hexagon](https://hexagonmath.org/2612.00831)

**One comparison covers the equivalence in Theorem 1.1.** In each row k ≥ 2 of the paper's explicit family, Nₖ tangent open ellipses span the unit interval. The positive integer row sizes tend to infinity. A single homeomorphism of the sphere takes the complement of their union onto a Schottky set exactly when the series of reciprocals 1/Nₖ converges.

The [independent statement](lean/RegistryChallenge.lean) specifies the ellipses, the ambient sphere and the meaning of a Schottky set. The [proof](lean/Schottky/Threshold.lean) establishes both directions. The library also checks the linear counterexample to Ntalampekos's Problem 3.15, the quadratic example, the tree modulus formula and the contact-chain bound for spherical caps. These are supporting results.

## What is in this repository

- [lean](lean/README.md) contains the proofs, the single comparison, the [proof guide](lean/WHAT_TO_READ.md) and instructions for verification.
- [.github/workflows](.github/workflows) contains the mechanical preflight workflow.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
