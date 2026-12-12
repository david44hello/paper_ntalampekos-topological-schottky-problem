# Making parallel rows of ellipses round

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_ntalampekos-topological-schottky-problem).

The comparison covers one theorem, `Schottky.chains_threshold`. For the explicit open ellipses with positive integer row sizes tending to infinity, a single sphere homeomorphism takes the full residual set onto a Schottky set if and only if the sum of the reciprocal row sizes converges. The proof uses Lean's standard axioms and Mathlib. The library also proves the linear counterexample, the quadratic example, and supporting results about trees and spherical caps. See [What to read](WHAT_TO_READ.md) for the precise scope.

## How to verify

Install [Elan](https://leanprover-community.github.io/get_started.html), Git, ripgrep, Python 3 and GNU coreutils. Run the following from this directory in Bash. Elan and Lake use the versions pinned here.

```sh
./scripts/check.sh
```

The final line is `Verified 75 named axiom reports. Comparison targets covered: 1.` The single open proof in the independent statement file is intentional. The [guide](WHAT_TO_READ.md#comparison) describes the separate comparison of that statement with the proof.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0. See [LICENSE](LICENSE).
