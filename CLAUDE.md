# Ripple — Computing with chemical reaction networks in Lean 4

## Mandatory Maintenance Policy

Before importing development changes, editing Technical Report links, or
updating `CHANGELOG.md`, `RELEASE_NOTES.md`, tags, or GitHub Releases, read
`MAINTENANCE.md` completely and follow it. This checkout is the curated public
publication lineage; never merge or push private development history into it.

## What This Is

The [paper and theorem index](PAPERS.md) links the literature to results
across both Lean libraries. It covers analog computation, chemical reaction
networks, protocols, constants, stochastic processes and universal simulation.
For a paper-specific task, check the hypotheses at the linked declaration.
Run `python3 scripts/check_papers.py` after editing a linked result.

## Architecture

```
Ripple/
├── Core/                  — RealIVP, RationalPIVP, time bounds and bounded surrogate compilation
├── Analysis/, ODE/        — Gronwall-type stability; scalar barriers
├── DualRail/              — Dual-rail encoding of polynomial dynamics
├── LPP/                   — Large-population protocols: definitions, compiler, Theorem 17
├── Number/                — Specific real numbers (e, π, ln 2, γ, Catalan, Dottie, ζ(3), ...)
│   ├── Frobenius/         — Regular-singular Frobenius theory
│   └── Modular/           — Modular forms, Φ₄₁, CM evaluation
├── BoundedUniversality/   — GPAC Turing completeness (Bournez–Graça–Pouly)
├── sCRNUniversality/      — Stochastic CRN universality (Soloveichik–Cook–Winfree–Bruck)
├── PopulationProtocol/    — ExactMajority, SSEM, PopProto, PopProtoCommon
├── CTMC/, Kurtz/          — Continuous-time Markov chains; Kurtz mean-field limits
└── Probability/           — Discrete Freedman and Bennett inequalities, lazy steps
Tri/                       — Tri-molecular approximate majority (second Lean library)
```

See the [rename table](docs/refactor/RENAMES.tsv) and the
[initial value problem guide](docs/INITIAL_VALUE_PROBLEMS.md). Keep
`import Ripple.Core.PIVP`. A `RealIVP` allows any real vector field.
A `RationalPIVP` requires a polynomial field with rational coefficients
and rational initial values. The separate `GPAC.PIVP K` has a coefficient
field parameter.

## The Vision

**Frontend:** An LLM agent takes a target number and searches for integral representations.
**Middle:** Lean 4 formal proof infrastructure — encode integrals as ODEs, verify boundedness, prove convergence rate.
**Backend:** (future) ODE simulator to validate constructions numerically.

## Finding the current question

Check [open questions](OPEN_PROBLEMS.md) and [changes](CHANGELOG.md)
against the current source. The [Fermi construction](Ripple/Number/AperyFermi.lean)
already gives a real-time computation of Apéry's constant. See
`fermi_certifiedBoundedTimeComputable` and `apery_is_realtime`.

## Build

```bash
export PATH="$HOME/.elan/bin:$PATH"
cd /path/to/Ripple
lake build
lake build Ripple
```

The second command includes modules outside the two default import closures.

## Conventions

- All proofs follow the Mathlib style guide
- The tree has no `sorry`, no `axiom` declarations and no `native_decide`; keep it that way
- Use Mathlib's ODE and analysis libraries wherever possible
