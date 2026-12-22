# Historical experiments and current results

This directory records exploratory work. For the current Lean statements, see
the [theorem index](../PAPERS.md) and the [initial value problem guide](../docs/INITIAL_VALUE_PROBLEMS.md).

## Apéry's constant

[The April 2026 experiments](FINDINGS.md) describe difficulties with particular
constructions. Ripple subsequently obtained a bounded rational polynomial
computation of $\zeta(3)$ by a different construction. The
[Fermi integral proof](../Ripple/Number/AperyFermi.lean) gives a five-coordinate
system and the threshold $2r+6$ in `fermi_certifiedBoundedTimeComputable`.
The conclusions `apery_is_realtime` and `apery_isRTGPACComputable` state the
result for the two error conventions.

## Reciprocal

The April scratch file [InvPosDebug.lean](InvPosDebug.lean) has its own
earlier computability predicate. Its `PIVP` permits an arbitrary real field
and initial vector, now called `RealIVP`. It lies outside the library build.
For the current result use `Ripple.realtime_field_inv` in
[BoundedTime.lean](../Ripple/Core/BoundedTime.lean). It applies to a nonzero
real target and uses certificates with rational polynomial data and
rational initial coordinates.
