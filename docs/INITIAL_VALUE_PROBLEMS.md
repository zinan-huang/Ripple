# Initial value problems in Ripple

A system has a vector field, an initial state and a designated output coordinate.
The data allowed in the field and the initial state determine which claims it
can support. In all three rows the state evolves in ℝᵈ.

| Core type | Field | Initial state | Use |
| --- | --- | --- | --- |
| [`RealIVP d`](../Ripple/Core/PIVP.lean) | Any map ℝᵈ → ℝᵈ | Any vector in ℝᵈ | State and analyze a differential equation |
| [`RationalPIVP d`](../Ripple/Core/PIVP.lean) | A polynomial over ℚ per coordinate | A vector in ℚᵈ | Supply finite rational data for a computation |
| [`RationalPIVPFamily n d m`](../Ripple/Core/ShiftedClockCompilation.lean) | A polynomial over ℚ per coordinate | Polynomials over ℚ evaluated at an input in ℝⁿ | Compute a function with m outputs |

IVP means *initial value problem*. The first P in PIVP means *polynomial*.
In `RationalPIVP` the word *rational* applies to the coefficients and the
initial state. For example, $x'=-x$ with $x(0)=1$ has rational data, yet $x(1)=e^{-1}$ is
irrational. For a family, even the initial state after evaluating the input can
be irrational. The initial polynomial $a(u)=u$ has rational coefficients and
gives $a(\sqrt{2})=\sqrt{2}$.

## Evaluating a polynomial system

```lean
import Ripple.Core.PIVP

open Ripple

variable {d : ℕ} (P : RationalPIVP d)

#check P.field
#check P.init
#check P.toRealIVP
#check RealIVP.Solution P.toRealIVP

example (i : Fin d) : P.toRealIVP.init i = (P.init i : ℝ) := rfl
example : P.toRealIVP.output = P.output := rfl
```

`P.toRealIVP` evaluates the polynomials at real states, casts the initial
coordinates and preserves the output index. Going back requires evidence that
the field and initial vector have the stipulated rational data.

## What a certificate adds

Consider the scalar equation $x'=0$ with $x(0)=α$. Its output is $α$ for all
times. A real initial state could therefore encode any answer in advance.
A `RealIVP` is useful when analyzing an equation. The
[computability predicates](../Ripple/Core/BoundedTime.lean) require a
`CertifiedBoundedTimeComputable` witness with a `RationalPIVP`.

In addition to that description the witness gives a continuous trajectory
on the real line, a solution of the initial value problem at nonnegative
times, a uniform bound there and a real threshold $μ(r)$ for each natural $r$.
Every real $t>μ(r)$ must satisfy $|y_j(t)-α|<e^{-r}$ at the chosen output $j$.
The derivative at zero is two-sided. The threshold can be negative.
Real-time computation requires $μ(r)≤C(r+1)$ for a positive constant $C$.

The [other real-time convention](../Ripple/Core/RealTimeGPAC.lean) imposes
integer coefficients and a zero initial state. Its error bound is $2^{-t}$
for every real $t≥1$. The equivalence theorem compares what the two classes
compute. The system, dimension and trajectory may change.

In the [example of ζ(3)](../Ripple/Number/AperyFermi.lean),
`fermi_integral_eq_zeta3` identifies a limit.
`fermi_certifiedBoundedTimeComputable` supplies the five-coordinate rational
polynomial system with threshold $2r+6$. The two conclusions
`apery_is_realtime` and `apery_isRTGPACComputable` use the two conventions.

The two named witnesses in that example keep their original names.
[`fermiPIVP`](../Ripple/Number/AperyFermi.lean#L115) has type
`RealIVP fermiDim`. [`fermiPolyPIVP`](../Ripple/Number/AperyFermi.lean#L1206)
has type `RationalPIVP fermiDim`. The lemmas `fermiPolyPIVP_evalField` and
`fermiPolyPIVP_init` identify the evaluated field and the initial conditions
of the two descriptions. Both select the coordinate `sIdx`.

Keep named constructions intact when migrating a proof. For example,
[`Algebraic.minPolyPIVP P`](../Ripple/LPP/MinPolyData.lean#L40)
uses the polynomial supplied to the minimal-polynomial construction.
Here `minPoly` names the construction. Its result type, `RationalPIVP 1`,
specifies the data for $x'=P(x)$ with $x(0)=0$. The definition accepts
any $P$ with integer coefficients. The application to algebraic numbers
adds the hypotheses on $P$.

## Updating existing code

Keep `import Ripple.Core.PIVP`. Inside the `Ripple` namespace, use the following
changes for code written against the earlier release.

| Earlier spelling | Current spelling |
| --- | --- |
| `PIVP d` | `RealIVP d` |
| `PolyPIVP d` | `RationalPIVP d` |
| `PolyPIVPFamily n d m` | `RationalPIVPFamily n d m` |
| `PIVP.Solution P.toPIVP` | `RealIVP.Solution P.toRealIVP` |
| `CRN.toPIVP` | `CRN.toRealIVP` |
| `GPAC.PIVP.ofPolyPIVP` under `BoundedUniversality` | `GPAC.PIVP.ofRationalPIVP` |

The [rename table](refactor/RENAMES.tsv) records the old and new qualified names.
Use the longest matching prefix. The projections keep the names `output`,
`field` and `init`. Check the type of the receiver before replacing a name.

Lean generates the parent projection of
[`CRN d`](../Ripple/Core/CRNPipeline.lean#L31) from its `extends RealIVP d`
clause. For `c : CRN d`, the expression `c.toRealIVP` simply returns
the stored real system. The additional field `c.nonneg` asserts that
each **initial** concentration is nonnegative. A bound along the trajectory
and a mass-action decomposition require separate evidence.

The [GPAC simulation library](../Ripple/BoundedUniversality/GPAC/PIVP.lean)
has its own `Ripple.BoundedUniversality.GPAC.PIVP K`. Its coefficient
field is a parameter and its initial state can depend on a natural number.
`GPAC.PIVP.ofRationalPIVP` copies the field and uses the same initial
vector for every input. The GPAC record has no designated output coordinate.
Changing only the output therefore gives the same GPAC record.

```lean
import Ripple.BoundedUniversality.GPAC.PIVP

open Ripple
open Ripple.BoundedUniversality

example {d : ℕ} (P : RationalPIVP d) (j : Fin d) :
    GPAC.PIVP.ofRationalPIVP { P with output := j } =
      GPAC.PIVP.ofRationalPIVP P := rfl
```

The GPAC family and its `CompileState.toPIVP` conversion keep their names.
