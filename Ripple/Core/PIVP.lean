/-
  Ripple.Core.PIVP — Initial value problems over the reals

  `RealIVP` stores a vector field and initial state over ℝ.
  `RationalPIVP` describes a polynomial initial value problem over ℚ.
  Its coefficients and initial values are rational. The trajectory takes real values.
  `RationalPIVP.toRealIVP` evaluates the polynomial field and casts the initial state.

  References:
  - Shannon (1941), the differential analyzer
  - Bournez-Graça-Pouly (2017): computability and complexity via trajectory length
  - [BAC] §2: Preliminaries
-/

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Topology.MetricSpace.Basic

namespace Ripple

/-- Semantic initial value data in dimension `d`.

  The field may be any function on real state vectors and the initial vector may be real.
  The output is the coordinate at index `output`. Use `RationalPIVP` to require a rational
  polynomial field and rational initial values. -/
structure RealIVP (d : ℕ) where
  /-- The vector field evaluated on a real state. -/
  field : (Fin d → ℝ) → (Fin d → ℝ)
  /-- Initial condition. -/
  init : Fin d → ℝ
  /-- Index of the designated output variable. -/
  output : Fin d

/-- A polynomial initial value problem with rational coefficients and rational initial values.

The finite data consist of one polynomial and one rational number per coordinate,
together with an output index. A solution is supplied separately for the associated
real system `RationalPIVP.toRealIVP`. -/
structure RationalPIVP (d : ℕ) where
  /-- Each component of the vector field is a polynomial in the state
  variables with rational coefficients. -/
  field : Fin d → MvPolynomial (Fin d) ℚ
  /-- Rational initial condition. -/
  init : Fin d → ℚ
  /-- Designated output component. -/
  output : Fin d

namespace RationalPIVP

/-- Evaluate the polynomial vector field on a real state vector. -/
noncomputable def evalField (P : RationalPIVP d) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => (P.field i).eval₂ (Rat.castHom ℝ) x

/-- Evaluate the field over ℝ and cast the initial values. The output index stays fixed. -/
noncomputable def toRealIVP (P : RationalPIVP d) : RealIVP d where
  field := P.evalField
  init := fun i => (P.init i : ℝ)
  output := P.output

@[simp] theorem toRealIVP_output (P : RationalPIVP d) :
    P.toRealIVP.output = P.output := rfl

@[simp] theorem toRealIVP_init (P : RationalPIVP d) (i : Fin d) :
    P.toRealIVP.init i = (P.init i : ℝ) := rfl

/-- The semantic initial condition extracted from a `RationalPIVP` is rational,
in the explicit sense that each component is the cast of a rational number. -/
theorem init_is_rational (P : RationalPIVP d) (i : Fin d) :
    ∃ q : ℚ, P.toRealIVP.init i = (q : ℝ) := ⟨P.init i, rfl⟩

end RationalPIVP

/-- The supplied trajectory has a uniform norm bound for nonnegative times.
  Solution and initial-value conditions are specified separately in `RealIVP.Solution`. -/
def RealIVP.IsBounded (_P : RealIVP d) (sol : ℝ → Fin d → ℝ) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, 0 ≤ t → ‖sol t‖ ≤ M

/-- A real trajectory starting at `P.init` and solving the ODE at every `t ≥ 0`. -/
structure RealIVP.Solution (P : RealIVP d) where
  /-- The trajectory. -/
  trajectory : ℝ → Fin d → ℝ
  /-- Satisfies initial condition. -/
  init_cond : trajectory 0 = P.init
  /-- Satisfies the ODE y'(t) = p(y(t)) for all t ≥ 0. -/
  is_solution : ∀ t : ℝ, 0 ≤ t → HasDerivAt trajectory (P.field (trajectory t)) t

/-- The designated coordinate of the supplied solution converges to α. -/
def RealIVP.Computes (P : RealIVP d) (sol : RealIVP.Solution P) (α : ℝ) : Prop :=
  Filter.Tendsto (fun t => sol.trajectory t P.output) Filter.atTop (nhds α)

end Ripple
