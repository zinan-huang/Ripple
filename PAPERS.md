# Papers and theorems in Ripple

What can a polynomial differential system compute with rational coefficients and rational initial values? When can a population protocol produce the same output, and what can a finite random population guarantee? The two Lean libraries [Ripple](Ripple.lean) and [Tri](Tri.lean) address these questions from different directions.

This index links **198 selected declarations in 130 modules** to their mathematical sources. Each link opens the declaration in this tree. Each row names one result, which may be a construction, an implication under hypotheses, a corrected statement or a specialization. Read the signature for the exact quantifiers and constants.

The 44 groups distinguish 24 research papers, two preprints, three books, six supporting results, three classical results and six Ripple developments. A paper can contribute several results. A source cited for background need not supply a theorem. The [report cross-reference](#report-references) accounts for all 25 entries in the earlier bibliography.

## Reading routes

| Topic | Groups | Results |
| --- | ---: | ---: |
| [Real numbers, clocks and chemical readouts](#topic-analog) | 7 | 43 |
| [Continuum computations and protocol design](#topic-protocol) | 6 | 37 |
| [Constants, recurrences and modular identities](#topic-numbers) | 7 | 33 |
| [Stochastic processes and approximation](#topic-limits) | 13 | 27 |
| [Universal simulation and coverability](#topic-simulation) | 2 | 18 |
| [From finite schedules to probability laws](#topic-probability) | 4 | 13 |
| [Majority, ranking and self-stabilization](#topic-majority) | 5 | 27 |

For a first example, follow the [two clocks](#source-2) to [Apéry’s constant](#source-25). For a finite population, start with [the scheduler](#source-41) and follow the [stabilization bound](#source-8). For large populations, compare the [fluid limit](#source-12), [finite-dimensional fluctuations](#source-13a) and [strong approximation](#source-14).

See the [initial value problem guide](docs/INITIAL_VALUE_PROBLEMS.md), [open questions](OPEN_PROBLEMS.md) and [release history](CHANGELOG.md). Run `python3 scripts/check_papers.py` after moving or renaming a linked declaration.

For examples beyond the selection, see [Further results in the libraries](#further-results-in-the-libraries).

<a id="topic-analog"></a>

## Real numbers, clocks and chemical readouts

<a id="source-1"></a>

### Rational constants and field operations

**Huang, Klinge, Lathrop, Li and Lutz (2019)** · Research paper

*[Real-time computability of real numbers by chemical reaction networks](https://doi.org/10.1007/s11047-018-9706-x)*

X. Huang, T. H. Klinge, J. I. Lathrop, X. Li and J. H. Lutz. Natural Computing 18, 63–73 (2019).

Ripple states these closures for signed real outputs of bounded rational polynomial systems with a linear modulus. The inverse and quotient require a nonzero divisor. The single-species realization is a separate result.

| Lean declaration | Result |
| --- | --- |
| [`Ripple.realtime_subfield`](Ripple/Core/BoundedTime.lean#L1650) | The real-time computable numbers form a subfield of ℝ (Theorem 4.9) |
| [`Ripple.realtime_rat_const`](Ripple/Core/BoundedTime.lean#L769) | Real-time computation of rational constants |
| [`Ripple.realtime_field_add`](Ripple/Core/BoundedTime.lean#L696) | Real-time closure under addition |
| [`Ripple.realtime_field_mul`](Ripple/Core/BoundedTime.lean#L727) | Real-time closure under multiplication |
| [`Ripple.realtime_field_sub`](Ripple/Core/BoundedTime.lean#L1638) | Real-time closure under subtraction |
| [`Ripple.realtime_field_div`](Ripple/Core/BoundedTime.lean#L1631) | Real-time closure under division |
| [`Ripple.realtime_field_inv`](Ripple/Core/BoundedTime.lean#L1620) | Real-time computation of the reciprocal |
| [`Ripple.realtime_field_neg`](Ripple/Core/BoundedTime.lean#L814) | Real-time computability is closed under negation |

<a id="source-2"></a>

### Real-time equivalence

**Huang, Klinge and Lathrop (2019)** · Research paper

*[Real-time equivalence of chemical reaction networks and analog computers](https://doi.org/10.1007/978-3-030-26807-7_3)*

X. Huang, T. H. Klinge and J. I. Lathrop. DNA Computing and Molecular Programming (2019), 37–53.

The first equivalence changes the initial conditions, coefficient domain and error clock. The zero-initialized mass-action readout requires a positive target. Track the constant offset through the conversion.

| Lean declaration | Result |
| --- | --- |
| [`Ripple.IsRTGPACComputable.isRealTimeComputable`](Ripple/Core/RealTimeGPAC.lean#L171) | From the real-time GPAC clock to a linear time modulus |
| [`Ripple.IsRealTimeComputable.isRTGPACComputable`](Ripple/Core/RealTimeGPAC.lean#L200) | From a linear time modulus to an integer GPAC with zero initial state |
| [`Ripple.isRealTimeComputable_iff_rtgpac`](Ripple/Core/RealTimeGPAC.lean#L311) | Two definitions of real-time analog computability agree |
| [`Ripple.IsRealTimeComputable.zero_init_decomposition`](Ripple/Core/InitShift.lean#L175) | Separating a rational initial output from the real-time computation |
| [`Ripple.IsRealTimeComputable.isPolyTimeCRNComputable_one`](Ripple/Core/CRNReadout.lean#L764) | Real-time computation by a zero-initialized mass-action system |
| [`Ripple.DualRail.polynomialScaleDualRail_bounded`](Ripple/DualRail/PolynomialScaleDualRailBounded.lean#L845) | Polynomial-scale dual rail has bounded nonnegative rails and exact decoding |
| [`Ripple.CertifiedBoundedTimeComputable.toDualRail`](Ripple/DualRail/PolynomialScaleDualRailBounded.lean#L1035) | A zero-initialized computation has an exact dual-rail normal form |
| [`Ripple.CertifiedBoundedTimeComputable.dna25_shift_dualRail`](Ripple/DualRail/PolynomialScaleDualRailBounded.lean#L1133) | Shifting the initial state gives a zero-initialized dual-rail computation |

<a id="source-17"></a>

### A positive-limit filter

**Anderson and Joshi (2024)** · Preprint

*[Chemical mass-action systems as analog computers — implementing arithmetic computations at specified speed](https://arxiv.org/abs/2404.04396v2)*

D. F. Anderson and B. Joshi (2024).

Ripple analyzes the logistic readout and gives an explicit delay for a continuous bounded input with positive limit. Its initial value is one. A two-filter construction handles zero initialization.

| Lean declaration | Result |
| --- | --- |
| [`Ripple.CRNReadout.ajReadout_spec`](Ripple/Core/CRNReadout.lean#L317) | A quantitative logistic readout for an input with a positive limit |

<a id="source-20"></a>

### Selective dual rail

**Haisler, Huang, Migunov, Mohammed and Provence (UCNC 2025)** · Research paper

*[A Selective Dual-Railing Technique for General-Purpose Analog Computers](https://doi.org/10.1007/978-3-032-15641-9_26)*

N. Haisler, X. Huang, A. Migunov, K. Mohammed and G. Provence, UCNC 2025, LNCS 16364 (2026), 397–402.

Guarded coordinates and the least infected set explain which signs have to be represented by pairs of species. The explicit boundedness estimate is a supporting result in Ripple.

| Lean declaration | Result |
| --- | --- |
| [`Ripple.DualRail.guarded_affects`](Ripple/DualRail/InfectionGraph.lean#L174) | Self-guarding of unsplit coordinates in selective dual rail |
| [`Ripple.DualRail.infectedSet_minimal`](Ripple/DualRail/InfectionGraph.lean#L236) | Least infection closure for selective dual rail |
| [`Ripple.DualRail.constantAnnihilation_bounded_pos_explicit`](Ripple/DualRail/ConstantAnnihilationExplicit.lean#L52) | Bounded dual rail with one positive constant annihilation rate |

<a id="source-4"></a>

### Bounded analog complexity

**Chen and Huang (2026)** · Research paper

*[Bounded Analog Complexity](https://doi.org/10.4230/LIPIcs.DNA.32.14)*

H.-L. Chen and X. Huang. DNA Computing and Molecular Programming (2026), Article 14.

Bounded compilation, finite blow-up times, exact moduli of particular systems and positive-base exponentiation have separate statements. Ripple also gives quantitative extensions, including two clock constructions and the cost of zero-initialized readout. Sharp thresholds for a fixed computation of 1 give no lower bound for all computations of that number.

| Lean declaration | Result |
| --- | --- |
| [`Ripple.RationalPIVP.exists_norm_deriv_le_of_norm_le`](Ripple/Core/ArcLength.lean#L74) | Uniform speed bound for a polynomial field on a bounded region |
| [`Ripple.RationalPIVP.arcLength_le_of_bounded`](Ripple/Core/ArcLength.lean#L143) | Linear growth of arc length along a bounded solution |
| [`Ripple.bounded_compilation`](Ripple/Core/Compilation.lean#L200) | Replacing a convergent polynomial computation by a bounded one |
| [`Ripple.isGPACComputable_iff_isCRNComputable`](Ripple/Core/Compilation.lean#L212) | Bounded and unrestricted polynomial computations have the same limits |
| [`Ripple.isCRNComputable_blowupTime`](Ripple/Core/SurrogateCompilationBlowup.lean#L460) | Computability of a finite blow-up time |
| [`Ripple.bounded_compilation_polyTime`](Ripple/Core/Compilation.lean#L225) | A polynomial waiting-time bound from joint time and length estimates |
| [`Ripple.isPolyTimeCRNComputable_iff`](Ripple/Core/CRNReadout.lean#L757) | The same polynomial degree suffices for analog and chemical computations |
| [`Ripple.crn_of_certified`](Ripple/Core/CRNReadout.lean#L587) | An explicit delay bound for the zero-initialized chemical readout |
| [`Ripple.CRNReadout.doubleInversion_spec`](Ripple/Core/CRNReadout.lean#L403) | Two inverse filters with zero initial values |
| [`Ripple.isCRNComputable_rpow`](Ripple/Core/PowerClosure.lean#L590) | Raising a positive computable base to a computable power |
| [`Ripple.isPolyTimeComputable_rpow`](Ripple/Core/PowerClosure.lean#L601) | Polynomial-time closure under real powers |
| [`Ripple.isPolyTimeCRNComputable_rpow`](Ripple/Core/CRNReadout.lean#L786) | A single chemical output for a real power |
| [`Ripple.Constructible.polyFamily_certified`](Ripple/Core/Constructible.lean#L88) | Exact polynomial thresholds in two coordinates |
| [`Ripple.Constructible.lambert_certified`](Ripple/Core/Constructible.lean#L480) | An exact threshold from the Lambert W system |
| [`Ripple.Constructible.tower_certified`](Ripple/Core/Constructible.lean#L280) | Exact thresholds for an iterated logarithm system |
| [`Ripple.MaximalPIVP.isCRNComputable_maximalTime_certified`](Ripple/Core/MaximalPIVP.lean#L809) | The joint-clock compiler computes a finite maximal lifetime |
| [`Ripple.bounded_compilation_productClock_polyTime_certified`](Ripple/Core/ProductClockCompilation.lean#L328) | Product-clock compilation with rational data in dimension $1+d(N+1)$ |
| [`Ripple.bounded_compilation_polyTime_clock_certified`](Ripple/Core/BACJournalStrong.lean#L179) | Joint-clock compilation retains the exact transported modulus |
| [`Ripple.rpow_certified`](Ripple/Core/PowerClosure.lean#L284) | The squared-input power compiler computes α to the real power β |
| [`Ripple.SelectiveDualRail.rpow_selective`](Ripple/Core/SelectiveDualRail.lean#L1110) | Selective dual rail gives a nonnegative reaction-system realization of real powers |

<a id="source-31"></a>

### A retained output

**Ripple extension** · Ripple development

*Selective dual rail with a retained multiplicative output*

This selective construction assumes an auxiliary trajectory. It has a different initial-value convention from the all-zero chemical readout. See the [release notes for these extensions](https://github.com/zinan-huang/Ripple/blob/f344d588c690fd68f4ca80751e4ad3265610c530/RELEASE_NOTES.md).

| Lean declaration | Result |
| --- | --- |
| [`Ripple.SelectiveDualRail.exists_solution_of_auxiliary`](Ripple/Core/SelectiveDualRail.lean#L740) | Selective dual rail with an unsplit scalar output |

<a id="source-19"></a>

### No collapse from zero initialization

**Ripple research note** · Ripple development

*[Zero-initialized reaction systems and non-collapse](https://github.com/zinan-huang/Ripple/blob/f344d588c690fd68f4ca80751e4ad3265610c530/notes/zero-init-no-collapse.pdf)*

In a bounded system of mass-action form starting at zero, a species that becomes positive is eventually bounded below by a positive constant. Convergence of the output to zero forces that output to vanish throughout forward time.

| Lean declaration | Result |
| --- | --- |
| [`Ripple.zero_init_no_collapse`](Ripple/Core/ZeroInitPositivity.lean#L1572) | Persistence of a species that becomes positive |
| [`Ripple.zero_of_limit_is_trivial`](Ripple/Core/ZeroInitPositivity.lean#L1587) | An output converging to zero vanishes throughout |

<a id="topic-protocol"></a>

## Continuum computations and protocol design

<a id="source-18"></a>

### Derandomization

**Bournez, Fraigniaud and Koegler (2012)** · Research paper

*[Computing with large populations using interactions](https://doi.org/10.1007/978-3-642-32589-2_23)*

O. Bournez, P. Fraigniaud and X. Koegler. Mathematical Foundations of Computer Science, 234–246 (2012).

Uniform replication takes equilibria to equilibria. The continuum extension transports the marked limit of a computation. Full convergence of every replicated coordinate from arbitrary starting points would require a separate argument.

| Lean declaration | Result |
| --- | --- |
| [`Ripple.derandomize_preserves_equilibrium`](Ripple/LPP/Derandomization.lean#L2214) | Uniform replication preserves a simplex equilibrium |
| [`Ripple.derandomize_preserves_continuum_computation`](Ripple/LPP/Derandomization.lean#L2293) | Preservation of the marked limit under deterministic replication |

<a id="source-3"></a>

### Computations on the simplex

**Huang and Huls (2022)** · Research paper

*[Computing real numbers with large-population protocols having a continuum of equilibria](https://doi.org/10.4230/LIPIcs.DNA.28.7)*

X. Huang and R. N. Huls. DNA Computing and Molecular Programming (2022), Article 7.

The compiler passes through a quadratic field, a bounded output with room to spare, a symmetric lift and a rational transition rule. The two directions together identify deterministic protocol outputs with bounded analog outputs in the closed unit interval. Theorem 17 eliminates rational randomness. See also the instances under constants. The [erratum](https://github.com/zinan-huang/Ripple/blob/f344d588c690fd68f4ca80751e4ad3265610c530/paper/ERRATA.md) distinguishes the earlier formulation from the current theorem.

| Lean declaration | Result |
| --- | --- |
| [`Ripple.isLPPComputable_iff_isPLPPComputable`](Ripple/LPP/Determinization.lean#L74) | Deterministic and probabilistic large-population protocols compute the same reals |
| [`Ripple.isLPUPComputable_iff_rat`](Ripple/LPP/Stages.lean#L3855) | The exact range of unimolecular protocols |
| [`Ripple.lpp_product`](Ripple/LPP/Product.lean#L307) | Closure of deterministic protocols under products |
| [`Ripple.algebraic_lpp_computable`](Ripple/LPP/AlgebraicLPP.lean#L42) | Algebraic numbers as marked proportions |
| [`Ripple.lpp_to_gpac`](Ripple/LPP/ToGPAC.lean#L145) | Compiling a deterministic protocol into a bounded analog computation |
| [`Ripple.lpp_to_gpac_with_modulus`](Ripple/LPP/ToGPAC.lean#L150) | Transporting a protocol time modulus to a bounded polynomial system |
| [`Ripple.bounded_crn_is_lpp_computable`](Ripple/LPP/BoundedLPP.lean#L29) | A bounded mass-action certificate gives a deterministic protocol |
| [`Ripple.IsCRNComputable.isLPPComputable`](Ripple/Core/CRNReadout.lean#L774) | From a bounded polynomial computation to a deterministic protocol |
| [`Ripple.stage1_vvariable_rat`](Ripple/LPP/Compiler.lean#L92) | Quadratic reduction of a certified reaction system with exact output and modulus |
| [`Ripple.Saturating.saturating_surrogate_cbtc`](Ripple/LPP/SaturatingSurrogate.lean#L2922) | A saturating surrogate creates uniform output slack below one |
| [`Ripple.stage2_ode_from_room`](Ripple/LPP/Stage2Convergence.lean#L410) | Conservative cubic dilation preserves the error modulus under trajectory slack |
| [`Ripple.CubicTransfers.symmetricLift_halfProduct_hasDerivAt`](Ripple/LPP/SymmetricSquaring.lean#L571) | The upper-triangular half-product lift intertwines cubic and quadratic reaction fields |
| [`Ripple.halfProduct_readout`](Ripple/LPP/Compiler.lean#L309) | The weighted half-product readout recovers the original output on the simplex |
| [`Ripple.isPLPPComputable_of_stage1`](Ripple/LPP/Compiler.lean#L365) | A rational quadratic computation with strict room yields a probabilistic large-population protocol |

<a id="source-21"></a>

### The three-state example

**Huang and Migunov (2024)** · Research paper

*[A General Purpose Analog Computer to Population Protocol Compiler](https://doi.org/10.1145/3637543.3654758)*

X. Huang and A. N. Migunov, 21st ACM International Conference on Computing Frontiers Workshops and Special Sessions (2024).

The canonical start (1, 0, 0) leads to the target. A corner basin contains interior initial conditions with readout limit 1. The source does not give an unconditional classification of all interior trajectories.

| Lean declaration | Result |
| --- | --- |
| [`Ripple.CF24.cf24_readout_canonical`](Ripple/LPP/CF24Canonical.lean#L304) | Canonical readout limit for the Huang–Migunov protocol |
| [`Ripple.CF24.cf24_canonical_basin_entry`](Ripple/LPP/CF24Canonical.lean#L143) | Finite-time entry into the sharp Lyapunov basin |
| [`Ripple.CF24.cf24_corner_readout_tendsto_one`](Ripple/LPP/CF24Interior.lean#L277) | Readout tends to one near the third vertex |

<a id="source-22"></a>

### Non-autocatalytic protocols

**Ripple protocol constructions** · Ripple development

*Population protocols to non-autocatalytic protocols*

Separate the quartic realization criterion, the quadratic protocol pipeline, squaring, stability and the layer-copy construction. The readout obstruction concerns a specified lift and domain. The transfer results concern the continuum balance equation. A positive transferred exponent needs positive limiting slack.

| Lean declaration | Result |
| --- | --- |
| [`Ripple.NAPTransport.exists_nap_realizing_of_C1C2`](Ripple/LPP/NAPCriterion.lean#L370) | Sufficient coefficient signs for a non-autocatalytic cubic lift |
| [`Ripple.NAPTransport.realizes_nonpos_of_unique_pair`](Ripple/LPP/NAPTransport.lean#L414) | Necessary sign for a coordinate present in every reactant splitting |
| [`Ripple.NAPTransport.pp_to_nap_ode_of_init`](Ripple/LPP/NAPPipelineInit.lean#L213) | Cubic non-autocatalytic simulation of quadratic population protocols |
| [`Ripple.NAPTransport.squaring_iff`](Ripple/LPP/NAPSquaring.lean#L865) | Exact criterion for a non-autocatalytic quadratic lift |
| [`Ripple.NAPTransport.normal_stability_interior`](Ripple/LPP/NAPTheoremFour.lean#L56) | Normal spectral stability at an interior lifted equilibrium |
| [`Ripple.NAPTransport.normal_stability_boundary`](Ripple/LPP/NAPTheoremFourPrime.lean#L800) | Normal spectral stability at any simplex equilibrium |
| [`Ripple.NAPTransport.LayerCopy.pp_to_nap_layer_copy_of_init`](Ripple/LPP/NAPLayerCopyPipeline.lean#L263) | Three-layer non-autocatalytic compilation with a marked readout |
| [`Ripple.NAPTransport.LayerCopy.pp_to_nap_layer_copy_exact`](Ripple/LPP/NAPExactClock.lean#L187) | Exponential error bound for a lifted marked readout |
| [`Ripple.NAPTransport.MarkedObstruction.no_marked_readout_on_simplex`](Ripple/LPP/NAPMarkedReadoutObstruction.lean#L272) | Obstruction to an exact marked readout on the plain cubic lift |

<a id="source-23"></a>

### Generalized Ehrenfest urns

**Albenque and Gerin (2012)** · Research paper

*[On the algebraic numbers computable by some generalized Ehrenfest urns](https://arxiv.org/abs/1104.5643)*

M. Albenque and L. Gerin, Discrete Mathematics & Theoretical Computer Science 14(2) (2012), 271–284. arXiv:1104.5643.

The results include symmetry, density, rational cases and a degree-constrained algebraicity statement. They use the urn-specific computability predicate.

| Lean declaration | Result |
| --- | --- |
| [`Ripple.IsEhrenfestComputable.symmetric`](Ripple/LPP/EhrenfestUrn.lean#L846) | Symmetry of the generalized Ehrenfest-computable reals |
| [`Ripple.ehrenfest_dense`](Ripple/LPP/EhrenfestUrn.lean#L1298) | Density of generalized Ehrenfest-computable reals |
| [`Ripple.ehrenfest_computable_rationals_forward`](Ripple/LPP/EhrenfestUrn.lean#L30661) | Only five rationals are Ehrenfest-computable |
| [`Ripple.ehrenfest_computable_rationals_backward`](Ripple/LPP/EhrenfestUrn.lean#L30701) | The five attainable rational urn limits |
| [`Ripple.isEhrenfestComputable_algebraic_of_degree`](Ripple/LPP/EhrenfestAlgebraicDegrees.lean#L36) | An Ehrenfest-computable algebraic number of each positive degree |

<a id="source-24"></a>

### Divisibility in the Catalan equation

**Cassels (1960)** · Research paper

*On the equation aˣ − bʸ = 1. II*

J. W. S. Cassels, Proceedings of the Cambridge Philosophical Society 56 (1960), 97–103.

The elementary descent supplies divisibility results under the displayed arithmetic hypotheses. The full Catalan conjecture goes beyond these statements. Catalan’s constant is a different subject.

| Lean declaration | Result |
| --- | --- |
| [`Ripple.LPP.CasselsClassical.cassels_lemma_1_add`](Ripple/LPP/CasselsClassical.lean#L103) | Cassels’ gcd bound for the alternating cyclotomic quotient |
| [`Ripple.LPP.CasselsClassical.cassels_lemma_2_minus`](Ripple/LPP/CasselsClassical.lean#L570) | Cassels’ divisibility of the smaller-base predecessor |
| [`Ripple.cassels_upper_divisor_nat_elementary`](Ripple/LPP/CasselsElementary.lean#L10981) | Cassels’ cross-divisibility for the larger power’s base |
| [`Ripple.cassels_upper_divisor_nat_elementary_of_p_lt_q`](Ripple/LPP/CasselsElementary.lean#L11047) | Cassels’ divisor theorem in the increasing-exponent case |

<a id="topic-numbers"></a>

## Constants, recurrences and modular identities

<a id="source-25"></a>

### Concrete real numbers

**Ripple constructions** · Ripple development

*Computable constants in Ripple*

Distinguish an analog computation of π from a protocol for π/4, and a computation of e from a protocol for 1/e. The five-coordinate Fermi construction for ζ(3) gives threshold 2r + 6. The separate adaptation theorem assumes estimates. The series uniqueness result concerns an obstruction to a recurrence-based route. Read the [Fermi construction](Ripple/Number/AperyFermi.lean) alongside [the class predicates](Ripple/Core/BoundedTime.lean). The convergence proof alone gives a limit. The certificate supplies rational data, a uniform bound and a rate.

| Lean declaration | Result |
| --- | --- |
| [`Ripple.Number.euler_is_realtime`](Ripple/Number/Euler.lean#L207) | Euler’s number is real-time computable |
| [`Ripple.Number.inv_e_is_lpp_computable`](Ripple/Number/InvECertified.lean#L376) | The reciprocal of Euler’s number is computable by a deterministic large-population protocol |
| [`Ripple.Number.pi_is_realtime`](Ripple/Number/PiCertified.lean#L211) | Pi is real-time computable |
| [`Ripple.Number.pi_quarter_is_lpp_computable`](Ripple/Number/PiCertified.lean#L341) | Pi divided by four is computable by a deterministic large-population protocol |
| [`Ripple.Number.ln2_is_realtime`](Ripple/Number/Ln2Certified.lean#L257) | The natural logarithm of two is real-time computable |
| [`Ripple.Number.ln2_is_lpp_computable`](Ripple/Number/Ln2Certified.lean#L360) | The natural logarithm of two is computable by a deterministic large-population protocol |
| [`Ripple.Number.euler_gamma_is_realtime`](Ripple/Number/EulerGamma.lean#L1026) | The Euler–Mascheroni constant is real-time computable |
| [`Ripple.Number.euler_gamma_is_lpp_computable`](Ripple/Number/EulerGammaLPP.lean#L16) | The Euler–Mascheroni constant is computable by a deterministic large-population protocol |
| [`Ripple.Number.catalan_is_realtime`](Ripple/Number/CatalanCertified.lean#L640) | Catalan’s constant is real-time computable |
| [`Ripple.Number.catalan_is_lpp_computable`](Ripple/Number/CatalanCertified.lean#L763) | Catalan’s constant is computable by a deterministic large-population protocol |
| [`Ripple.Number.exists_dottie_lpp`](Ripple/Number/DottieCertified.lean#L314) | The Dottie number is computable by a deterministic large-population protocol |
| [`Ripple.Number.fermi_certifiedBoundedTimeComputable`](Ripple/Number/AperyFermi.lean#L1290) | A five-variable rational polynomial ODE computes Apéry’s constant with modulus 2r + 6 |
| [`Ripple.Number.apery_real_time_from_adaptation`](Ripple/Number/AperyBounded.lean#L1204) | Conditional real-time computation from the Apéry generating-function adaptation |
| [`Ripple.Number.Ramanujan1914.unique_solution_of_recurrence`](Ripple/Number/Ramanujan1914.lean#L138) | The Ramanujan-series coefficient recurrence has a one-dimensional solution space |
| [`Ripple.Number.fermi_integral_eq_zeta3`](Ripple/Number/AperyFermi.lean#L1013) | The limit of the Fermi integral |
| [`Ripple.Number.fermi_abs_sub_zeta3_le`](Ripple/Number/AperyFermi.lean#L1235) | A uniform bound on the remaining tail |
| [`Ripple.Number.fermi_convergence`](Ripple/Number/AperyFermi.lean#L1270) | The five-coordinate system reaches the required precision |
| [`Ripple.Number.apery_is_realtime`](Ripple/Number/AperyFermi.lean#L1307) | Real-time computation of ζ(3) |
| [`Ripple.Number.apery_isRTGPACComputable`](Ripple/Number/AperyFermi.lean#L1318) | An integer, zero-initialized clock for ζ(3) |

<a id="source-26"></a>

### Apéry’s sequences

**van der Poorten (1979)** · Research paper

*A Proof that Euler Missed… Apéry’s Proof of the Irrationality of ζ(3)*

Alfred van der Poorten. Mathematical Intelligencer 1, 195–203 (1979).

These are the two recurrences, a telescoping identity and the ratio limit in the account of Apéry’s proof. Irrationality requires further steps. The constant also has an independent computation by a bounded polynomial system.

| Lean declaration | Result |
| --- | --- |
| [`Ripple.Number.aperyA_recurrence`](Ripple/Number/AperySequences.lean#L256) | Apéry’s binomial-sum integers satisfy the cubic three-term recurrence |
| [`Ripple.Number.aperyB_recurrence`](Ripple/Number/AperySequences.lean#L2674) | Apéry’s rational companion satisfies the same cubic three-term recurrence |
| [`Ripple.Number.aperyW_pointwise`](Ripple/Number/AperySequences.lean#L1453) | The explicit Zeilberger witness telescopes the rational Apéry recurrence |
| [`Ripple.Number.aperyB_div_aperyA_tendsto_zeta3`](Ripple/Number/AperySequences.lean#L3430) | Apéry’s rational-to-integer ratio tends to ζ(3) |

<a id="source-35"></a>

### A hypergeometric identity

**Clausen (1828)** · Classical result

*Clausen’s hypergeometric square identity*

Thomas Clausen (1828). The formalized version follows Chapter 6 of Milla, arXiv:1809.00533v6, theorem satzclausen.

The square identity holds on the open unit disk under the stated parameter restrictions. The Lean implementation is part of the port of Milla’s argument.

| Lean declaration | Result |
| --- | --- |
| [`clausen_formula`](Ripple/Number/Milla/Clausen.lean#L865) | Clausen’s square identity on the unit disk |

<a id="source-30"></a>

### The modular main identity

**Milla (revision 6)** · Preprint

*[A detailed proof of the Chudnovsky formula with means of basic complex analysis](https://arxiv.org/abs/1809.00533v6)*

Lorenz Milla. arXiv:1809.00533v6. Lean formalization by Xuanji Li, ported via Lean Pool.

The identity has analytic hypotheses. The specialized Chudnovsky theorem discharges them. Xuanji Li’s Lean development was ported via Lean Pool. See [NOTICE](NOTICE).

| Lean declaration | Result |
| --- | --- |
| [`Ripple.Number.Milla.hauptformel`](Ripple/Number/Milla/MainTheorem.lean#L568) | Milla’s modular Chudnovsky identity for Im τ > 5/4 |

<a id="source-36"></a>

### Vanishing of a modular form

**Sturm (1987)** · Classical result

*On the congruence of modular forms*

Jacob Sturm. Lecture Notes in Mathematics 1240, 275–280 (1987).

Ripple uses a complex level-one vanishing criterion via the valence formula. The bibliographic reference is to the classical congruence theorem. Its general arithmetic statement is outside the scope of this lemma.

| Lean declaration | Result |
| --- | --- |
| [`Ripple.Number.Modular.levelOne_modularForm_eq_zero_of_low_coeffs_vanish`](Ripple/Number/Modular/LevelOneSturmGeneric.lean#L484) | A level-one modular form vanishes if its coefficients through the Sturm index vanish |

<a id="source-29"></a>

### The Chudnovsky series

**D. V. Chudnovsky and G. V. Chudnovsky (1989)** · Research paper

*[The computation of classical constants](https://doi.org/10.1073/pnas.86.21.8178)*

David V. Chudnovsky and Gregory V. Chudnovsky. Proceedings of the National Academy of Sciences 86, 8178–8182 (1989).

The evaluation at discriminant −163 uses the level-41 modular equation and a derivative calculation. The resulting 1/π series has no external period assumption.

| Lean declaration | Result |
| --- | --- |
| [`Ripple.Number.Chudnovsky1989.chudnovsky_one_over_pi`](Ripple/Number/Chudnovsky1989.lean#L886) | The Chudnovsky series for 1/π |
| [`Ripple.Number.Modular.KleinJCM163Statement_proof`](Ripple/Number/Modular/CMEvaluation163.lean#L5217) | The Klein j-invariant at the discriminant −163 point |
| [`Ripple.Number.Modular.s2_heegnerTau163`](Ripple/Number/Modular/E2StarCM163.lean#L200) | The nonholomorphic modular value needed for the Chudnovsky series |
| [`Ripple.Number.Modular.phi41_modular_equation`](Ripple/Number/Modular/Phi41Node.lean#L203) | The certified level-41 modular relation for the Klein invariant |

<a id="source-28"></a>

### The level-58 series

**Ramanujan (1914)** · Research paper

*Modular equations and approximations to π*

Srinivasa Ramanujan. Quarterly Journal of Pure and Applied Mathematics 45, 350–372 (1914).

The CM value and a hypergeometric transformation supply the inputs for the 1/π formula with coefficients 1103 and 26390. The formalized identity has no remaining CM hypothesis.

| Lean declaration | Result |
| --- | --- |
| [`Ripple.Number.Ramanujan1914.ramanujan_one_over_pi`](Ripple/Number/Ramanujan1914.lean#L679) | Ramanujan’s 1914 series for 1/π |
| [`Ripple.Number.Modular.ramanujanCM58_evaluation`](Ripple/Number/Modular/Ramanujan58Kummer.lean#L271) | The level-58 hypergeometric evaluation underlying Ramanujan’s series |
| [`Ripple.Number.Modular.hauptT58_tau58`](Ripple/Number/Modular/R5Value.lean#L175) | The level-two Hauptmodul at i√58/2 |

<a id="topic-limits"></a>

## Stochastic processes and approximation

<a id="source-47"></a>

### Forward equations

**Kolmogorov (1931)** · Supporting result

*Über die analytischen Methoden in der Wahrscheinlichkeitsrechnung*

A. N. Kolmogorov, Mathematische Annalen 104 (1931), 415–458.

The finite generator version differentiates the entries of the transition matrix exponential.

| Lean declaration | Result |
| --- | --- |
| [`Ripple.CTMC.QMatrix.kolmogorov_forward'`](Ripple/CTMC/CTMC.lean#L685) | Kolmogorov forward equation for a finite-state generator |

<a id="source-45"></a>

### Extension from finite products

**Kolmogorov (1933)** · Book

*Grundbegriffe der Wahrscheinlichkeitsrechnung*

A. N. Kolmogorov, Ergebnisse der Mathematik und ihrer Grenzgebiete 2(3), Springer (1933).

The projective-limit result for consistent finite-dimensional laws comes from the Kolmogorov extension project. See [NOTICE](NOTICE) for provenance.

| Lean declaration | Result |
| --- | --- |
| [`MeasureTheory.isProjectiveLimit_projectiveLimit`](Ripple/Stochastic/KolmogorovExtension4/KolmogorovExtension.lean#L136) | Kolmogorov extension for compatible finite measures on Polish spaces |

<a id="source-46"></a>

### Sample path regularity

**Kolmogorov and Chentsov** · Classical result

*Kolmogorov–Chentsov continuity criterion*

Classical continuity criterion attributed to A. N. Kolmogorov and N. N. Chentsov (1956).

The available version gives a modification with Hölder paths under the specified moment and covering bounds. The implementation is a port from the Brownian motion project.

| Lean declaration | Result |
| --- | --- |
| [`ProbabilityTheory.exists_modification_holder`](Ripple/Stochastic/BrownianMotion/Continuity/KolmogorovChentsov.lean#L1226) | Hölder modification under a covering-number moment condition |

<a id="source-d"></a>

### A maximal inequality

**Doob (1953)** · Book

*Stochastic Processes*

J. L. Doob, Wiley (1953). The continuous-time Lean implementation credits Christian Garry.

The continuous-time L² estimate is an analytic input to the stochastic library. Check the filtration, integrability and path assumptions.

| Lean declaration | Result |
| --- | --- |
| [`Ripple.Stochastic.Doob.lintegral_iSup_sq_le_of_continuous_martingale`](Ripple/Stochastic/DoobContinuous.lean#L338) | Doob maximal inequality for continuous real martingales |

<a id="source-44"></a>

### The isometry

**Itô (1944)** · Supporting result

*Stochastic integral*

K. Itô, Proceedings of the Imperial Academy 20 (1944), 519–524.

The library proves the norm identity on the predictable L² space. The port of the stochastic integral is credited to Raphael Coelho in [NOTICE](NOTICE).

| Lean declaration | Result |
| --- | --- |
| [`Ripple.Stochastic.MathFin.ItoIntegralProcessGeneral.itoProcessCLM_norm_sq`](Ripple/Stochastic/ItoIntegralProcessIsometry.lean#L263) | Time-indexed Itô isometry for predictable square-integrable integrands |

<a id="source-k"></a>

### Time changes

**Knight (1971)** · Supporting result

*A reduction of continuous square-integrable martingales to Brownian motion*

F. B. Knight, in Martingales, Lecture Notes in Mathematics 190, Springer (1971), 19–31.

Check the time-change and completion hypotheses in the stochastic integral construction. The target is a step used in Ripple’s diffusion analysis.

| Lean declaration | Result |
| --- | --- |
| [`Ripple.Stochastic.Knight.completed_knight_integral`](Ripple/Stochastic/KnightIntegralCompletion.lean#L48) | Completed Knight time change for bounded channel Itô integrals |

<a id="source-15"></a>

### Finite-horizon strong coupling

**Ethier and Kurtz (1986)** · Book

*[Markov Processes: Characterization and Convergence](https://doi.org/10.1002/9780470316658)*

S. N. Ethier and T. G. Kurtz, Wiley (1986).

This is the strong coupling input for the Poisson clock argument. The source is a monograph. Ripple uses a finite-horizon construction with the estimates shown in the linked statement.

| Lean declaration | Result |
| --- | --- |
| [`Ripple.Kurtz.StrongApprox.ArbitraryFiniteHorizonKMT.continuousTime_arbitraryFiniteHorizonKMT`](Ripple/Kurtz/StrongApprox/ArbitraryFiniteHorizonKMT.lean#L613) | Finite-horizon coupling tail for Poisson and Brownian paths |

<a id="source-48"></a>

### Binomial intersection inequality

**Zubkov and Serov (2012, English edition 2013)** · Supporting result

*A complete proof of universal inequalities for the distribution function of the binomial law*

A. M. Zubkov and A. A. Serov, Theory of Probability and Its Applications 57(3) (2013), 539–544. Russian original (2012).

The binomial distribution bounds supply a quantile comparison for the dyadic coupling. They have their own discrete assumptions.

| Lean declaration | Result |
| --- | --- |
| [`Ripple.Kurtz.StrongApprox.binomial_intersection`](Ripple/Kurtz/StrongApprox/BinomialIntersection.lean#L477) | Zubkov–Serov intersection inequality for the binomial distribution |

<a id="source-12"></a>

### Convergence in probability

**Kurtz (1970)** · Research paper

*[Solutions of ordinary differential equations as limits of pure jump Markov processes](https://doi.org/10.2307/3212147)*

T. G. Kurtz, Journal of Applied Probability 7 (1970), 49–58.

Start with the canonical density-dependent chain on a fixed finite interval. Initial densities converge in probability. The nearby deterministic start and martingale estimates are separate ingredients.

| Lean declaration | Result |
| --- | --- |
| [`Ripple.Kurtz.kurtz_finite_horizon`](Ripple/Kurtz/FiniteHorizon.lean#L283) | Finite-horizon law of large numbers with random initial states |
| [`Ripple.Kurtz.kurtz_finite_horizon_of_close`](Ripple/Kurtz/FiniteHorizon.lean#L162) | Uniform fluid convergence over nearby deterministic initial states |
| [`Ripple.Kurtz.frozenDoobL2_of_boundaryCompatible`](Ripple/Kurtz/FiniteHorizon.lean#L53) | Doob second-moment control for canonical density chains |
| [`Ripple.Kurtz.frozen_martingale_qv_bound_uniform_of_doob`](Ripple/Kurtz/FiniteHorizonGeneric.lean#L231) | Population-uniform bound on the frozen martingale second moment |

<a id="source-13a"></a>

### Finite-dimensional fluctuations

**Kurtz (1971)** · Research paper

*[Limit theorems for sequences of jump Markov processes approximating ordinary differential processes](https://doi.org/10.2307/3211904)*

T. G. Kurtz, Journal of Applied Probability 8 (1971), 344–356.

For deterministic initial states with the specified rescaled error, the joint law at finitely many observation times has a Gaussian limit. Convergence of the full path in Skorokhod space remains outside this result.

| Lean declaration | Result |
| --- | --- |
| [`Ripple.Kurtz.kurtz_finite_dimensional_clt`](Ripple/Kurtz/FluctuationCLT.lean#L2487) | Finite-dimensional Gaussian limit for density-dependent chains |
| [`Ripple.Kurtz.fluctuationNoise_charFun_tendsto`](Ripple/Kurtz/FluctuationCLT.lean#L2103) | Gaussian characteristic function of projected compensated jump noise |
| [`Ripple.Kurtz.fluctuationScaledErrorSup_tight`](Ripple/Kurtz/FluctuationCLT.lean#L2127) | Uniform tightness of the scalar fluctuation supremum |
| [`Ripple.Kurtz.fluctuation_gaussian_covariance`](Ripple/Kurtz/Fluctuation.lean#L1074) | Coordinate covariances of the finite-dimensional Gaussian limit |

<a id="source-13b"></a>

### A chemical deviation bound

**Kurtz (1972)** · Research paper

*[The relationship between stochastic and deterministic models for chemical reactions](https://doi.org/10.1063/1.1678692)*

T. G. Kurtz, The Journal of Chemical Physics 57 (1972), 2976–2978.

The Chebyshev estimate takes a Grönwall event inclusion and a martingale second-moment estimate as hypotheses. The canonical finite-horizon law has its own proof.

| Lean declaration | Result |
| --- | --- |
| [`Ripple.Kurtz.kurtz_chebyshev_bound`](Ripple/Kurtz/MeanField.lean#L154) | Conditional Chebyshev deviation bound in the form of Kurtz 1972 |

<a id="source-dn"></a>

### An exponential tail

**Darling and Norris (2008)** · Research paper

*[Differential equation approximations for Markov chains](https://doi.org/10.1214/07-PS121)*

R. W. R. Darling and J. R. Norris, Probability Surveys 5 (2008), 37–79.

Ripple derives uniform deviations and a logarithmic rate on finite intervals for the density-dependent model. Check the initial error, time and admissible deviation constraints.

| Lean declaration | Result |
| --- | --- |
| [`Ripple.Kurtz.kurtz_finite_horizon_exp_tail`](Ripple/Kurtz/ExponentialTail.lean#L318) | Exponential deviation bound for the canonical fluid limit |
| [`Ripple.Kurtz.frozen_martingale_exp_tail_sup`](Ripple/Kurtz/ExponentialTail.lean#L269) | Exponential maximal bound for canonical density martingales |
| [`Ripple.Kurtz.kurtz_finite_horizon_log_rate`](Ripple/Kurtz/ExponentialTail.lean#L394) | High-probability fluid approximation at the square-root logarithmic scale |
| [`Ripple.CTMC.QMatrix.martingale_exp_realExpSum`](Ripple/CTMC/ExpMartingale.lean#L853) | Record-index exponential martingale for a finite continuous-time chain |

<a id="source-14"></a>

### Strong approximations

**Kurtz (1978)** · Research paper

*[Strong approximation theorems for density dependent Markov chains](https://doi.org/10.1016/0304-4149(78)90020-0)*

T. G. Kurtz, Stochastic Processes and their Applications 6 (1978), 223–240.

Follow Lemma 3.1, Theorem 3.3(a) and Theorem 4.4 in order. Separate the diffusion coupling from the Gaussian fluctuation approximation. The covariance calculation and a state-dependent example make the scope of the final result concrete.

| Lean declaration | Result |
| --- | --- |
| [`Ripple.Kurtz.StrongApprox.KurtzLemmaThreeOne.kurtz_lemma_three_one`](Ripple/Kurtz/StrongApprox/KurtzLemmaThreeOne.lean#L216) | All-time Poisson–Brownian coupling with an exponential moment |
| [`Ripple.Kurtz.StrongApprox.KurtzTheoremThreeThree.kurtz_theorem_three_three_a`](Ripple/Kurtz/StrongApprox/KurtzTheoremThreeThree.lean#L188) | Finite-channel strong approximation by a time-changed diffusion |
| [`Ripple.Kurtz.StrongApprox.KurtzTheoremThreeThree.kurtz_theorem_three_three_a_identicalLaw`](Ripple/Kurtz/StrongApprox/KurtzTheoremThreeThree.lean#L220) | Identically distributed error envelopes for the diffusion approximation |
| [`Ripple.Kurtz.StrongApprox.kurtz_theorem_four_four`](Ripple/Kurtz/StrongApprox/KurtzTheoremFourFour.lean#L263) | Strong Gaussian approximation on one coupling space |
| [`Ripple.Kurtz.StrongApprox.kurtz_theorem_four_four_covariance`](Ripple/Kurtz/StrongApprox/KurtzTheoremFourFourCovariance.lean#L65) | Fundamental-matrix covariance for the coupled Gaussian process |
| [`Ripple.Kurtz.StrongApprox.kurtz_theorem_four_four_paper_witness`](Ripple/Kurtz/StrongApprox/KurtzTheoremFourFourPaperWitness.lean#L105) | Nonconstant-rate example for the strong Gaussian approximation |

<a id="topic-simulation"></a>

## Universal simulation and coverability

<a id="source-5"></a>

### Polynomial length and bounded simulation

**Bournez, Graça and Pouly (2017)** · Research paper

*[Polynomial time corresponds to solutions of polynomial ordinary differential equations of polynomial length](https://doi.org/10.1145/3127496)*

O. Bournez, D. S. Graça and A. Pouly. Journal of the ACM 64 (2017), Article 38.

The length-to-time implications concern a real number and a compact input domain. The separate universal simulation in Ripple has a computable initial encoder and a threshold readout. The full characterization of polynomial-time computation is a broader theorem.

| Lean declaration | Result |
| --- | --- |
| [`Ripple.isPolyTimeComputable_of_isBGPPolyLengthComputable`](Ripple/Core/BGPPolyLength.lean#L129) | From polynomial curve length to bounded polynomial time for a real number |
| [`Ripple.isPolyTimeComputableOn_of_isBGPPolyLengthComputableOn`](Ripple/Core/ShiftedClockCompilation.lean#L793) | Polynomial-length computability on a compact domain implies bounded polynomial-time computation |
| [`Ripple.BoundedUniversality.BGP.bounded_pivp_turing_complete`](Ripple/BoundedUniversality/BGP/BoundedPIVPTuringComplete.lean#L27) | A bounded rational polynomial ODE simulates the halting predicate of a fixed universal machine |
| [`Ripple.BoundedUniversality.BGP.compactification_exists`](Ripple/BoundedUniversality/BGP/LatchAssembly.lean#L1826) | Stereographic compactification of rational polynomial vector fields |
| [`Ripple.BoundedUniversality.BGP.UniversalMachine.haltsOn_iff_dom`](Ripple/BoundedUniversality/BGP/UniversalMachine.lean#L1848) | Halting of the fixed discrete machine is equivalent to diagonal evaluation being defined |
| [`Ripple.BoundedUniversality.GPAC.RationalRounding.finite_symbol_rounder_uniform`](Ripple/BoundedUniversality/GPAC/RationalRounding.lean#L239) | A rational polynomial contracts uniformly near a finite symbol alphabet |

<a id="source-6"></a>

### Stochastic simulation

**Soloveichik, Cook, Winfree and Bruck (2008)** · Research paper

*[Computation with finite stochastic chemical reaction networks](https://doi.org/10.1007/s11047-008-9067-y)*

David Soloveichik, Matthew Cook, Erik Winfree, and Jehoshua Bruck. Natural Computing 7, 615–633 (2008). Caltech technical report etr085v2.

Theorem numbers follow the technical report. Separate register simulation, clocked Turing simulation and the unbounded case. Theorems 3.2 and 4.1 use repaired networks. The latter gives a conditional physical-time estimate. The decidability argument here is for coverability.

| Lean declaration | Result |
| --- | --- |
| [`Ripple.sCRNUniversality.RegisterMachine.Clocked.scwb_theorem_3_1`](Ripple/sCRNUniversality/RegisterMachine/Clocked/Theorem.lean#L528) | Bounded-error register-machine simulation on the mass-action jump chain |
| [`Ripple.sCRNUniversality.CTMCBridge.scwb_theorem_3_1_timed`](Ripple/sCRNUniversality/CTMCBridge.lean#L952) | Timed bounded-error simulation of a register machine |
| [`Ripple.sCRNUniversality.RegisterMachine.rmNetwork_reaches_successor`](Ripple/sCRNUniversality/RegisterMachine/RMTheorem.lean#L48) | The unclocked register network can reach the intended one-instruction successor |
| [`Ripple.sCRNUniversality.ClockedCTM.scwb_theorem_3_2`](Ripple/sCRNUniversality/ClockedCTM/TMtoCTM.lean#L569) | Bounded-error Turing-machine simulation by a repaired stochastic reaction network |
| [`Ripple.sCRNUniversality.CTMCBridge.scwb_theorem_3_2_timed`](Ripple/sCRNUniversality/CTMCBridge.lean#L1071) | Timed bounded-space Turing-machine simulation with explicit expected-time bounds |
| [`Ripple.sCRNUniversality.ClockedCTM.ctm_tracks`](Ripple/sCRNUniversality/ClockedCTM/TMtoCTM.lean#L353) | A deterministic clockwise machine tracks a bounded-space binary Turing run |
| [`Ripple.sCRNUniversality.ClockedCTM.Unbounded.scwb_theorem_4_1`](Ripple/sCRNUniversality/ClockedCTM/UnboundedClockOccupation.lean#L2598) | Turing simulation for unbounded time and space with bounded total failure probability |
| [`Ripple.sCRNUniversality.CTMGlobalNonexplosion.ctm_noExplosion`](Ripple/sCRNUniversality/CTMGlobalNonexplosion.lean#L929) | The clocked Turing-machine reaction network is nonexplosive from every finite state |
| [`Ripple.sCRNUniversality.CTMGlobalNonexplosion.ctm_identification_up_to_target`](Ripple/sCRNUniversality/CTMGlobalNonexplosion.lean#L949) | Finite Q-matrix record laws identify the clocked reaction chain up to any tick target |
| [`Ripple.sCRNUniversality.Decidability.coverable_iff_mem_up_fixpoint`](Ripple/sCRNUniversality/Decidability/Coverability.lean#L105) | Backward saturation characterizes Petri-net coverability |
| [`Ripple.sCRNUniversality.Network.toPetri_coverable_iff`](Ripple/sCRNUniversality/Core/Petri.lean#L726) | A chemical reaction network and its Petri net have the same coverability relation |
| [`Ripple.sCRNUniversality.Decidability.exists_fuel_saturates`](Ripple/sCRNUniversality/Decidability/BackwardAlgorithm.lean#L279) | Backward saturation from a single target terminates for finite Petri nets |

<a id="topic-probability"></a>

## From finite schedules to probability laws

<a id="source-40"></a>

### Counts and the product measure

**Ripple contribution** · Ripple development

*Word counts and uniform letter sequences*

Uniform independent letters connect counts of finite words with probabilities of cylinders, survival, first hits and expected stopping times.

| Lean declaration | Result |
| --- | --- |
| [`Ripple.CountingBridge.cylinder_measure`](Ripple/Probability/CountingBridge/WordLaw.lean#L96) | Uniform cylinder measure by counting words |
| [`Ripple.CountingBridge.survival_measure`](Ripple/Probability/CountingBridge/Events.lean#L46) | Survival probability from finite word counts |
| [`Ripple.CountingBridge.firstHit_measure`](Ripple/Probability/CountingBridge/Events.lean#L60) | First-hit probability from finite word counts |
| [`Ripple.CountingBridge.truncatedExpectation_eq_lintegral`](Ripple/Probability/CountingBridge/Events.lean#L53) | Truncated expected hitting time from the total word cost |
| [`Ripple.CountingBridge.expected_iff`](Ripple/Probability/CountingBridge/Expectation.lean#L82) | Expected hitting-time bounds from normalized finite counts |
| [`Ripple.CountingBridge.first_prefix_measure_transfer`](Ripple/Probability/CountingBridge/Stopping.lean#L142) | Uniform continuation bounds at the first accepted prefix |

<a id="source-41"></a>

### Labeled agents and configurations

**Ripple contribution** · Ripple development

*Agent-level scheduler and the configuration chain*

The scheduler samples distinct ordered agents. The projected path law justifies transferring survival counts, first-hit counts and truncated costs to the configuration chain.

| Lean declaration | Result |
| --- | --- |
| [`Ripple.PopulationProtocol.ExactMajority.Protocol.map_agentRun_eq_transitionKernel_pow`](Ripple/PopulationProtocol/ExactMajority/Probability/AgentScheduler.lean#L451) | Endpoint law of the labelled scheduler after any number of interactions |
| [`Ripple.PopulationProtocol.ExactMajority.Protocol.map_agentPath_eq_chainLaw`](Ripple/PopulationProtocol/ExactMajority/Probability/AgentSchedulerCounts.lean#L371) | Whole-path law of the labelled scheduler projected to configurations |
| [`Ripple.PopulationProtocol.ExactMajority.Protocol.survivalNumerator_div_eq_chainLaw`](Ripple/PopulationProtocol/ExactMajority/Probability/AgentSchedulerCounts.lean#L398) | Configuration-chain survival probability by counting labelled schedules |
| [`Ripple.PopulationProtocol.ExactMajority.Protocol.firstHitNumerator_div_eq_chainLaw`](Ripple/PopulationProtocol/ExactMajority/Probability/AgentSchedulerCounts.lean#L418) | Configuration-chain first-hit probability by counting labelled schedules |
| [`Ripple.PopulationProtocol.ExactMajority.Protocol.costNumerator_div_eq_lintegral_chainLaw`](Ripple/PopulationProtocol/ExactMajority/Probability/AgentSchedulerCounts.lean#L442) | Configuration-chain truncated hitting expectation from labelled schedules |

<a id="source-42"></a>

### A scalar exponential bound

**Bennett (1962)** · Supporting result

*Probability inequalities for the sum of independent random variables*

G. Bennett, Journal of the American Statistical Association 57 (1962), 33–45.

This inequality supplies an ingredient for concentration estimates. The hypotheses of each stochastic application are separate.

| Lean declaration | Result |
| --- | --- |
| [`Ripple.Probability.bennett_exp_bound`](Ripple/Probability/BennettLemma.lean#L308) | Bennett's scalar exponential bound |

<a id="source-43"></a>

### A martingale deviation bound

**Freedman (1975)** · Supporting result

*On tail probabilities for martingales*

D. A. Freedman, Annals of Probability 3(1) (1975), 100–118.

Read the discrete martingale theorem with its stated bounds on increments and quadratic variation.

| Lean declaration | Result |
| --- | --- |
| [`Ripple.Probability.discrete_freedman`](Ripple/Probability/DiscreteFreedman.lean#L473) | Discrete Freedman bound with a predictable quadratic-variation envelope |

<a id="topic-majority"></a>

## Majority, ranking and self-stabilization

<a id="source-7"></a>

### Three-state approximate majority

**Angluin, Aspnes and Eisenstat (2008)** · Research paper

*[A simple population protocol for fast robust approximate majority](https://doi.org/10.1007/s00446-008-0059-z)*

Dana Angluin, James Aspnes, and David Eisenstat. Distributed Computing 21(2), 87–102 (2008).

The consensus deadline allows either opinion to win. The bound has population and nonblank-input hypotheses. Correct selection of an initial majority is a separate question.

| Lean declaration | Result |
| --- | --- |
| [`Ripple.PopulationProtocol.PopProto.Config.convergence_time_high_probability`](Ripple/PopulationProtocol/PopProto/Convergence/GlobalConvergenceRate.lean#L95) | Polynomially small failure probability for three-state consensus |
| [`Ripple.PopulationProtocol.PopProto.Config.convergence_time_bound_exp`](Ripple/PopulationProtocol/PopProto/Convergence/GlobalConvergenceRate.lean#L37) | An explicit exponential tail for three-state consensus |
| [`Ripple.PopulationProtocol.PopProto.Config.consensus_transitionKernel_pow_eq_dirac`](Ripple/PopulationProtocol/PopProto/Invariant/Absorbing.lean#L169) | Consensus is absorbing in the three-state protocol |

<a id="source-8"></a>

### Stable exact majority

**Doty, Eftekhari, Gąsieniec, Severson, Stachowiak and Uznański (2021)** · Research paper

*[A time and space optimal stable population protocol solving exact majority](https://arxiv.org/abs/2106.10201v2)*

David Doty, Mahsa Eftekhari, Leszek Gąsieniec, Eric Severson, Grzegorz Stachowiak, and Przemysław Uznański. IEEE FOCS, 1044–1055 (2021). arXiv:2106.10201v2.

The joint statement uses one compact protocol. Its time bounds apply with K = 256 and n ≥ 5 · 2^(2^23). The deadline and expectation concern stabilization. The earlier deterministic correctness result has a different domain.

| Lean declaration | Result |
| --- | --- |
| [`Ripple.PopulationProtocol.ExactMajority.TheoremThreeOne.exact_majority_theorem_three_one`](Ripple/PopulationProtocol/ExactMajority/Probability/TheoremThreeOne.lean#L408) | One compact exact-majority protocol with logarithmic states and logarithmic parallel stabilization time |
| [`Ripple.PopulationProtocol.ExactMajority.StabilizationTime.exact_majority_stabilization_time`](Ripple/PopulationProtocol/ExactMajority/Probability/StabilizationTime.lean#L23) | Tail and expectation for reaching an exact-majority endpoint |
| [`Ripple.PopulationProtocol.ExactMajority.Compact.compact_state_count_clog`](Ripple/PopulationProtocol/ExactMajority/Compact/Count.lean#L173) | Explicit state bound for compact exact majority at the original clock parameter |
| [`Ripple.PopulationProtocol.ExactMajority.Compact.compact_stable_majority_correct`](Ripple/PopulationProtocol/ExactMajority/Compact/State.lean#L113) | Stable correctness on the compact exact-majority state type |
| [`Ripple.PopulationProtocol.ExactMajority.stable_majority_correct`](Ripple/PopulationProtocol/ExactMajority/Analysis/DeterministicChain.lean#L7652) | Deterministic stable correctness of nonuniform exact majority |

<a id="source-10"></a>

### Ranking and reset

**Burman, Chen, Chen, Doty, Nowak, Severson and Xu (2021)** · Research paper

*[Time-optimal self-stabilizing leader election in population protocols](https://arxiv.org/abs/1907.06068v5)*

Janna Burman, Ho-Lin Chen, Hsueh-Ping Chen, David Doty, Thomas Nowak, Eric Severson, and Chuan Xu. ACM PODC, 47–57 (2021). arXiv:1907.06068v5.

The propagation and dormancy estimates and the ranking procedure are inputs to silent exact majority. They cover the relevant subprotocol of the leader-election paper. The [analysis of the reset argument](docs/audit/FIX2-BURMAN.md) records the corrections.

| Lean declaration | Result |
| --- | --- |
| [`Ripple.PopulationProtocol.SSEM.P_EM_paper_propagation`](Ripple/PopulationProtocol/SSEM/UpperBound/PropagationPaper.lean#L148) | A reset spreads to all agents with an explicit high-probability bound |
| [`Ripple.PopulationProtocol.SSEM.P_EM_paper_dormancy_bound`](Ripple/PopulationProtocol/SSEM/UpperBound/DormancyPaper.lean#L187) | A fully propagating population becomes fully dormant within an explicit window |
| [`Ripple.PopulationProtocol.SSEM.phase4_binary_tree`](Ripple/PopulationProtocol/SSEM/Convergence/BurmanProof.lean#L11130) | Binary-tree recruitment reaches a complete ranking inside the majority protocol |
| [`Ripple.PopulationProtocol.SSEM.burmanConvergence_concrete_log`](Ripple/PopulationProtocol/SSEM/Convergence/BurmanConvergenceLog.lean#L9606) | Ranking and correct-answer propagation under logarithmic reset bounds |

<a id="source-9"></a>

### Silent self-stabilization

**Kanaya, Eguchi, Sasada, Ooshita and Inoue (2025)** · Research paper

*[Time- and space-optimal silent self-stabilizing exact majority in population protocols](https://arxiv.org/abs/2503.17652v1)*

Haruki Kanaya, Ryota Eguchi, Taisho Sasada, Fukuhito Ooshita, and Michiko Inoue. SSS, 270–286 (2025). arXiv:2503.17652v1.

Separate impossibility, lower bounds, correctness, state count and upper bounds. For n ≥ 1608 the finite paper instance has an expected bound of 5215 n in parallel time and a deadline of 4172 n² ⌈log₂ n⌉ interactions with failure probability at most 1/n. A sharper theorem is identified below. With the exact window the bounds improve to 5213 n and 4170 n² ⌈log₂ n⌉, respectively. The finite protocol uses ranking parameter 40 and thresholds 208 n and 32 n.

| Lean declaration | Result |
| --- | --- |
| [`Ripple.PopulationProtocol.SSEM.impossibility_without_n`](Ripple/PopulationProtocol/SSEM/Impossibility/WithoutN.lean#L67) | Self-stabilizing exact majority requires population-size knowledge |
| [`Ripple.PopulationProtocol.SSEM.space_lower_bound`](Ripple/PopulationProtocol/SSEM/LowerBound/Space.lean#L249) | At least one state per agent is necessary for silent exact majority on even populations |
| [`Ripple.PopulationProtocol.SSEM.time_lower_bound_omega_n_expected`](Ripple/PopulationProtocol/SSEM/LowerBound/Time.lean#L396) | Linear expected parallel time is necessary to reach output stability |
| [`Ripple.PopulationProtocol.SSEM.time_lower_bound_whp`](Ripple/PopulationProtocol/SSEM/LowerBound/Time.lean#L423) | Failure tolerance forces a logarithmic factor in the worst-case parallel deadline |
| [`Ripple.PopulationProtocol.SSEM.P_EM_paper_thm4_time`](Ripple/PopulationProtocol/SSEM/UpperBound/Thm4Final.lean#L36) | Explicit expected and high-probability silence times for the finite majority protocol |
| [`Ripple.PopulationProtocol.SSEM.P_EM_paper_fin_solves_silent_SSEM`](Ripple/PopulationProtocol/SSEM/UpperBound/PaperInstance.lean#L110) | Silent self-stabilizing exact majority for the finite paper protocol |
| [`Ripple.PopulationProtocol.SSEM.card_PEMPaperFin_le`](Ripple/PopulationProtocol/SSEM/UpperBound/PaperInstance.lean#L91) | An explicit linear state bound for the finite paper protocol |
| [`Ripple.PopulationProtocol.SSEM.P_EM_paper_thm4_time_exact`](Ripple/PopulationProtocol/SSEM/UpperBound/Thm4Exact.lean#L223) | Sharper expected and high-probability bounds for silence |

<a id="source-11"></a>

### Trimolecular approximate majority

**Condon, Hajiaghayi, Kirkpatrick and Mañuch (2020)** · Research paper

*[Approximate Majority Analyses using Tri-molecular Chemical Reaction Networks](https://doi.org/10.1007/s11047-019-09756-4)*

Condon, Hajiaghayi, Kirkpatrick, and Mañuch. Natural Computing 19, 249–270 (2020).

Theorem 4 concerns entry by a deadline. Persistence after entry needs a separate assertion. Theorem 5 treats consensus. The fixed-parameter result for Theorem 6 carries its own conditions. See the second library [Tri](Tri.lean). The [overview](docs/tri/README.md) and [corrections](docs/tri/ERRATA.tex) record the distinctions between entry, persistence and consensus.

| Lean declaration | Result |
| --- | --- |
| [`Tri.theorem1a_explicit`](Tri/ExplicitForms.lean#L287) | Explicit consensus tail for the binary tri-molecular protocol |
| [`Tri.theorem1b_explicit`](Tri/ExplicitForms.lean#L124) | An initial square-root majority gap yields all-X consensus |
| [`Tri.Byzantine.theorem4_entry`](Tri/Theorem4Entry.lean#L804) | A history-dependent Byzantine process reaches relaxed X-consensus by a deadline |
| [`Tri.Byzantine.lemma8`](Tri/PaperLemma8.lean#L421) | The fixed adverse Byzantine response minimizes exact-target hitting probability |
| [`Tri.Multi.lemma12`](Tri/PaperLemma12StateDependent.lean#L29) | The productive multi-species chain amplifies a square-root plurality gap |
| [`Tri.Multi.theorem5`](Tri/MultiTheorem5.lean#L458) | A square-root plurality lead yields consensus in the multi-species chain |
| [`Tri.theorem6_fixed`](Tri/Theorem6FixedPaper.lean#L124) | Infection-model consensus from one active molecule and a sufficient initial bias |

## Further results in the libraries

These related examples are outside the 198-result selection above.

- Every certified bounded polynomial computation with rational coefficients and rational initial values can realize the same limit in one additional output coordinate, with $y'=x_{\mathrm{out}}-y$ and $y(0)=0$. Conversely, a computation in this form gives an integral-style witness. The equivalence concerns the output equation and its limit along the supplied trajectory. [`Ripple.Number.AttractorIntegralEquivalence.attractor_iff_integral`](Ripple/Number/AttractorIntegralEquivalence.lean#L109)
- For the compiled 630-state Gamma QBee protocol started from its canonical rounded initialization, the density process converges in probability to its 630-coordinate mean-field trajectory uniformly on each fixed interval $[0,T]$. For the original 18-coordinate QBee field, a boundary point of the nonnegative orthant has an outward derivative, ruling out mass-action form on the whole orthant even after positive constant time rescaling. [`Ripple.LPP.QBee.kurtz_gamma`](Ripple/LPP/QBeeGammaKurtz.lean#L1543), [`Ripple.LPP.QBee.gammaQuadField_not_isCRNImplementable`](Ripple/LPP/QBeeGammaKurtz.lean#L21), [`Ripple.LPP.QBee.constantDilation_gammaQuadField_not_isCRNImplementable`](Ripple/LPP/QBeeGammaKurtz.lean#L40)
- Suppose a rational input encoding has computable labels in a finite type with a primitive-recursive coding. If inputs with the same label lie in the same floor cell for a fixed positive rational radius, a verdict correct throughout every corresponding closed sup-norm ball would give a computable decision table for the fixed source machine's undecidable halting predicate. [`Ripple.BoundedUniversality.GPAC.Impossibility.no_uniform_robust_encoding`](Ripple/BoundedUniversality/GPAC/Impossibility.lean#L125)
- Given a `HenonCoding` witness, symbolic hitting of a finite-word cylinder is equivalent to hitting the corresponding geometric cylinder from the coded point under the Hénon map. [`Ripple.BoundedUniversality.HenonSelector.omega_hits_cylinder_iff`](Ripple/BoundedUniversality/HenonSelector/Cylinder.lean#L55)
- Under independent uniform sampling from $n$ letters, the mean wait for the first draw among the first $k$ letters is $n/k$ for $1\le k\le n$. [`Ripple.CountingBridge.geometric_hitting_mean_fin`](Ripple/Probability/CountingBridge/Geometric.lean#L133)
- For a nonempty finite set of coordinates, the Freedman bound controls the probability that the sup norm reaches a positive threshold by a discrete deadline. It multiplies the scalar exponential bound by twice the number of coordinates and assumes the discrete Freedman hypotheses in both signs and a common almost-sure bound on the coordinates' quadratic-variation envelopes at the deadline. [`Ripple.Probability.freedman_supNormFin`](Ripple/Probability/FreedmanBound.lean#L83)
- Tri's Theorem 2 treats three bimolecular chains. For Double-B and Single-B the initial counts satisfy $x+y+b=n$ and $2b\le n$. For Heavy-B they satisfy $x+y+2b=n$ and $4b\le n$. All three use an initial $X$ lead of at least $\sqrt{\gamma n\ell}$, where $\ell=\lfloor\log_2 n\rfloor$, with $\gamma\ge1$, $6\gamma\ell\le n$ and sufficiently large $n$. Each bounds the probability of failing to be at all-$X$ consensus after $C\gamma n\ell$ interaction events by $n^{-c\gamma}$ for positive constants $C,c$. [`Tri.theorem2_doubleB`](Tri/DoubleBTheorem2.lean#L240), [`Tri.theorem2_heavyB`](Tri/HeavyBTheorem2.lean), [`Tri.theorem2_singleB`](Tri/SingleBTheorem2.lean)
- Tri's Corollary 3 uses the trimolecular chain's productive-event clock. For $d=\gamma\lfloor\log_2 n\rfloor$, with $n\ge3$, $\gamma\ge1$ and $6d\le n$, an initial minority count at most $d$ gives all-$X$ consensus by $3d$ productive events except with probability at most $2e^{-d/72}$. [`Tri.corollary3`](Tri/PaperCorollary3.lean#L80)
- For any register machine and initial register values, the stochastic reaction simulation can be tuned for a target of $t\ge1$ machine steps and error $0<\delta\le1$. It simulates correctly through the target or an earlier halt except with probability at most $\delta$. Under the marked exponential-clock law, the expected first exit time from the live, pretarget part of the run is at most $6t^2/\delta$ in the unscaled clock. [`Ripple.sCRNUniversality.CTMCBridge.scwb_theorem_3_1_ctmc_stop`](Ripple/sCRNUniversality/CTMCBridge.lean#L1297)

## Report references

The [July 2026 technical report](https://arxiv.org/abs/2607.13531v2) describes an earlier snapshot. The [erratum](https://github.com/zinan-huang/Ripple/blob/f344d588c690fd68f4ca80751e4ad3265610c530/paper/ERRATA.md) explains changes to the computability definitions and the scope of several statements. The numbers here use that report’s bibliography.

| Report | Reference | Relation to this index |
| --- | --- | --- |
| [1] | Albenque and Gerin | [Generalized Ehrenfest urns](#source-23) |
| [2] | Angluin, Aspnes and Eisenstat | [Three-state approximate majority](#source-7) |
| [3] | Apéry | Historical source for the [recurrences](#source-26). Irrationality is a further claim. |
| [4] | Beukers | Background on irrationality. See the separate [integral construction of ζ(3)](#source-25). |
| [5] | Bournez, Fraigniaud and Koegler | [Derandomization](#source-18) |
| [6] | Bournez, Graça and Pouly | [Polynomial length and bounded simulation](#source-5) |
| [7] | Burman et al. | [Ranking and reset](#source-10) |
| [8] | Cassels | [Divisibility in the Catalan equation](#source-24) |
| [9] | Chen and Huang | [Bounded analog complexity](#source-4) |
| [10] | Doty et al. | [Stable exact majority](#source-8) |
| [11] | Gowers, Green, Manners and Tao | Comparison with the Polynomial Freiman–Ruzsa formalization. |
| [12] | Hárs and Tóth | Background for the [mass-action interpretation](#source-4). |
| [13] | Huang and Huls | [Computations on the simplex](#source-3) |
| [14] | Huang, Klinge and Lathrop | [Real-time equivalence](#source-2) |
| [15] | Kanaya et al. | [Silent self-stabilization](#source-9) |
| [16] | Kurtz (1970) | [Convergence in probability](#source-12) |
| [17] | Mihăilescu | Background on Catalan’s conjecture. The [elementary descent](#source-24) is due to Cassels. |
| [18] | OpenAI | Comparison with work on unit distances. |
| [19] | Ramanujan | [The level-58 series](#source-28) |
| [20] | Scholze | Comparison with the Liquid Tensor Experiment. |
| [21] | Selberg and Chowla | The [−163](Ripple/Number/Hypergeometric/GaussPeriods.lean#L3391) and [−58](Ripple/Number/Hypergeometric/GaussPeriods.lean#L3411) lemmas assume algebraicity of the indicated normalized period. |
| [22] | Shannon | Historical differential analyzer model. See the [polynomial system](Ripple/Core/PIVP.lean). |
| [23] | Soloveichik, Cook, Winfree and Bruck | [Stochastic simulation](#source-6) |
| [24] | Tsoukalas et al. | Background on AI-assisted formal proof search. |
| [25] | van der Poorten | [Apéry’s sequences](#source-26) |

## Formalization credits

The [third-party notices](NOTICE) give the licenses and revisions for Xuanji Li’s Lean formalization of Milla’s argument via Lean Pool, Raphael Coelho’s stochastic integral work in formal-mathfin, and the Brownian motion and Kolmogorov extension projects by Rémy Degenne, Etienne Marion and contributors. These credits concern the formalizations. The groups above identify the mathematical sources.
