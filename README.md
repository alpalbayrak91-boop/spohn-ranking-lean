# Spohn–Tropical Convergence over Archimedean Monoids and Tropical Wielandt Classification (Pure Lean 4 Core)

**Author:** Alp Albayrak (Istanbul, Turkey)  
**License:** MIT  
**Toolchain:** Lean 4.37.1 (pure Lean 4 Core — zero Mathlib, zero external dependencies, zero `omega`, zero `sorryAx`)

## Overview

This repository provides self-contained, machine-checked Lean 4 proofs connecting **Spohn epistemic ranking dynamics** (Ordinal Conditional Functions) with **tropical projective / min-plus algebra** over general non-negative ordered commutative additive monoids:

1. **Archimedean Finite-Time Convergence Characterization (`lean/spohn_archimedean.lean`):**
   For every $n > 0$, every Archimedean non-negative totally ordered commutative additive monoid `NonnegArch R` (without requiring cancellativity or strict monotonicity), and every row-normalized Spohn kernel $T : \mathrm{Fin}\, n \to \mathrm{Fin}\, n \to \mathrm{Option}\, R$:
   $$\mathrm{GlobalFiniteConv}(T) \iff \mathrm{SingleCriticalSCC}(T) \wedge \mathrm{CriticalAperiodic}(T) \wedge \mathrm{NoUnreachableFiniteCycle}(T).$$
   - **`global_finite_conv_necessary` & `global_finite_conv_iff_uniform`:** Necessity and pointwise-to-uniform equivalence hold over any `NonnegOrderedMonoid R` (without the Archimedean axiom).
   - **`global_finite_conv_sufficient_arch`:** Sufficiency holds over `NonnegArch R` with **no external $\varepsilon$-gap hypothesis** (derived internally from the minimum nonzero finite entry `minNonzeroEdge?` over all cycles avoiding the full critical set $C$).
   - **Concrete instantiations:** `global_finite_conv_iff_nat` ($\mathbb{N}$) and `global_finite_conv_iff_qnonneg` ($\mathbb{Q}_{\ge 0}$, constructed from scratch as a quotient).
   - **Sharp non-Archimedean counterexample (`LexNat`):** Over `LexNat := Nat × Nat` (componentwise addition, lexicographic order, `lexNat_not_arch`), the $2 \times 2$ row-normalized kernel $T_{\text{nonarch}} = [[(0,0), (1,0)], [(0,0), (0,1)]]$ satisfies all three conditions (`T_nonarch_three_conds`) yet fails finite-time convergence (`T_nonarch_not_global_conv`), proving the Archimedean axiom is strictly necessary for sufficiency.

2. **Tropical Wielandt Classification over $\{0, 1, \infty\}$ (`lean/wielandt_equality.lean`, `lean/wielandt_proper_scc.lean`, `lean/wielandt_classification.lean`):**
   - Full self-contained proof of `WielandtClassification.tropical_wielandt_classification` for unit-weighted dogmatic kernels: sharp transient bound $W(n) = (n - 1)^2 + 1$, uniqueness up to permutation of the Wielandt $0$-graph $W_n$ for all $n \ge 3$ (`wielandt_equality_iso`), strict sub-extremality of proper critical SCCs $|C| < n$ for $n \ge 3$ (`proper_scc_converged_at_sq`), and the sharp $n = 2$ exception ($6$ extremals over $\{0, 1, \infty\}$ instead of $2! \cdot 2^1 = 4$: `six_ext2_distinct`, `Ext2_C1_not_conv_1`, `Ext2_C1_conv_2`).

## Reproducibility

With Lean 4.37.1 installed:
```bash
./verify.sh
```
All four files compile sequentially with `lean -j 1` (`RC=0`, zero errors, zero `sorryAx`; zero warnings on `spohn_archimedean.lean` and `wielandt_classification.lean`, minor deprecation hints on the two other Wielandt files) and standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `[propext, Classical.choice]`, `[propext]`, or no axioms).

## Scope Boundary

Because this development is intentionally zero-Mathlib Lean 4 Core, a direct `instance : NonnegArch NNReal` over Mathlib's $\mathbb{R}_{\ge 0}$ is **not** compiled or verified in this release. The theorem is proved abstractly for all `NonnegArch R` and instantiated on `Nat` and `QNonneg` ($\mathbb{Q}_{\ge 0}$); instantiating it on Mathlib's `NNReal` requires a separate `NonnegArch NNReal` instance, which is untested here.

## Relation to known results

Convergence and transients of max-plus (min-plus) matrix powers are classical: see Cohen, Dubois, Quadrat and Viot (1985) and Baccelli, Cohen, Olsder and Quadrat, *Synchronization and Linearity* (1992) for the cyclicity theorem, and Merlet, Nowak, Schneider and Sergeev, *Generalizations of bounds on the index of convergence to weighted digraphs*, Discrete Applied Mathematics 178 (2014), 121–134 (arXiv:1307.3716), for Wielandt-type bounds for weighted digraphs. The contribution of this repository is the machine-checked Lean 4 development in the setting of Spohn ranking kernels over ordered monoids; no priority is claimed for the underlying matrix-theoretic facts.

## Status and use of AI systems

The author initiated and directed this project and is responsible for its content. AI systems contributed substantially to the search for the proofs, to the Lean code and to this text. The statements listed in `spec_check.lean` are checked by the Lean 4.37.1 kernel. The work has not been peer reviewed and has not been read by a human expert.
