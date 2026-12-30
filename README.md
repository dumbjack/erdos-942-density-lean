# Erdős Problem 942: Natural Density of Intervals with $l$ Powerful Numbers

## 1. Overview

This repository provides a self-contained Lean 4 formalization proving `Erdos942.erdos_942.variants.density` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/afa871bc41c37d66121cea679f4e2c3553ac5e7a/FormalConjectures/ErdosProblems/942.lean).

Let $h(n)$ denote the number of powerful (2-full) integers in the half-open interval $[n^2, (n + 1)^2)$. We prove that for every $l \in \mathbb{N}$, the asymptotic natural density $\delta_l$ of $\{n \in \mathbb{N} \mid h(n) = l\}$ exists and satisfies $\sum_{l=0}^{\infty} \delta_l = 1$.

## 2. Main Result

```lean
theorem Erdos942.erdos_942.variants.density :
    ∃ δ : ℕ → ℝ, ∀ l, {n | erdos_942.h n = l}.HasDensity (δ l) ∧
    ∑' l, δ l = 1
```

## 3. Upstream Statement Alignment

| Target Statement | Upstream Location | Alignment Status | Notes |
| --- | --- | --- | --- |
| `Erdos942.erdos_942.variants.density` | [`FormalConjectures/ErdosProblems/942.lean`](https://github.com/google-deepmind/formal-conjectures/blob/afa871bc41c37d66121cea679f4e2c3553ac5e7a/FormalConjectures/ErdosProblems/942.lean) (commit `afa871bc41c37d66121cea679f4e2c3553ac5e7a`) | `EXACT` | Definitions (`Set.partialDensity`, `Set.HasDensity`, `Nat.Full`, `Nat.Powerful`, `Erdos942.erdos_942.h`) and theorem type vendored verbatim in `Challenge.lean` and matched identically in `Solution.lean`. |

## 4. Mathematical Proof Outline

The proof in `Solution.lean` is organized into five self-contained sections:

1. **Canonical decomposition of powerful numbers**: Every positive powerful integer admits a unique factorization $m = a^2 b^3$ with $a \ge 1$ and $b$ squarefree. For each squarefree $b \ge 1$ and each $n \ge 1$, the interval $[n^2, (n+1)^2)$ contains at most one multiple of $b^3$ of the form $a^2 b^3$, and such an $a$ exists if and only if the fractional part of $n \cdot b^{-3/2}$ lies in a specific half-open arc of $\mathbb{R}/\mathbb{Z}$ (with $b = 1$ always contributing $m = n^2$).
2. **Finite truncation and uniform tail bounds**: Defining the truncated count $h_B(n)$ restricted to squarefree $b < B$, we show that the proportion of $n < N$ where $h(n) \neq h_B(n)$ is bounded uniformly in $N$ by a tail sum of $b^{-3/2}$, which vanishes as $B \to \infty$, and establish a uniform Markov-type bound on $\sum_{n < N} h(n) / N$.
3. **Weyl equidistribution on closed monothetic subgroups of finite tori**: For any finite index set $\iota$ and shift vector $v : \iota \to \mathbb{R}/\mathbb{Z}$, we prove Weyl's equidistribution theorem on the closed monothetic subgroup $\overline{\langle v \rangle} \le (\iota \to \mathbb{R}/\mathbb{Z})$ with respect to its Haar probability measure, using continuous characters (`torusChar`) and the Stone–Weierstrass theorem (`ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints`).
4. **Existence of truncated densities**: Using the irrationality of $b^{-3/2}$ for squarefree $b \ge 2$, we prove that each coordinate hyperplane $\{x_b = 0\}$ has Haar measure zero on the monothetic subgroup. Approximating the indicator of $\{h_B(n) = l\}$ from below and above by explicit continuous piecewise-linear bump functions on $\mathbb{R}/\mathbb{Z}$ and passing to the limit via Dominated Convergence yields the exact natural density $\delta_B(l)$ of $\{n \mid h_B(n) = l\}$.
5. **Passage to the limit and probability mass conservation**: Combining the uniform tail bound with the existence of $\delta_B(l)$ shows that $(\delta_B(l))_B$ is Cauchy and converges to $\delta(l)$, that $\{n \mid h(n) = l\}$ has natural density $\delta(l)$, and that $\sum_{l=0}^{\infty} \delta(l) = 1$ via the uniform first-moment bound on $h(n)$.

## 5. Repository Structure

- `Challenge.lean` — Vendored upstream definitions and target statement (retains `sorry` intentionally for `comparator` verification).
- `Solution.lean` — Complete, zero-`sorry` Lean 4 proof of `Erdos942.erdos_942.variants.density` (1,845 lines).
- `comparator.json` — Palomar / `comparator` verification manifest (`theorem_names: ["Erdos942.erdos_942.variants.density"]`, `definition_names: []`, standard axioms only).
- `formalization.yaml` — Palomar metadata descriptor.
- `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` — Pinned Lean toolchain (`leanprover/lean4:v4.36.0`) and Mathlib revision (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) build configuration.
- `.github/workflows/palomar-preflight.yml` — Pinned Official Palomar Submission Preflight workflow.

## 6. Build and Verification

```bash
lake build Challenge Solution
```

Verification summary:
- `lake build Challenge` and `lake build Solution` succeed with zero errors and zero warnings in `Solution.lean`.
- `#print axioms Erdos942.erdos_942.variants.density` reports only `[propext, Classical.choice, Quot.sound]`.
- Zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, or `partial` in `Solution.lean`.

## 7. Prior Art & Duplicate Check

Before starting this formalization, we checked all five deduplication sources (Palomar Registry, `formal-conjectures` open PRs, Erdős Problems formalization tracker, local campaign repos, and Palomar queue):
- `Erdos942.erdos_942.variants.density`: **0 collisions** across all sources.
- Note: `Erdos942.erdos_942.variants.limsup` in the same upstream file has an existing open PR (`#8639`) and is intentionally excluded from this repository.

## 8. Literature References

- Paul Erdős, *Problems and results on consecutive integers*, Publicationes Mathematicae Debrecen **23** (1976), 271–282 (MR 56:11931).
- Paul Erdős, *Problems and results on number theoretic properties of consecutive integers and related questions*, Proceedings of the Fifth Manitoba Conference on Numerical Mathematics (Univ. Manitoba, Winnipeg, 1975), Congressus Numerantium XVI, pp. 25–44, Utilitas Math., Winnipeg, 1976.
- Erdős Problems Project: [Problem #942](https://www.erdosproblems.com/942).
- Google DeepMind `formal-conjectures`: [`FormalConjectures/ErdosProblems/942.lean`](https://github.com/google-deepmind/formal-conjectures/blob/afa871bc41c37d66121cea679f4e2c3553ac5e7a/FormalConjectures/ErdosProblems/942.lean).

## 9. Authorship & AI Disclosure

- **Author / Maintainer**: 洪浩淼 (Hong Haomiao) (`dumbjack`)
- **AI Assistance**: Hong Haomiao directed the project, established the research selection criteria, coordinated the AI-assisted workflow, and maintains the repository. Gemini Neon generated and refined the Lean formalization and assisted with verification under human direction.

## 10. Review Status

Status: `agent-reviewed`. The formalization has been mechanically verified by the Lean 4 kernel (`lake build`), standalone `lean -o` compilation, axiom auditing, and two-way upstream statement alignment checks. No independent human review of the mathematical proof is claimed.

## 11. License

This repository is licensed under the Apache License, Version 2.0. See `LICENSE` for details. Vendored definitions in `Challenge.lean` retain their original Apache-2.0 copyright notice from The Formal Conjectures Authors.
