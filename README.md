# Negative Resolution of Borisov's Problem 3.11 (Lyapin's Notebook / FORM-21599) in Pure Lean 4

[![Verify Lean 4](https://github.com/sntntHb/borisov-chain-rank-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/borisov-chain-rank-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24803836.svg)](https://doi.org/10.5281/zenodo.24803836)

Machine-checked refutation in **pure Lean 4 (`v4.36.0`) core** (zero external imports, complete kernel-verified proofs with no placeholders or custom evaluation axioms, standard axioms `[propext, Classical.choice, Quot.sound]` only) of **A. A. Borisov's Problem 3.11** from *The Lyapin's Notebook* (`arXiv:2604.04763`, Section 3; Unsolved Science `FORM-21599`).

- **Version DOI (`v1.0.1`):** [10.5281/zenodo.24803836](https://doi.org/10.5281/zenodo.24803836)
- **Concept DOI (all versions):** [10.5281/zenodo.24788030](https://doi.org/10.5281/zenodo.24788030)

## Problem Statement

From Section 3 of *The Lyapin's Notebook* (`arXiv:2604.04763`):

> Let $`S`$ be a semigroup without idempotents, equipped with the strict partial order $`a < b \iff a = ab = ba`$. The *chain rank* of $`S`$ is the supremum of finite chain lengths in $`S`$.
>
> **Problem 3.11 (A. A. Borisov):** *Is it true that the chain rank of any finitely generated (or finitely presented) semigroup without idempotents is finite?*

## Result & Construction

**Answer:** **No** (refuted for both finitely generated and finitely presented semigroups).

We construct the explicit $`3`$-generator, $`4`$-relation finitely presented semigroup:

$$S = \langle a, t, s \mid sta = a,\; stt = t,\; sa = s,\; at = t \rangle$$

1. **Confluent Normal Forms & Universal Property (`mul_assoc`, `generated_by_three_elements`, `universal_property`):** Every element of $`S`$ reduces uniquely to $`t^p a^q u`$ with $`p, q \in \mathbb{N}`$, $`u \in \{s, st\}^*`$, and $`p + q + |u| > 0`$. We verify associativity, all $`4`$ defining relations, $`3`$-generation, and the exact universal property of the presentation.
2. **Idempotent-Freeness (`no_idempotent`):** Using the homomorphism $`\mathrm{bal}(t^p a^q u) = \#_s(u) - p \in \mathbb{Z}`$ together with explicit squaring invariants when $`\mathrm{bal}(x) = 0`$, we prove $`x^2 \neq x`$ for every $`x \in S`$.
3. **Infinite Strictly Descending Chain (`borisov_problem_3_11_disproof`):** Defining $`a_k = t^k a s^k \in S`$, we prove $`a_{k+1} a_k = a_k a_{k+1} = a_{k+1}`$ for all $`k \ge 0`$, yielding chains $`a_n < \cdots < a_1 < a_0`$ of every finite length $`n \in \mathbb{N}`$.

## Limitations & Scope

- This resolves **Problem 3.11 (A. A. Borisov)** in Section 3 of *The Lyapin's Notebook* (`arXiv:2604.04763`); other problems in the notebook (such as Kublanovsky's endomorphic-function questions) are distinct and outside the scope of this formalization.
- The LaTeX manuscript [`borisov_chain_rank.tex`](borisov_chain_rank.tex) gives the full human-readable mathematical write-up alongside [`BorisovChainRank.lean`](BorisovChainRank.lean).

## Reproduction

Run the pure-stdlib Python adversarial checks and the Lean 4 (`v4.36.0`) kernel + axiom audit:

```bash
python verify_all.py
lean BorisovChainRank.lean
```

Or with the Unsolved Science formal verifier (inside `Okidoki9903/unsolved-science`):

```bash
python tools/lean_check.py --require-compile --require-kernel-recheck path/to/BorisovChainRank.lean
```

## References

- S. Bershadsky, S. Kublanovsky, and G. Mashevitzky (eds.), *The Lyapin's notebook: a collection of unsolved problems in Semigroup Theory*, [arXiv:2604.04763](https://arxiv.org/abs/2604.04763) (2026), Section 3, Problem 3.11.
- Unsolved Science `FORM-21599`: https://unsolvedscience.org
