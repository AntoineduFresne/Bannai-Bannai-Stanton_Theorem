# The Bannai–Bannai–Stanton theorem in Lean 4

[![Proof check](https://github.com/AntoineduFresne/Bannai-Bannai-Stanton_Theorem/actions/workflows/proof-check.yml/badge.svg?branch=main)](https://github.com/AntoineduFresne/Bannai-Bannai-Stanton_Theorem/actions/workflows/proof-check.yml)

This repository contains a complete proof, written in Lean 4 with the library Mathlib, of a theorem of Bannai, Bannai and Stanton: a set of points in $\mathbb{R}^d$ whose pairwise distances take exactly $s$ values has at most $\binom{d+s}{s}$ elements. The proof follows the argument of [Petrov and Pohoata](https://doi.org/10.1090/proc/15231).

This was my final project for the course *Formalising Mathematics in Lean* at ETH Zurich, in the autumn semester of 2025. I later updated it to Lean 4.31.0.

A manuscript on this formalisation is published on aiXiv as [aiXiv:2612.13749](https://aixiv.online/abs/2612.13749), and [a copy](Bannai_Bannai_Stanton_Theorem_Manuscript.pdf) is in this repository. The manuscript is under the CC BY 4.0 licence, and the code is under the Apache License 2.0.

## Contents

- The file [`Project/bound_on_distance_set.lean`](Project/bound_on_distance_set.lean) contains the whole proof. The main theorem is `bannai_bannai_stanton_bound`.
- The [project report](Formalisation_Bannai_Bannai_Stanton_Theorem_Report_tex.pdf) explains the structure of the proof. Its third section describes how I used AI models.

## Checking the proof

With `git` and [`elan`](https://github.com/leanprover/elan) installed, the following commands check the proof. The third one downloads the compiled files of Mathlib.

```bash
git clone https://github.com/AntoineduFresne/Bannai-Bannai-Stanton_Theorem
cd Bannai-Bannai-Stanton_Theorem
lake exe cache get
lake build
```

The proof contains no `sorry`, and it rests only on the three standard axioms of Lean. GitHub repeats this check after every change, and the badge at the top of this page shows the latest result.

## A possible simplification

The lemma `finite_distance_set_imp_finite_set`, which shows that the set is finite, could be avoided, because it is enough to prove the bound for finite sets. Indeed, suppose that the bound holds for finite sets, and let $S$ be any set with $s$ distances. If $S$ had more than $\binom{d+s}{s}$ elements, possibly infinitely many, then it would have a finite subset $T$ with exactly $\binom{d+s}{s}+1$ elements. Every distance of $T$ is a distance of $S$, so $T$ has $t \le s$ distances, and the bound for finite sets would give $T$ at most $\binom{d+t}{t}$ elements. Since $\binom{d+s}{s} = \binom{d+s}{d}$ is non-decreasing in $s$, this is at most $\binom{d+s}{s}$, which is a contradiction. Hence $S$ has at most $\binom{d+s}{s}$ elements, and in particular it is finite.

The lemma could also be replaced by a more general statement: in a finite-dimensional normed vector space, every set $S$ with finitely many distances is finite. Indeed, suppose that $S$ has at least two points, and let $\delta$ be the smallest distance between two distinct points of $S$. The set $S$ is bounded, because no distance exceeds the largest one. In finite dimension, finitely many open balls of radius $\delta/2$ therefore cover $S$, and each of them contains at most one point of $S$. Hence $S$ is finite. The file [`Project/finite_distances_in_normed_spaces.lean`](Project/finite_distances_in_normed_spaces.lean) contains a Lean proof of this statement, which was written by an AI agent.
