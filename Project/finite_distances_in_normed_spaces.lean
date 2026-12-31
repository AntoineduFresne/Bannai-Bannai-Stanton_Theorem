/-
Copyright (c) 31.12.2026 Antoine du Fresne von Hohenesche. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
An AI agent wrote this file.
-/

import Project.bound_on_distance_set

/-
This file generalises the lemma `finite_distance_set_imp_finite_set`: in a finite-dimensional
normed vector space, every set S with finitely many distances is finite.

Suppose that S has at least two points, and let δ be the smallest distance between two distinct
points of S. The set S is bounded, because no distance exceeds the largest one. In finite
dimension, finitely many open balls of radius δ / 2 therefore cover S, and each of them contains
at most one point of S. Hence S is finite.
-/
theorem finite_distance_set_imp_finite_set_of_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : Set E) (hdis : (Set.distances S).Finite) : S.Finite := by
  -- A set with at most one point is finite.
  rcases S.subsingleton_or_nontrivial with hS | ⟨a, ha, b, hb, hab⟩
  · exact hS.finite
  have : ProperSpace E := FiniteDimensional.proper_real E
  -- The smallest distance δ is positive.
  have hne : hdis.toFinset.Nonempty :=
    ⟨dist a b, hdis.mem_toFinset.mpr ⟨a, ha, b, hb, hab, rfl⟩⟩
  obtain ⟨δ, hδ, hmin⟩ : ∃ δ > 0, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y := by
    refine ⟨hdis.toFinset.min' hne, ?_, fun x hx y hy hxy =>
      Finset.min'_le _ _ (hdis.mem_toFinset.mpr ⟨x, hx, y, hy, hxy, rfl⟩)⟩
    obtain ⟨x, -, y, -, hxy, hr⟩ := hdis.mem_toFinset.mp (Finset.min'_mem _ hne)
    rw [hr]
    exact dist_pos.mpr hxy
  -- The set S is bounded, because no distance exceeds the largest one.
  have hbounded : Bornology.IsBounded S := by
    obtain ⟨C, hC⟩ := hdis.bddAbove
    rw [Metric.isBounded_iff]
    refine ⟨max C 0, fun x hx y hy => ?_⟩
    by_cases hxy : x = y
    · simp [hxy]
    · exact le_max_of_le_left (hC ⟨x, hx, y, hy, hxy, rfl⟩)
  -- Finitely many open balls of radius δ / 2 cover S.
  obtain ⟨t, -, ht, hcover⟩ :=
    hbounded.isCompact_closure.finite_cover_balls (half_pos hδ)
  -- Each of these balls contains at most one point of S.
  have hball : ∀ c ∈ t, (S ∩ Metric.ball c (δ / 2)).Finite := fun c _ =>
    Set.Subsingleton.finite fun x hx y hy => by
      by_contra hxy
      have h1 := hmin x hx.1 y hy.1 hxy
      have h2 := dist_triangle_right x y c
      have h3 := Metric.mem_ball.mp hx.2
      have h4 := Metric.mem_ball.mp hy.2
      linarith
  refine (ht.biUnion hball).subset fun x hx => ?_
  obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp (hcover (subset_closure hx))
  exact Set.mem_iUnion₂.mpr ⟨c, hc, hx, hxc⟩

-- The original lemma is the special case of Euclidean spaces.
example {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) (hdis : (Set.distances S).Finite) :
    S.Finite :=
  finite_distance_set_imp_finite_set_of_finiteDimensional S hdis
