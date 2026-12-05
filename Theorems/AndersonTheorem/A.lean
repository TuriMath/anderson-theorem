import Mathlib

/-!
# Anderson's theorem — statement A (Noether)

Source: T. W. Anderson, Proc. Amer. Math. Soc. 6 (1955), 170–176; Wikipedia,
"Anderson's theorem", *Statement of the theorem*. Issue TuriMath/anderson-theorem#1.
-/

open MeasureTheory Set
open scoped Pointwise

namespace TuriMath.AndersonTheorem.A

/-- **Anderson's theorem.**

Mapping from the source quote to the Lean:
* "n-dimensional Euclidean space **R**ⁿ" — `EuclideanSpace ℝ (Fin n)` for an arbitrary `n : ℕ`;
  `dx` and every integral are Lebesgue measure `volume` and the (Bochner) Lebesgue integral.
* "*K* a convex body" — `Convex ℝ K`, `IsCompact K`, `(interior K).Nonempty`
  (convex body = compact convex set with non-empty interior, per the issue notes).
* "symmetric with respect to reflection in the origin, i.e. *K* = −*K*" — `-K = K`
  (pointwise negation of a set).
* "*f* : **R**ⁿ → **R**" — `f : EuclideanSpace ℝ (Fin n) → ℝ`.
* "*f*(*x*) ≥ 0 for all *x*" — `∀ x, 0 ≤ f x`.
* "*f*(*x*) = *f*(−*x*) for all *x*" — `∀ x, f x = f (-x)`.
* "∫_{**R**ⁿ} *f*(*x*) d*x* < +∞" (globally integrable) — `Integrable f volume`
  (measurable, here a.e.-strongly measurable, with finite integral of `|f|`; `f ≥ 0` so
  this is exactly finiteness of `∫ f`).
* "*L*(*f*, *t*) = { *x* | *f*(*x*) ≥ *t* } convex for every *t* ≥ 0" —
  `∀ t : ℝ, 0 ≤ t → Convex ℝ {x | f x ≥ t}`.
* "for any 0 ≤ *c* ≤ 1 and *y* ∈ **R**ⁿ" — `∀ c : ℝ, 0 ≤ c → c ≤ 1 → ∀ y`.
* "∫_*K* *f*(*x* + *c y*) d*x* ≥ ∫_*K* *f*(*x* + *y*) d*x*" —
  `∫ x in K, f (x + c • y) ≥ ∫ x in K, f (x + y)` (set integrals w.r.t. `volume`).

Choice: the Bochner integral is used. Under `Integrable f` every translate `x ↦ f (x + v)` is
integrable on `K`, so both sides are the genuine (finite) Lebesgue integrals, never the junk
value `0`.
-/
def Statement : Prop :=
  ∀ (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ),
    Convex ℝ K → IsCompact K → (interior K).Nonempty → -K = K →
    (∀ x, 0 ≤ f x) →
    (∀ x, f x = f (-x)) →
    Integrable f volume →
    (∀ t : ℝ, 0 ≤ t → Convex ℝ {x | f x ≥ t}) →
    ∀ c : ℝ, 0 ≤ c → c ≤ 1 → ∀ y : EuclideanSpace ℝ (Fin n),
      ∫ x in K, f (x + c • y) ≥ ∫ x in K, f (x + y)

/-! ## Sanity section

For every dimension `n`, all hypotheses hold at once, with a non-trivial `f`:
`K` = the closed unit ball and `f` = the indicator (value `1`) of the closed unit ball. -/

example (n : ℕ) :
    ∃ (K : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ),
      Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty ∧ -K = K ∧
      (∀ x, 0 ≤ f x) ∧
      (∀ x, f x = f (-x)) ∧
      Integrable f volume ∧
      (∀ t : ℝ, 0 ≤ t → Convex ℝ {x | f x ≥ t}) ∧
      f 0 = 1 := by
  set B : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 1 with hB
  refine ⟨B, B.indicator (fun _ => (1 : ℝ)), convex_closedBall 0 1,
    isCompact_closedBall 0 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨0, ?_⟩
    rw [hB, interior_closedBall (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero]
    exact Metric.mem_ball_self one_pos
  · ext x
    simp [hB]
  · intro x
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) x
  · intro x
    classical
    rw [Set.indicator_apply, Set.indicator_apply]
    simp [hB]
  · have hfin : volume B ≠ ⊤ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).measure_lt_top.ne
    exact (integrableOn_const hfin).integrable_indicator measurableSet_closedBall
  · intro t ht
    rcases eq_or_lt_of_le ht with h0 | h0
    · subst h0
      have : {x : EuclideanSpace ℝ (Fin n) | B.indicator (fun _ => (1 : ℝ)) x ≥ 0} = univ := by
        ext x; simp [Set.indicator_nonneg (fun _ _ => zero_le_one) x]
      rw [this]; exact convex_univ
    by_cases h1 : t ≤ 1
    · have : {x : EuclideanSpace ℝ (Fin n) | B.indicator (fun _ => (1 : ℝ)) x ≥ t} = B := by
        ext x
        by_cases hx : x ∈ B
        · simp [hx, h1]
        · simp [hx, h0]
      rw [this]; exact convex_closedBall 0 1
    · have : {x : EuclideanSpace ℝ (Fin n) | B.indicator (fun _ => (1 : ℝ)) x ≥ t} = ∅ := by
        ext x
        have h1' : 1 < t := lt_of_not_ge h1
        by_cases hx : x ∈ B
        · simp [Set.indicator_of_mem hx, h1']
        · simp [Set.indicator_of_notMem hx, h0]
      rw [this]; exact convex_empty
  · simp [hB]

end TuriMath.AndersonTheorem.A
