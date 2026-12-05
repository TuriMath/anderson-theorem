import Mathlib

/-!
# Anderson's theorem — statement B (Gauss, blind formalizer)

Source (issue TuriMath/anderson-theorem#1): Wikipedia, "Anderson's theorem", *Statement of the
theorem*; T. W. Anderson, Proc. Amer. Math. Soc. 6 (1955), 170–176.

> Let K be a convex body in n-dimensional Euclidean space Rⁿ that is symmetric with respect to
> reflection in the origin, i.e. K = −K. Let f : Rⁿ → R be a non-negative, symmetric, globally
> integrable function; i.e.
> * f(x) ≥ 0 for all x ∈ Rⁿ;
> * f(x) = f(−x) for all x ∈ Rⁿ;
> * ∫_{Rⁿ} f(x) dx < +∞.
>
> Suppose also that the super-level sets L(f, t) of f, defined by
> L(f, t) = { x ∈ Rⁿ | f(x) ≥ t }, are convex subsets of Rⁿ for every t ≥ 0. (This property is
> sometimes referred to as being unimodal.) Then, for any 0 ≤ c ≤ 1 and y ∈ Rⁿ,
> ∫_K f(x + c y) dx ≥ ∫_K f(x + y) dx.

## Line-by-line mapping (source → Lean)

* "n-dimensional Euclidean space Rⁿ" (any n) → `∀ n : ℕ`, `E n = EuclideanSpace ℝ (Fin n)`.
* "dx", "∫" → Lebesgue measure `volume` on `E n`; integrals are Lebesgue (Bochner) integrals.
* "K a convex body" (issue note: compact convex with non-empty interior) →
  `Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty`.
* "K = −K" → written pointwise: `∀ x ∈ K, -x ∈ K` (applied twice this gives K = −K).
* "f : Rⁿ → R" → `f : E n → ℝ`.
* "f(x) ≥ 0 for all x" → `∀ x, 0 ≤ f x`.
* "f(x) = f(−x) for all x" → `∀ x, f x = f (-x)`.
* "∫_{Rⁿ} f(x) dx < +∞", "globally integrable" (issue note: Lebesgue integrable on all of Rⁿ, in
  particular measurable) → `Integrable f volume`.
* "L(f, t) = {x | f(x) ≥ t} convex for every t ≥ 0" → `∀ t : ℝ, 0 ≤ t → Convex ℝ (L f t)`, with
  `L f t = {x | t ≤ f x}` (checked on an example below).
* "for any 0 ≤ c ≤ 1 and y ∈ Rⁿ" → `∀ c : ℝ, 0 ≤ c → c ≤ 1 → ∀ y : E n`.
* "∫_K f(x + c y) dx ≥ ∫_K f(x + y) dx" →
  `∫ x in K, f (x + y) ≤ ∫ x in K, f (x + c • y)` (set integrals over K for `volume`). Since f is
  integrable and Lebesgue measure is translation-invariant, both integrands are integrable on K,
  so these Bochner integrals are the genuine (finite) values; no junk value 0 is involved.
-/

namespace TuriMath.AndersonTheorem.B

open MeasureTheory

/-- Euclidean n-space. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The super-level set `L(f, t) = {x | f(x) ≥ t}`. -/
def L {n : ℕ} (f : E n → ℝ) (t : ℝ) : Set (E n) := {x | t ≤ f x}

/-- Anderson's theorem (1955): integrating a symmetric unimodal integrable function over a
symmetric convex body, the integral does not increase when the function is shifted from `c • y`
to `y` (0 ≤ c ≤ 1). -/
def Statement : Prop :=
  ∀ (n : ℕ) (K : Set (E n)),
    Convex ℝ K → IsCompact K → (interior K).Nonempty →
    (∀ x ∈ K, -x ∈ K) →
    ∀ (f : E n → ℝ),
      (∀ x, 0 ≤ f x) →
      (∀ x, f x = f (-x)) →
      Integrable f volume →
      (∀ t : ℝ, 0 ≤ t → Convex ℝ (L f t)) →
      ∀ (c : ℝ), 0 ≤ c → c ≤ 1 → ∀ (y : E n),
        ∫ x in K, f (x + y) ≤ ∫ x in K, f (x + c • y)

/-- `L f t` really is `{x | f x ≥ t}`. -/
lemma mem_L {n : ℕ} (f : E n → ℝ) (t : ℝ) (x : E n) : x ∈ L f t ↔ f x ≥ t := Iff.rfl

/-! ## Sanity section: the hypotheses can all hold at once -/

/-- The indicator of the closed unit ball, a standard symmetric unimodal integrable function. -/
noncomputable def bump (n : ℕ) : E n → ℝ := (Metric.closedBall (0 : E n) 1).indicator 1

lemma bump_apply {n : ℕ} (x : E n) : bump n x = if ‖x‖ ≤ 1 then 1 else 0 := by
  unfold bump
  by_cases h : ‖x‖ ≤ 1
  · rw [Set.indicator_of_mem (by simpa using h)]; simp [h]
  · rw [Set.indicator_of_notMem (by simpa using h)]; simp [h]

lemma convex_L_bump (n : ℕ) (t : ℝ) (ht : 0 ≤ t) : Convex ℝ (L (bump n) t) := by
  rcases ht.eq_or_lt with rfl | ht0
  · have : L (bump n) 0 = Set.univ := by
      ext x; simp only [L, Set.mem_ofPred_eq, Set.mem_univ, iff_true, bump_apply]
      split_ifs <;> norm_num
    rw [this]; exact convex_univ
  · by_cases h1 : t ≤ 1
    · have : L (bump n) t = Metric.closedBall 0 1 := by
        ext x; simp only [L, Set.mem_ofPred_eq, bump_apply, mem_closedBall_zero_iff]
        split_ifs with h
        · simp [h, h1]
        · simp only [h, iff_false, not_le]; linarith
      rw [this]; exact convex_closedBall _ _
    · have : L (bump n) t = ∅ := by
        ext x; simp only [L, Set.mem_ofPred_eq, bump_apply, Set.mem_empty_iff_false, iff_false]
        split_ifs <;> push Not at h1 ⊢ <;> linarith
      rw [this]; exact convex_empty

lemma integrable_bump (n : ℕ) : Integrable (bump n) volume :=
  (integrableOn_const (C := (1 : ℝ)) measure_closedBall_lt_top.ne).integrable_indicator
    measurableSet_closedBall

/-- All hypotheses hold at once, in every dimension n, for K = closed unit ball, f = `bump n`. -/
example (n : ℕ) :
    Convex ℝ (Metric.closedBall (0 : E n) 1) ∧ IsCompact (Metric.closedBall (0 : E n) 1) ∧
    (interior (Metric.closedBall (0 : E n) 1)).Nonempty ∧
    (∀ x ∈ Metric.closedBall (0 : E n) 1, -x ∈ Metric.closedBall (0 : E n) 1) ∧
    (∀ x, 0 ≤ bump n x) ∧ (∀ x, bump n x = bump n (-x)) ∧ Integrable (bump n) volume ∧
    (∀ t : ℝ, 0 ≤ t → Convex ℝ (L (bump n) t)) := by
  refine ⟨convex_closedBall _ _, isCompact_closedBall _ _, ?_, ?_, ?_, ?_, integrable_bump n,
    convex_L_bump n⟩
  · rw [interior_closedBall _ one_ne_zero]
    exact ⟨0, Metric.mem_ball_self one_pos⟩
  · intro x hx; simpa using hx
  · intro x; rw [bump_apply]; split_ifs <;> norm_num
  · intro x; simp [bump_apply]

/-! ## Concrete checks -/

/-- n = 1: `L(bump, 1/2)` is the segment [−1, 1]: the point 1 is in it, the point 2 is not. -/
example : (EuclideanSpace.single 0 1 : E 1) ∈ L (bump 1) (1 / 2) ∧
    (EuclideanSpace.single 0 2 : E 1) ∉ L (bump 1) (1 / 2) := by
  simp [L, bump_apply]; norm_num

/-- A non-example: the indicator of the shell 1 ≤ ‖x‖ ≤ 2 is symmetric but not unimodal
(its level set at t = 1 is not convex: it holds ±(3/2) but not their midpoint 0). -/
example : ¬ Convex ℝ (L ((Metric.closedBall (0 : E 1) 2 \ Metric.ball 0 1).indicator 1) 1) := by
  intro h
  have hp : (EuclideanSpace.single 0 (3/2) : E 1) ∈
      L ((Metric.closedBall (0 : E 1) 2 \ Metric.ball 0 1).indicator 1) 1 := by
    simp [L]; norm_num
  have hm : (-EuclideanSpace.single 0 (3/2) : E 1) ∈
      L ((Metric.closedBall (0 : E 1) 2 \ Metric.ball 0 1).indicator 1) 1 := by
    simp [L]; norm_num
  have := h hp hm (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  norm_num [L] at this

/-- In E 1 the norm is the absolute value of the single coordinate. -/
lemma norm_E1 (x : E 1) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

/-- The volume of a closed ball of radius r ≥ 0 in E 1 is 2r. -/
lemma volume_closedBall_E1 (x : E 1) (r : ℝ) :
    volume (Metric.closedBall x r) = ENNReal.ofReal r * 2 := by
  rw [InnerProductSpace.volume_closedBall_of_dim_odd (k := 0) (by simp)]
  simp

/-- Value check, n = 1, K = [−1, 1], f = `bump 1`, c = 0: ∫_K f(x) dx = |[−1, 1]| = 2. -/
example : ∫ x in Metric.closedBall (0 : E 1) 1, bump 1 (x + (0 : ℝ) • EuclideanSpace.single 0 1)
    = 2 := by
  simp only [zero_smul, add_zero]
  rw [show (fun x => bump 1 x) = bump 1 from rfl, bump,
    integral_indicator measurableSet_closedBall, Measure.restrict_restrict measurableSet_closedBall,
    Set.inter_self, Pi.one_def, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real, volume_closedBall_E1]
  simp

/-- Value check, n = 1, K = [−1, 1], f = `bump 1`, y = 1, c = 1: x ∈ K and x + 1 ∈ K means
x ∈ [−1, 0], so ∫_K f(x + y) dx = 1. Together with the previous check: 2 ≥ 1, as the theorem says
for c = 0. -/
example : ∫ x in Metric.closedBall (0 : E 1) 1, bump 1 (x + (1 : ℝ) • EuclideanSpace.single 0 1)
    = 1 := by
  set e : E 1 := EuclideanSpace.single 0 1
  have hS : Metric.closedBall (0 : E 1) 1 ∩ {x | x + e ∈ Metric.closedBall (0 : E 1) 1} =
      Metric.closedBall (-(1/2 : ℝ) • e) (1/2) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Metric.mem_closedBall,
      dist_eq_norm, norm_E1]
    simp [e, abs_le]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hf : (fun x => bump 1 (x + (1 : ℝ) • e)) =
      {x | x + e ∈ Metric.closedBall (0 : E 1) 1}.indicator 1 := by
    funext x
    simp only [one_smul, bump]
    by_cases h : x + e ∈ Metric.closedBall (0 : E 1) 1
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show x ∈ {x | x + e ∈ _} from h)]; rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show x ∉ {x | x + e ∈ _} from h)]
  rw [hf, integral_indicator, Measure.restrict_restrict, Set.inter_comm, hS, Pi.one_def,
    setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_closedBall_E1]
  · norm_num
  · exact (measurableSet_closedBall).preimage (by fun_prop)
  · exact (measurableSet_closedBall).preimage (by fun_prop)

end TuriMath.AndersonTheorem.B
