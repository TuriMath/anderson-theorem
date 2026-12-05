import Theorems.AndersonTheorem.A
import Theorems.AndersonTheorem.Lemmas.TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Section

/-!
# Anderson's theorem: proof (Euler)

Strategy (Anderson 1955, via Brunn's concavity principle, cf. Gardner 2002, §11):

1. Layer cake: `∫_K f(x+v) dx = ∫_{t>0} vol(K ∩ {x | x + v ∈ L_t}) dt` with `L_t = {f ≥ t}`.
2. For each `t > 0`, `L_t` is convex and symmetric. The set
   `S = {(s,x) | x ∈ K, x + s•y ∈ L_t} ⊆ ℝ × ℝⁿ` is convex, so by Brunn's concavity principle
   (ported from TauCeti, see `Lemmas/`) `s ↦ vol(S_s)^{1/n}` is concave; by symmetry it is even,
   hence `vol(S_1) ≤ vol(S_c)` for `c ∈ [0,1]`.
3. Integrate over `t`.
-/

open MeasureTheory Set
open scoped Pointwise ENNReal

namespace TuriMath.AndersonTheorem

variable {n : ℕ}

/-- The geometric heart: for convex symmetric `K`, `L`, the volume of `K ∩ (L - s y)` is
non-increasing in `s ∈ [0,1]`. -/
lemma key (hn : n ≠ 0) {K L : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K)
    (hL : Convex ℝ L) (hKs : ∀ x ∈ K, -x ∈ K) (hLs : ∀ x ∈ L, -x ∈ L)
    (y : EuclideanSpace ℝ (Fin n)) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    volume (K ∩ {x | x + y ∈ L}) ≤ volume (K ∩ {x | x + c • y ∈ L}) := by
  let φ : ℝ × EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.snd ℝ ℝ _ + (LinearMap.fst ℝ ℝ _).smulRight y
  let S : Set (ℝ × EuclideanSpace ℝ (Fin n)) := (LinearMap.snd ℝ ℝ _) ⁻¹' K ∩ φ ⁻¹' L
  have hS : Convex ℝ S := (hK.linear_preimage _).inter (hL.linear_preimage _)
  have hfib : ∀ s : ℝ, Prod.mk s ⁻¹' S = K ∩ {x | x + s • y ∈ L} := fun s => rfl
  have hsymm : volume (Prod.mk (-1 : ℝ) ⁻¹' S) = volume (Prod.mk (1 : ℝ) ⁻¹' S) := by
    have : Prod.mk (-1 : ℝ) ⁻¹' S = Neg.neg ⁻¹' (Prod.mk (1 : ℝ) ⁻¹' S) := by
      ext x
      simp only [hfib, mem_preimage, mem_inter_iff, mem_setOf_eq]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨hKs _ h1, ?_⟩
        have := hLs _ h2
        convert this using 1
        simp only [neg_smul, one_smul, neg_add_rev, neg_neg]
        abel
      · rintro ⟨h1, h2⟩
        refine ⟨by simpa using hKs _ h1, ?_⟩
        have := hLs _ h2
        convert this using 1
        simp only [neg_smul, one_smul, neg_add_rev, neg_neg]
        abel
    rw [this]
    exact Measure.measure_preimage_neg _ _
  by_cases h : volume (Prod.mk (1 : ℝ) ⁻¹' S) = 0
  · have := h
    rw [hfib, one_smul] at this
    rw [this]; exact bot_le
  have hne1 : (Prod.mk (1 : ℝ) ⁻¹' S).Nonempty := nonempty_of_measure_ne_zero h
  have hne2 : (Prod.mk (-1 : ℝ) ⁻¹' S).Nonempty :=
    nonempty_of_measure_ne_zero (by rwa [hsymm])
  have hb := hS.mul_volume_preimage_prodMk_rpow_add_mul_volume_preimage_prodMk_rpow_le hne1 hne2
    (a := (1 + c) / 2) (b := (1 - c) / 2) (by linarith) (by linarith) (by ring)
  have hpt : ((1 + c) / 2) • (1 : ℝ) + ((1 - c) / 2) • (-1 : ℝ) = c := by
    simp only [smul_eq_mul]; ring
  rw [hpt, hsymm, ← add_mul, ← ENNReal.ofReal_add (by linarith) (by linarith),
    show (1 + c) / 2 + (1 - c) / 2 = 1 by ring, ENNReal.ofReal_one, one_mul,
    finrank_euclideanSpace_fin] at hb
  have hr : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
  have := (ENNReal.rpow_le_rpow_iff hr).1 hb
  simpa [hfib, one_smul] using this

/-- **Anderson's theorem.** -/
theorem main : A.Statement := by
  intro n K f hK hKc hKi hKs h0 hfs hint hL c hc0 hc1 y
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : c • y = y := Subsingleton.elim _ _
    rw [this]
  have hKs' : ∀ x ∈ K, -x ∈ K := fun x hx => by
    have : -x ∈ -K := Set.neg_mem_neg.2 hx
    rwa [hKs] at this
  have hmeas : MeasurableSet K := hKc.isClosed.measurableSet
  have aem : ∀ v : EuclideanSpace ℝ (Fin n), AEStronglyMeasurable (fun x => f (x + v)) volume :=
    fun v => hint.aestronglyMeasurable.comp_quasiMeasurePreserving
      (measurePreserving_add_right volume v).quasiMeasurePreserving
  have rep : ∀ v : EuclideanSpace ℝ (Fin n), ∫ x in K, f (x + v) =
      (∫⁻ x in K, ENNReal.ofReal (f (x + v))).toReal := fun v =>
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => h0 _)
      (aem v).restrict
  have fin : ∀ v : EuclideanSpace ℝ (Fin n), ∫⁻ x in K, ENNReal.ofReal (f (x + v)) ≠ ∞ :=
    fun v => ((setLIntegral_le_lintegral K _).trans_lt (by
      rw [lintegral_add_right_eq_self (fun x => ENNReal.ofReal (f x)) v]
      exact hint.lintegral_lt_top)).ne
  have layer : ∀ v : EuclideanSpace ℝ (Fin n), ∫⁻ x in K, ENNReal.ofReal (f (x + v)) =
      ∫⁻ t in Ioi (0 : ℝ), volume ({x | f (x + v) ≥ t} ∩ K) := fun v => by
    rw [lintegral_eq_lintegral_meas_le (volume.restrict K) (Filter.Eventually.of_forall fun x => h0 _)
      (aem v).aemeasurable.restrict]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [Measure.restrict_apply' hmeas]
  show ∫ x in K, f (x + y) ≤ ∫ x in K, f (x + c • y)
  rw [rep, rep]
  refine ENNReal.toReal_mono (fin _) ?_
  rw [layer, layer]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
  have hLc : Convex ℝ {x | f x ≥ t} := hL t (le_of_lt ht)
  have := key hn.ne' hK hLc hKs' (fun x hx => by
    show f (-x) ≥ t
    rw [← hfs]; exact hx) y hc0 hc1
  rw [inter_comm, inter_comm {x | f (x + c • y) ≥ t}]
  exact this

end TuriMath.AndersonTheorem
