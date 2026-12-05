import Theorems.AndersonTheorem.A
import Theorems.AndersonTheorem.B

namespace TuriMath.AndersonTheorem

open Pointwise

/-- `-K = K` iff `K` is closed under negation. -/
private lemma neg_eq_iff {α : Type*} [AddCommGroup α] (K : Set α) :
    -K = K ↔ ∀ x ∈ K, -x ∈ K := by
  constructor
  · intro h x hx
    rw [← h]; simpa using hx
  · intro h
    ext x
    constructor
    · intro hx
      have := h _ (Set.mem_neg.mp hx)
      simpa using this
    · intro hx
      exact Set.mem_neg.mpr (h x hx)

/-- A and B state the same theorem. -/
theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro hA n K hc hk hi hs f h0 hsym hint hL c hc0 hc1 y
    exact hA n K f hc hk hi ((neg_eq_iff K).2 hs) h0 hsym hint hL c hc0 hc1 y
  · intro hB n K f hc hk hi hs h0 hsym hint hL c hc0 hc1 y
    exact hB n K hc hk hi ((neg_eq_iff K).1 hs) f h0 hsym hint
      (fun t ht => hL t ht) c hc0 hc1 y

end TuriMath.AndersonTheorem
