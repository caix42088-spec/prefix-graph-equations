import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace PrefixGap

/-- A lower forcing held at every later block accumulates with factor p/(p²-1). -/
theorem accumulate_on_tail {p h : ℝ} (hp : 1 < p) (D : ℕ → ℝ)
    (nonnegative : ∀ n, 0 ≤ D n) (step : ∀ n, h + D (n+1)/p ≤ p * D n)
    (k : ℕ) : p*h/(p^2-1) ≤ D k := by
  let infimum := sInf (Set.range D)
  have hpos : 0 < p := zero_lt_one.trans hp
  have bounded : BddBelow (Set.range D) := ⟨0, by
    rintro x ⟨n, rfl⟩
    exact nonnegative n⟩
  have below (n : ℕ) : infimum ≤ D n := csInf_le bounded (Set.mem_range_self n)
  have fixed : (h + infimum / p) / p ≤ infimum := by
    apply le_csInf ⟨D 0, Set.mem_range_self 0⟩
    rintro x ⟨n, rfl⟩
    apply (div_le_iff₀ hpos).2
    calc
      h + infimum/p ≤ h + D (n+1)/p :=
        add_le_add_left (div_le_div_of_nonneg_right (below (n+1)) hpos.le) _
      _ ≤ D n * p := (step n).trans_eq (mul_comm _ _)
  have multiplied := mul_le_mul_of_nonneg_right ((div_le_iff₀ hpos).1 fixed) hpos.le
  rw [add_mul, div_mul_cancel₀ _ hpos.ne'] at multiplied
  have denominator : 0 < p^2-1 := by nlinarith [mul_pos (sub_pos.mpr hp) hpos]
  apply le_trans _ (below k)
  apply (div_le_iff₀ denominator).2
  nlinarith [multiplied]

end PrefixGap

#print axioms PrefixGap.accumulate_on_tail

