import P1Core

/-! Construction of a solution with prescribed increase in its discounted orbit limits. -/

namespace PrefixClassification

open Finset Filter Set
open scoped BigOperators Topology

/-- The upper endpoint bounds every value of the scaling function in the prefix. -/
private theorem logF_add_scales_le {φ : ℕ → ℕ} {p : ℝ} (hp : 0 < p)
    (u : ℕ → ℝ) {h : ℕ → ℝ} (hh : Scales φ p h) (i : ℕ) :
    logF φ p (u + h) i ≤ logF φ p u i + h i := by
  have hsum : (∑ j ∈ range (φ i + 1), Real.exp ((u + h) j)) ≤
      (∑ j ∈ range (φ i + 1), Real.exp (u j)) * Real.exp (h (φ i)) := by
    rw [Finset.sum_mul]
    apply sum_le_sum
    intro j hj
    rw [Pi.add_apply, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (hh.2.1 (Nat.le_of_lt_succ (mem_range.mp hj)))) (Real.exp_pos _).le
  have hlog := Real.log_le_log (range_sum_exp_pos (u + h) (φ i)) hsum
  rw [Real.log_mul (range_sum_exp_pos u (φ i)).ne' (Real.exp_pos _).ne',
    Real.log_exp, hh.2.2 i] at hlog
  calc
    logF φ p (u + h) i ≤ p⁻¹ *
        (Real.log (∑ j ∈ range (φ i + 1), Real.exp (u j)) + p * h i) :=
      mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hp.le)
    _ = logF φ p u i + h i := by
      rw [mul_add, inv_mul_cancel_left₀ hp.ne']
      rfl

/-- Take the pointwise infimum of all supersolutions above the lower bound. -/
private theorem fixed_point_between (F : (ℕ → ℝ) → ℕ → ℝ) (hF : Monotone F)
    {g U : ℕ → ℝ} (hgU : g ≤ U) (hgF : g ≤ F g) (hFU : F U ≤ U) :
    ∃ v, F v = v ∧ g ≤ v ∧ v ≤ U := by
  let A (i : ℕ) : Set ℝ := {t | ∃ w : ℕ → ℝ, g ≤ w ∧ F w ≤ w ∧ w i = t}
  let v (i : ℕ) : ℝ := sInf (A i)
  have hne (i : ℕ) : (A i).Nonempty := ⟨U i, U, hgU, hFU, rfl⟩
  have hbound (i : ℕ) : BddBelow (A i) := by
    refine ⟨g i, ?_⟩
    rintro _ ⟨w, hgw, _, rfl⟩
    exact hgw i
  have hgv : g ≤ v := by
    intro i
    apply le_csInf (hne i)
    rintro _ ⟨w, hgw, _, rfl⟩
    exact hgw i
  have hleast {w : ℕ → ℝ} (hgw : g ≤ w) (hw : F w ≤ w) : v ≤ w := by
    intro i
    exact csInf_le (hbound i) (show w i ∈ A i from ⟨w, hgw, hw, rfl⟩)
  have hFv : F v ≤ v := by
    intro i
    apply le_csInf (hne i)
    rintro _ ⟨w, hgw, hw, rfl⟩
    exact (hF (hleast hgw hw) i).trans (hw i)
  exact ⟨v, le_antisymm hFv (hleast (hgF.trans (hF hgv)) (hF hFv)),
    hgv, hleast hgU hFU⟩

/-- Every nonnegative monotone scaling increment is realized over a given solution.
The pointwise bounds also identify the discounted limit of the constructed solution. -/
theorem log_solution_realizes_profiles {φ : ℕ → ℕ} (hφ : Monotone φ) {p : ℝ}
    (hp : 1 < p) {u b h : ℕ → ℝ} (hu : LogSolution φ p u) (hb : OrbitTrace φ p u b)
    (hbscale : Scales φ p b) (hble : b ≤ u) (hh : Scales φ p h) :
    ∃ v, LogSolution φ p v ∧ OrbitTrace φ p v (b + h) ∧ b + h ≤ v ∧ v ≤ u + h := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hlow : b + h ≤ logF φ p (b + h) := by
    intro i
    calc
      (b + h) i = p⁻¹ * (b + h) (φ i) := by
        simp only [Pi.add_apply, hbscale.2.2, hh.2.2, mul_add, inv_mul_cancel_left₀ hp0.ne']
      _ ≤ logF φ p (b + h) i := logF_edge_lower hp0 _ le_rfl
  have hupp : logF φ p (u + h) ≤ u + h := by
    intro i
    simpa only [hu.2.2, Pi.add_apply] using logF_add_scales_le (φ := φ) hp0 u hh i
  obtain ⟨v, hvfix, hgv, hvU⟩ := fixed_point_between (logF φ p) (logF_mono hp0)
    (add_le_add_right hble h) hlow hupp
  refine ⟨v, ⟨fun i => (add_nonneg (hbscale.1 i) (hh.1 i)).trans (hgv i), ?_, hvfix⟩,
    ?_, hgv, hvU⟩
  · simpa only [hvfix] using logF_ordered hφ hp0 v
  · intro n
    have hconst : Tendsto (fun _ : ℕ => (b + h) n) atTop (𝓝 ((b + h) n)) :=
      tendsto_const_nhds
    have hupper : Tendsto (fun k : ℕ => p⁻¹ ^ k * u ((φ^[k]) n) + h n)
        atTop (𝓝 ((b + h) n)) := (hb n).add tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hconst hupper (fun k => ?_) (fun k => ?_)
    · have hk := mul_le_mul_of_nonneg_left (hgv ((φ^[k]) n))
        (pow_nonneg (inv_nonneg.mpr hp0.le) k)
      simpa only [Pi.add_apply, mul_add, scales_iterate hp0 hbscale, scales_iterate hp0 hh] using hk
    · have hk := mul_le_mul_of_nonneg_left (hvU ((φ^[k]) n))
        (pow_nonneg (inv_nonneg.mpr hp0.le) k)
      simpa only [Pi.add_apply, mul_add, scales_iterate hp0 hh] using hk

end PrefixClassification

#print axioms PrefixClassification.log_solution_realizes_profiles
