import P1Core

/-! The fastest endpoint orbit detects order between logarithmic solutions. -/

namespace PrefixClassification

open Finset Filter
open scoped BigOperators Topology

private theorem exp_row {φ : ℕ → ℕ} {p : ℝ} (hp : 0 < p)
    {w : ℕ → ℝ} (hw : LogSolution φ p w) (i : ℕ) :
    (∑ j ∈ range (φ i + 1), Real.exp (w j)) = Real.exp (p * w i) := by
  have he := congrFun hw.2.2 i
  change p⁻¹ * Real.log (∑ j ∈ range (φ i + 1), Real.exp (w j)) = w i at he
  have hlog : Real.log (∑ j ∈ range (φ i + 1), Real.exp (w j)) = p * w i := by
    rw [← he, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
  rw [← hlog, Real.exp_log (range_sum_exp_pos w _)]

/-- At least one child amplifies the signed difference by a factor of `p`. -/
private theorem difference_child {φ : ℕ → ℕ} {p : ℝ} (hp : 0 < p)
    {u v : ℕ → ℝ} (hu : LogSolution φ p u) (hv : LogSolution φ p v) (i : ℕ) :
    ∃ j ≤ φ i, p * (u i - v i) ≤ u j - v j := by
  by_contra hnone
  have hs : (range (φ i + 1)).Nonempty := ⟨0, mem_range.mpr (Nat.zero_lt_succ _)⟩
  have hlt :
      (∑ j ∈ range (φ i + 1), Real.exp (u j)) <
        Real.exp (p * (u i - v i)) * ∑ j ∈ range (φ i + 1), Real.exp (v j) := by
    rw [mul_sum]
    apply sum_lt_sum_of_nonempty hs
    intro j hj
    have hdiff : u j - v j < p * (u i - v i) :=
      lt_of_not_ge (fun h => hnone ⟨j, Nat.lt_succ_iff.mp (mem_range.mp hj), h⟩)
    rw [← Real.exp_add]
    exact Real.exp_lt_exp.mpr (by linarith)
  rw [exp_row hp hu i, exp_row hp hv i, ← Real.exp_add] at hlt
  have hbad := Real.exp_lt_exp.mp hlt
  linarith only [show p * (u i - v i) + p * v i = p * u i by ring, hbad]

private theorem trace_le_origin {φ : ℕ → ℕ} {p : ℝ} (hp : 0 < p)
    {v h : ℕ → ℝ} (hv : LogSolution φ p v) (hh : OrbitTrace φ p v h) (i : ℕ) :
    h i ≤ v i := by
  apply le_of_tendsto' (hh i)
  intro k
  simpa using discounted_antitone hp hv i (Nat.zero_le k)

/-- Coordinatewise order of endpoint traces implies coordinatewise order of the
solutions, for any monotone prefix with real exponent greater than one. -/
theorem trace_order_reflects {φ : ℕ → ℕ} {p : ℝ} {u v g h : ℕ → ℝ}
    (hφ : Monotone φ) (hp : 1 < p)
    (hu : LogSolution φ p u) (hv : LogSolution φ p v)
    (hg : OrbitTrace φ p u g) (hh : OrbitTrace φ p v h) (hgh : g ≤ h) :
    u ≤ v := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hβ : 0 ≤ p⁻¹ := inv_nonneg.mpr hp0.le
  choose next hnext hamp using difference_child hp0 hu hv
  intro i
  let a (t : ℕ) := (next^[t]) i
  have hsucc (t : ℕ) : a (t + 1) = next (a t) := Function.iterate_succ_apply' _ _ _
  have hreach (k m : ℕ) : a (k + m) ≤ (φ^[m]) (a k) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.add_succ, hsucc, Function.iterate_succ_apply']
      exact (hnext _).trans (hφ ih)
  let U (t : ℕ) := (p⁻¹)^t * u (a t)
  let A := iInf U
  have hbounded : BddBelow (Set.range U) := by
    refine ⟨0, ?_⟩
    rintro z ⟨k, rfl⟩
    exact mul_nonneg (pow_nonneg hβ _) (hu.1 _)
  have hfloor (k : ℕ) : A ≤ U k := ciInf_le hbounded k
  have htrace (k : ℕ) : A ≤ (p⁻¹)^k * g (a k) := by
    apply ge_of_tendsto' ((hg (a k)).const_mul ((p⁻¹)^k))
    intro m
    calc
      A ≤ U (k + m) := hfloor _
      _ ≤ (p⁻¹)^(k + m) * u ((φ^[m]) (a k)) :=
        mul_le_mul_of_nonneg_left (hu.2.1 (hreach k m)) (pow_nonneg hβ _)
      _ = (p⁻¹)^k * ((p⁻¹)^m * u ((φ^[m]) (a k))) := by rw [pow_add, mul_assoc]
  have hdifference (k : ℕ) : u i - v i ≤ (p⁻¹)^k * (u (a k) - v (a k)) := by
    induction k with
    | zero => simp [a]
    | succ k ih =>
      rw [pow_succ, mul_assoc, hsucc]
      apply ih.trans
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hβ _)
      calc
        u (a k) - v (a k) = p⁻¹ * (p * (u (a k) - v (a k))) := by
          rw [← mul_assoc, inv_mul_cancel₀ hp0.ne', one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hamp _) hβ
  have hend : A + (u i - v i) ≤ A := by
    apply le_ciInf
    intro k
    have hlow : A ≤ (p⁻¹)^k * v (a k) := (htrace k).trans
      (mul_le_mul_of_nonneg_left ((hgh (a k)).trans (trace_le_origin hp0 hv hh _))
        (pow_nonneg hβ _))
    have hd := hdifference k
    rw [mul_sub] at hd
    change A + (u i - v i) ≤ (p⁻¹)^k * u (a k)
    linarith
  linarith

#print axioms trace_order_reflects

end PrefixClassification

