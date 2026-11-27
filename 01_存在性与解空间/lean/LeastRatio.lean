import P1Core
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

/-! Construction of the least fixed point and monotonicity of the logarithmic
ratio of any positive solution to the least one. -/

namespace PrefixClassification

open Finset Filter
open scoped BigOperators Topology

private noncomputable def expPrefix (u : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ range (m + 1), Real.exp (u j)

private theorem expPrefix_pos (u : ℕ → ℝ) (m : ℕ) : 0 < expPrefix u m := by
  exact range_sum_exp_pos u m

private theorem expPrefix_succ (u : ℕ → ℝ) (m : ℕ) :
    expPrefix u (m + 1) = expPrefix u m + Real.exp (u (m + 1)) := by
  exact sum_range_succ _ _

/-- Prefix averaging with positive weights preserves monotonicity of the ratio. -/
theorem logF_sub_monotone {φ : ℕ → ℕ} {p : ℝ} {u v : ℕ → ℝ}
    (hφ : Monotone φ) (hp : 0 < p) (hd : Monotone (fun i => u i - v i)) :
    Monotone (fun i => logF φ p u i - logF φ p v i) := by
  have hratio : Monotone (fun m => expPrefix u m / expPrefix v m) := by
    apply monotone_nat_of_le_succ
    intro m
    apply (div_le_div_iff₀ (expPrefix_pos v m) (expPrefix_pos v (m + 1))).2
    rw [expPrefix_succ u, expPrefix_succ v, mul_add, add_mul]
    apply add_le_add_left
    unfold expPrefix
    rw [Finset.sum_mul, Finset.mul_sum]
    apply sum_le_sum
    intro j hj
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hjm := hd (le_of_lt (mem_range.mp hj))
    dsimp at hjm
    linarith
  have hlog (i : ℕ) :
      logF φ p u i - logF φ p v i =
        p⁻¹ * Real.log (expPrefix u (φ i) / expPrefix v (φ i)) := by
    rw [Real.log_div (expPrefix_pos u _).ne' (expPrefix_pos v _).ne', mul_sub]
    rfl
  intro i j hij
  change logF φ p u i - logF φ p v i ≤ logF φ p u j - logF φ p v j
  rw [hlog, hlog]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log
    (div_pos (expPrefix_pos u _) (expPrefix_pos v _)) (hratio (hφ hij))) (inv_pos.mpr hp).le

/-- A finite prefix sum allows passage of a pointwise limit through the logarithmic operator. -/
theorem logF_tendsto {φ : ℕ → ℕ} {p : ℝ} {a : ℕ → ℕ → ℝ} {z : ℕ → ℝ}
    (ha : ∀ i, Tendsto (fun k => a k i) atTop (𝓝 (z i))) (i : ℕ) :
    Tendsto (fun k => logF φ p (a k) i) atTop (𝓝 (logF φ p z i)) := by
  have hsum : Tendsto (fun k => expPrefix (a k) (φ i)) atTop (𝓝 (expPrefix z (φ i))) := by
    unfold expPrefix
    apply tendsto_finset_sum
    intro j _
    exact Real.continuous_exp.continuousAt.tendsto.comp (ha j)
  exact tendsto_const_nhds.mul ((Real.continuousAt_log (expPrefix_pos z _).ne').tendsto.comp hsum)

/-- Iteration from zero produces a least logarithmic solution. For every other
solution the difference from this least solution is a nondecreasing sequence. -/
theorem least_log_solution_exists {φ : ℕ → ℕ} {p : ℝ}
    (hφ : Monotone φ) (hp : 0 < p) (hex : ∃ u, LogSolution φ p u) :
    ∃ star, LogSolution φ p star ∧
      ∀ u, LogSolution φ p u → (∀ i, star i ≤ u i) ∧ Monotone (fun i => u i - star i) := by
  classical
  let a : ℕ → ℕ → ℝ := Nat.rec (motive := fun _ => ℕ → ℝ) (fun _ => 0)
    (fun _ row => logF φ p row)
  have hstep (k : ℕ) : a (k + 1) = logF φ p (a k) := rfl
  have ha : Monotone a := by
    apply monotone_nat_of_le_succ
    intro k
    induction k with
    | zero => exact logF_nonneg hp (u := a 0) (fun _ => le_rfl)
    | succ k ih => exact logF_mono hp ih
  have hbound {u : ℕ → ℝ} (hu : LogSolution φ p u) (k : ℕ) : a k ≤ u := by
    induction k with
    | zero => exact hu.1
    | succ k ih => simpa only [hstep, hu.2.2] using (logF_mono (φ := φ) hp ih)
  have hbdd (i : ℕ) : BddAbove (Set.range (fun k => a k i)) := by
    obtain ⟨u, hu⟩ := hex
    refine ⟨u i, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hbound hu k i
  let star (i : ℕ) := ⨆ k, a k i
  have ht (i : ℕ) : Tendsto (fun k => a k i) atTop (𝓝 (star i)) :=
    tendsto_atTop_ciSup (fun _ _ hij => ha hij i) (hbdd i)
  have hfix : logF φ p star = star := by
    funext i
    apply tendsto_nhds_unique (logF_tendsto ht i)
    exact (ht i).comp (tendsto_add_atTop_nat 1)
  have hpos (i : ℕ) : 0 ≤ star i := le_ciSup (hbdd i) (0 : ℕ)
  refine ⟨star, ⟨hpos, ?_, hfix⟩, ?_⟩
  · simpa only [hfix] using logF_ordered hφ hp star
  · intro u hu
    have hdiff (k : ℕ) : Monotone (fun i => u i - a k i) := by
      induction k with
      | zero =>
        intro i j hij
        change u i - 0 ≤ u j - 0
        simpa only [sub_zero] using hu.2.1 hij
      | succ k ih => simpa only [hstep, hu.2.2] using logF_sub_monotone hφ hp ih
    refine ⟨fun i => ciSup_le (fun k => hbound hu k i), ?_⟩
    intro i j hij
    exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub (ht i))
      (tendsto_const_nhds.sub (ht j)) (fun k => hdiff k hij)

end PrefixClassification
