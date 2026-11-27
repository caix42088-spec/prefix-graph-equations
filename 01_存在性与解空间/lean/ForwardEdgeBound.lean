import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The forward scan on a finite prefix and its bound on discounted path scores. -/

namespace PrefixForward

open Finset
open scoped BigOperators

/-- One plus the distance from the destination to its parent's right endpoint. -/
def rank (m j : ℕ) : ℝ := ((m - j : ℕ) : ℝ) + 1

theorem rank_pos (m j : ℕ) : 0 < rank m j := by
  unfold rank
  positivity

/-- Distinct right endpoints that can reach the current scan position. -/
def endpoints (φ : ℕ → ℕ) (a n : ℕ) : Finset ℕ :=
  ((Ico a n).image φ).filter (fun m => n ≤ m)

/-- The largest previously seen weight on a plateau. The extra zero defines empty rows. -/
noncomputable def plateauWeight (φ : ℕ → ℕ) (p : ℝ) (y : ℕ → ℝ) (a n m : ℕ) : ℝ := by
  classical
  let values := ((Ico a n).filter (fun i => φ i = m)).image (fun i => y i ^ p)
  exact (insert 0 values).max' (insert_nonempty _ _)

/-- An explicit row of the forward recurrence with integer rank exponent `d`. -/
noncomputable def forwardRow (φ : ℕ → ℕ) (p : ℝ) (d : ℕ) (y : ℕ → ℝ) (a n : ℕ) : ℝ :=
  ∑ m ∈ endpoints φ a n, rank m n ^ d * plateauWeight φ p y a n m

theorem plateauWeight_nonneg (φ : ℕ → ℕ) (p : ℝ) (y : ℕ → ℝ) (a n m : ℕ) :
    0 ≤ plateauWeight φ p y a n m := by
  classical
  unfold plateauWeight
  exact le_max' _ 0 (mem_insert_self ..)

/-- Grouping equal endpoints preserves the lower bound supplied by each individual edge. -/
theorem edge_le_forwardRow {φ : ℕ → ℕ} {p : ℝ} {d : ℕ} {y : ℕ → ℝ} {a i n : ℕ}
    (hai : a ≤ i) (hin : i < n) (hn : n ≤ φ i) :
    rank (φ i) n ^ d * y i ^ p ≤ forwardRow φ p d y a n := by
  classical
  have hi : i ∈ Ico a n := mem_Ico.mpr ⟨hai, hin⟩
  have hm : φ i ∈ endpoints φ a n := mem_filter.mpr ⟨mem_image_of_mem _ hi, hn⟩
  have hweight : y i ^ p ≤ plateauWeight φ p y a n (φ i) := by
    unfold plateauWeight
    apply le_max'
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨hi, rfl⟩))
  apply (mul_le_mul_of_nonneg_left hweight (pow_nonneg (rank_pos _ _).le _)).trans
  apply single_le_sum (f := fun m => rank m n ^ d * plateauWeight φ p y a n m) _ hm
  intro m _
  exact mul_nonneg (pow_nonneg (rank_pos _ _).le _) (plateauWeight_nonneg ..)

/-- The edge at index `t` receives its first discount at power `t + 1`. -/
noncomputable def discountedScore (p : ℝ) (r : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ t ∈ range k, (p⁻¹) ^ (t + 1) * Real.log (r t)

/-- Telescoping the one-edge inequalities, retaining the terminal weight. -/
theorem discounted_log_lower {p : ℝ} (hp : 0 < p) (d : ℕ) (y r : ℕ → ℝ) (k : ℕ)
    (hy : ∀ t ≤ k, 0 < y t) (hr : ∀ t < k, 0 < r t)
    (hstep : ∀ t < k, r t ^ d * y t ^ p ≤ y (t + 1)) :
    Real.log (y 0) + (d : ℝ) * discountedScore p r k ≤ (p⁻¹) ^ k * Real.log (y k) := by
  induction k with
  | zero => simp [discountedScore]
  | succ k ih =>
    have hprev := ih (fun t ht => hy t (Nat.le.step ht)) (fun t ht => hr t (Nat.lt.step ht))
      (fun t ht => hstep t (Nat.lt.step ht))
    have hyk := hy k (Nat.le_succ k)
    have hrk := hr k (Nat.lt_succ_self k)
    have hlog := Real.log_le_log (mul_pos (pow_pos hrk d) (Real.rpow_pos_of_pos hyk p))
      (hstep k (Nat.lt_succ_self k))
    rw [Real.log_mul (pow_pos hrk d).ne' (Real.rpow_pos_of_pos hyk p).ne', Real.log_pow,
      Real.log_rpow hyk] at hlog
    have hdiscount : (p⁻¹) ^ (k + 1) * p = (p⁻¹) ^ k := by
      rw [pow_succ, mul_assoc, inv_mul_cancel₀ hp.ne', mul_one]
    calc
      Real.log (y 0) + (d : ℝ) * discountedScore p r (k + 1) =
          (Real.log (y 0) + (d : ℝ) * discountedScore p r k) +
            (p⁻¹) ^ (k + 1) * ((d : ℝ) * Real.log (r k)) := by
              simp only [discountedScore, sum_range_succ]
              ring
      _ ≤ (p⁻¹) ^ k * Real.log (y k) + (p⁻¹) ^ (k + 1) * ((d : ℝ) * Real.log (r k)) :=
        add_le_add_right hprev _
      _ = (p⁻¹) ^ (k + 1) * ((d : ℝ) * Real.log (r k) + p * Real.log (y k)) := by
        rw [← hdiscount]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (pow_nonneg (inv_pos.mpr hp).le _)

/-- If the scan is at most one at the end of a finite ascending path, its seed bounds the score. -/
theorem forward_scan_path_bound {φ : ℕ → ℕ} {p : ℝ} (hp : 0 < p) {d a N k : ℕ}
    {y : ℕ → ℝ} (hrow : ∀ n, a < n → n ≤ N → y n = forwardRow φ p d y a n)
    (v : ℕ → ℕ) (ha : v 0 = a) (hv : ∀ t ≤ k, a ≤ v t ∧ v t ≤ N)
    (hy : ∀ t ≤ k, 0 < y (v t)) (hstep : ∀ t < k, v t < v (t + 1) ∧ v (t + 1) ≤ φ (v t))
    (hend : y (v k) ≤ 1) :
    (d : ℝ) * discountedScore p (fun t => rank (φ (v t)) (v (t + 1))) k ≤ -Real.log (y a) := by
  let r := fun t => rank (φ (v t)) (v (t + 1))
  have hedge (t : ℕ) (ht : t < k) : r t ^ d * y (v t) ^ p ≤ y (v (t + 1)) := by
    have h := hstep t ht
    have hait := (hv t ht.le).1
    rw [hrow _ (hait.trans_lt h.1) (hv _ ht).2]
    exact edge_le_forwardRow hait h.1 h.2
  have h := discounted_log_lower hp d (fun t => y (v t)) r k hy
    (fun t _ => rank_pos _ _) hedge
  have hterminal : (p⁻¹) ^ k * Real.log (y (v k)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (inv_pos.mpr hp).le _)
      (Real.log_nonpos (hy k le_rfl).le hend)
  change Real.log (y (v 0)) + (d : ℝ) * discountedScore p r k ≤ _ at h
  rw [ha] at h
  change (d : ℝ) * discountedScore p r k ≤ -Real.log (y a)
  linarith

end PrefixForward
