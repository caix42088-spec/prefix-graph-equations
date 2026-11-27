import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace PrefixClassification

open Finset Filter Set
open scoped BigOperators Topology

noncomputable def logF (φ : ℕ → ℕ) (p : ℝ) (u : ℕ → ℝ) (i : ℕ) : ℝ :=
  p⁻¹ * Real.log (∑ j ∈ range (φ i + 1), Real.exp (u j))

def LogSolution (φ : ℕ → ℕ) (p : ℝ) (u : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ u n) ∧ Monotone u ∧ logF φ p u = u

def Scales (φ : ℕ → ℕ) (p : ℝ) (h : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ h n) ∧ Monotone h ∧ ∀ n, h (φ n) = p * h n

def OrbitTrace (φ : ℕ → ℕ) (p : ℝ) (u g : ℕ → ℝ) : Prop :=
  ∀ n, Tendsto (fun k : ℕ => p⁻¹ ^ k * u ((φ^[k]) n)) atTop (𝓝 (g n))

theorem exp_le_range_sum (u : ℕ → ℝ) {m j : ℕ} (hj : j ≤ m) :
    Real.exp (u j) ≤ ∑ a ∈ range (m + 1), Real.exp (u a) := by
  exact Finset.single_le_sum (fun k _ => (Real.exp_pos (u k)).le)
    (mem_range.mpr (Nat.lt_succ_of_le hj))

theorem range_sum_exp_pos (u : ℕ → ℝ) (m : ℕ) :
    0 < ∑ a ∈ range (m + 1), Real.exp (u a) :=
  (Real.exp_pos _).trans_le (exp_le_range_sum u (Nat.zero_le m))

theorem logF_mono {φ : ℕ → ℕ} {p : ℝ} (hp : 0 < p) : Monotone (logF φ p) := by
  intro u v huv i
  unfold logF
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hp.le)
  exact Real.log_le_log (range_sum_exp_pos u (φ i)) (sum_le_sum fun j _ =>
    Real.exp_le_exp.mpr (huv j))

theorem logF_ordered {φ : ℕ → ℕ} (hφ : Monotone φ) {p : ℝ} (hp : 0 < p)
    (u : ℕ → ℝ) : Monotone (logF φ p u) := by
  intro i j hij
  unfold logF
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hp.le)
  apply Real.log_le_log (range_sum_exp_pos u (φ i))
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ (hφ hij)))
    (fun a _ _ => (Real.exp_pos (u a)).le)

theorem logF_nonneg {φ : ℕ → ℕ} {p : ℝ} (hp : 0 < p) {u : ℕ → ℝ}
    (hu : ∀ n, 0 ≤ u n) : ∀ i, 0 ≤ logF φ p u i := by
  intro i
  unfold logF
  apply mul_nonneg (inv_nonneg.mpr hp.le)
  apply Real.log_nonneg
  exact (Real.one_le_exp (hu 0)).trans (exp_le_range_sum u (Nat.zero_le (φ i)))

theorem logF_edge_lower {φ : ℕ → ℕ} {p : ℝ} (hp : 0 < p) (u : ℕ → ℝ)
    {i j : ℕ} (hj : j ≤ φ i) : p⁻¹ * u j ≤ logF φ p u i := by
  unfold logF
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hp.le)
  simpa only [Real.log_exp] using
    Real.log_le_log (Real.exp_pos (u j)) (exp_le_range_sum u hj)

theorem scales_iterate {φ : ℕ → ℕ} {p : ℝ} (hp : 0 < p) {h : ℕ → ℝ}
    (hh : Scales φ p h) (n k : ℕ) : p⁻¹ ^ k * h ((φ^[k]) n) = h n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', hh.2.2, pow_succ, mul_assoc, inv_mul_cancel_left₀ hp.ne', ih]

theorem discounted_antitone {φ : ℕ → ℕ} {p : ℝ} (hp : 0 < p) {u : ℕ → ℝ}
    (hu : LogSolution φ p u) (n : ℕ) :
    Antitone (fun k : ℕ => p⁻¹ ^ k * u ((φ^[k]) n)) := by
  apply antitone_nat_of_succ_le
  intro k
  have he : p⁻¹ * u (φ ((φ^[k]) n)) ≤ u ((φ^[k]) n) := by
    simpa only [hu.2.2] using
      logF_edge_lower (φ := φ) hp u (i := (φ^[k]) n) (j := φ ((φ^[k]) n)) le_rfl
  simpa only [Function.iterate_succ_apply', pow_succ, mul_assoc] using
    mul_le_mul_of_nonneg_left he (pow_nonneg (inv_nonneg.mpr hp.le) k)

theorem trace_exists {φ : ℕ → ℕ} (hφ : Monotone φ) {p : ℝ} (hp : 1 < p)
    {u : ℕ → ℝ} (hu : LogSolution φ p u) :
    ∃ g, OrbitTrace φ p u g ∧ Scales φ p g ∧ g ≤ u := by
  let f (n k : ℕ) : ℝ := p⁻¹ ^ k * u ((φ^[k]) n)
  let g (n : ℕ) : ℝ := ⨅ k : ℕ, f n k
  have hp0 : 0 < p := zero_lt_one.trans hp
  have fn (n k : ℕ) : 0 ≤ f n k :=
    mul_nonneg (pow_nonneg (inv_nonneg.mpr hp0.le) k) (hu.1 _)
  have fb (n : ℕ) : BddBelow (Set.range (f n)) := by
    exact ⟨0, fun _ ⟨k, hk⟩ => hk ▸ fn n k⟩
  have ht (n : ℕ) : Tendsto (f n) atTop (𝓝 (g n)) :=
    tendsto_atTop_ciInf (discounted_antitone hp0 hu n) (fb n)
  refine ⟨g, ht, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro n
    change 0 ≤ ⨅ k : ℕ, f n k
    exact le_ciInf (fn n)
  · intro n m hnm
    refine le_of_tendsto_of_tendsto' (ht n) (ht m) fun k => ?_
    exact mul_le_mul_of_nonneg_left (hu.2.1 ((hφ.iterate k) hnm))
      (pow_nonneg (inv_nonneg.mpr hp0.le) k)
  · intro n
    have hs : Tendsto (fun k : ℕ => f n (k + 1)) atTop (𝓝 (g n)) :=
      (ht n).comp (tendsto_add_atTop_nat 1)
    have hs' : Tendsto (fun k : ℕ => p * f n (k + 1)) atTop (𝓝 (p * g n)) :=
      tendsto_const_nhds.mul hs
    have he : (fun k : ℕ => p * f n (k + 1)) = f (φ n) := by
      funext k
      dsimp [f]
      rw [pow_succ]
      field_simp [hp0.ne']
      ring
    rw [he] at hs'
    exact tendsto_nhds_unique (ht (φ n)) hs'
  · intro n
    have hle := ciInf_le (fb n) 0
    simpa [g, f] using hle

end PrefixClassification

#print axioms PrefixClassification.trace_exists

