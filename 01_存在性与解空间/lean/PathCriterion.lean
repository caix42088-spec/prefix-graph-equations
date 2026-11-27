import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A discounted finite-path criterion for real power-prefix equations.
The endpoint map only has to be monotone; self-loops are optional. -/

namespace PrefixPaths

open Finset Real Set
open scoped BigOperators

/-- The (one-based) rank of an index, counted from the right endpoint. -/
def rank (m j : ℕ) : ℝ := ((m - j : ℕ) : ℝ) + 1

private theorem rank_one_le (m j : ℕ) : 1 ≤ rank m j := by
  unfold rank
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

/-- A finite path is specified by its first k+1 vertices. -/
def Admissible (φ : ℕ → ℕ) (s : ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ t < k, s (t + 1) ≤ φ (s t)

/-- Closed finite sum, with discount 1/p on the first edge. -/
noncomputable def score (φ : ℕ → ℕ) (p : ℝ) (s : ℕ → ℕ) (k : ℕ) : ℝ :=
  ∑ t ∈ range k, p⁻¹ ^ (t + 1) * Real.log (rank (φ (s t)) (s (t + 1)))

/-- The set contains the scores of all finite legal paths from n. -/
def scores (φ : ℕ → ℕ) (p : ℝ) (n : ℕ) : Set ℝ :=
  {w | ∃ (k : ℕ) (s : ℕ → ℕ), s 0 = n ∧ Admissible φ s k ∧ score φ p s k = w}

def PathBounded (φ : ℕ → ℕ) (p : ℝ) : Prop :=
  ∀ n, BddAbove (scores φ p n)

def PowerSolution (φ : ℕ → ℕ) (p : ℝ) (x : ℕ → ℝ) : Prop :=
  (∀ i, 0 < x i) ∧ ∀ i, x i ^ p = ∑ j ∈ range (φ i + 1), x j

/-- Every jump satisfies a linear inequality for a logarithmic barrier. -/
def EdgeBarrier (φ : ℕ → ℕ) (p : ℝ) (u : ℕ → ℝ) : Prop :=
  (∀ i, 0 ≤ u i) ∧ ∀ i j, j ≤ φ i → Real.log (rank (φ i) j) + u j ≤ p * u i

private theorem score_head (φ : ℕ → ℕ) (p : ℝ) (s : ℕ → ℕ) (k : ℕ) :
    score φ p s (k + 1) =
      p⁻¹ * (Real.log (rank (φ (s 0)) (s 1)) +
        score φ p (fun t => s (t + 1)) k) := by
  unfold score
  rw [sum_range_succ', mul_add, mul_sum, add_comm]
  simp only [Nat.zero_add, pow_one]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

private theorem zero_mem_scores (φ : ℕ → ℕ) (p : ℝ) (n : ℕ) : 0 ∈ scores φ p n := by
  exact ⟨0, fun _ => n, rfl, by simp [Admissible], by simp [score]⟩

theorem bounded_of_edge {φ : ℕ → ℕ} {p : ℝ} (hp : 0 < p) {u : ℕ → ℝ}
    (hu : EdgeBarrier φ p u) : PathBounded φ p := by
  have aux (k : ℕ) (s : ℕ → ℕ) (had : Admissible φ s k) : score φ p s k ≤ u (s 0) := by
    induction k generalizing s with
    | zero => simpa [score] using hu.1 (s 0)
    | succ k ih =>
      have ht := ih (fun t => s (t + 1)) (fun t ht => had (t + 1) (by omega))
      have hfirst := hu.2 (s 0) (s 1) (had 0 (by omega))
      rw [score_head]
      rw [← div_eq_inv_mul, div_le_iff₀ hp]
      dsimp at ht
      linarith
  intro n
  refine ⟨u n, ?_⟩
  rintro w ⟨k, s, h0, hs, rfl⟩
  simpa only [h0] using aux k s hs

private def prepend (n : ℕ) (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => s k

/-- The supremum of path scores is a nonnegative barrier defined from φ alone. -/
theorem edge_of_bounded {φ : ℕ → ℕ} {p : ℝ} (hp : 0 < p) (hb : PathBounded φ p) :
    EdgeBarrier φ p (fun n => sSup (scores φ p n)) := by
  constructor
  · intro n
    exact le_csSup (hb n) (zero_mem_scores φ p n)
  · intro i j hj
    have bound : sSup (scores φ p j) ≤
        p * sSup (scores φ p i) - Real.log (rank (φ i) j) := by
      apply csSup_le ⟨0, zero_mem_scores φ p j⟩
      rintro w ⟨k, s, h0, hs, rfl⟩
      have hp' : Admissible φ (prepend i s) (k + 1) := by
        intro t ht
        cases t with
        | zero => simpa [prepend, h0] using hj
        | succ t => exact hs t (by omega)
      have hmem : score φ p (prepend i s) (k + 1) ∈ scores φ p i :=
        ⟨k + 1, prepend i s, rfl, hp', rfl⟩
      have hh := le_csSup (hb i) hmem
      rw [score_head] at hh
      change p⁻¹ * (Real.log (rank (φ i) (s 0)) + score φ p s k) ≤ _ at hh
      rw [h0, ← div_eq_inv_mul, div_le_iff₀ hp] at hh
      linarith
    linarith

private theorem lower_rank {a : ℕ → ℝ} (ha : Monotone a) (hpos : ∀ k, 0 ≤ a k)
    {m j : ℕ} (hj : j ≤ m) : rank m j * a j ≤ ∑ k ∈ range (m + 1), a k := by
  have hcard : (Finset.Icc j m).card = m - j + 1 := by rw [Nat.card_Icc]; omega
  have hsub : Finset.Icc j m ⊆ range (m + 1) := by
    intro k hk
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hk).2)
  calc
    rank m j * a j = ∑ _k ∈ Finset.Icc j m, a j := by
      rw [sum_const, hcard, nsmul_eq_mul]
      simp [rank]
    _ ≤ ∑ k ∈ Finset.Icc j m, a k := sum_le_sum fun k hk => ha (mem_Icc.mp hk).1
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hpos k)

theorem bounded_of_solution {φ : ℕ → ℕ} (hφ : Monotone φ) {p : ℝ}
    (hp : 1 < p) {x : ℕ → ℝ} (hx : PowerSolution φ p x) : PathBounded φ p := by
  have hp0 : 0 < p := by linarith
  have hm : Monotone x := by
    intro i j hij
    apply (Real.rpow_le_rpow_iff (hx.1 i).le (hx.1 j).le hp0).mp
    rw [hx.2 i, hx.2 j]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ (hφ hij)))
      (fun k _ _ => (hx.1 k).le)
  have h0 : 1 ≤ x 0 := by
    have hself : x 0 ≤ x 0 ^ p := by
      rw [hx.2 0]
      exact single_le_sum (f := x) (fun k _ => (hx.1 k).le) (by simp)
    by_contra! h
    exact (not_lt_of_ge hself) (Real.rpow_lt_self_of_lt_one (hx.1 _) h hp)
  apply bounded_of_edge hp0 (u := fun i => Real.log (x i))
  constructor
  · exact fun i => Real.log_nonneg (h0.trans (hm (Nat.zero_le i)))
  · intro i j hj
    have hr := zero_lt_one.trans_le (rank_one_le (φ i) j)
    have hprod := (lower_rank hm (fun k => (hx.1 k).le) hj).trans_eq (hx.2 i).symm
    have hh := Real.log_le_log (mul_pos hr (hx.1 j)) hprod
    rwa [Real.log_mul hr.ne' (hx.1 j).ne', Real.log_rpow (hx.1 i)] at hh

/-- The shifted reciprocal squares have total mass at most two, by telescoping. -/
private theorem square_sum (N : ℕ) :
    ∑ k ∈ range N, 1 / ((k : ℝ) + 1) ^ 2 ≤ 2 - 2 / ((N : ℝ) + 1) := by
  induction N with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have hf : 1 / ((n : ℝ) + 1) ^ 2 ≤ 2 / ((n : ℝ) + 1) - 2 / ((n : ℝ) + 1 + 1) := by
      have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < (n : ℝ) + 1 + 1 := by positivity
      calc
        1 / ((n : ℝ) + 1) ^ 2 ≤ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 1 + 1)) := by
          apply (div_le_div_iff₀ (sq_pos_of_pos h1) (mul_pos h1 h2)).mpr
          nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n : ℝ)]
        _ = _ := by field_simp [h1.ne', h2.ne']; ring
    linarith

private theorem rank_sum (m : ℕ) : ∑ j ∈ range (m + 1), 1 / rank m j ^ 2 ≤ 2 := by
  have hr := sum_range_reflect (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) (m + 1)
  have hh := square_sum (m + 1)
  have hn : (0 : ℝ) ≤ 2 / (((m + 1 : ℕ) : ℝ) + 1) := by positivity
  simpa only [Nat.add_sub_cancel, rank] using
    (hr.le.trans (hh.trans (sub_le_self _ hn)))

def Supersolution (φ : ℕ → ℕ) (p : ℝ) (x : ℕ → ℝ) : Prop :=
  (∀ i, 1 ≤ x i) ∧ ∀ i, ∑ j ∈ range (φ i + 1), x j ≤ x i ^ p

/-- Exponentiating twice the log-barrier, with a fixed normalization, controls each prefix. -/
theorem supersolution_of_edge {φ : ℕ → ℕ} {p : ℝ} (hp : 1 < p) {u : ℕ → ℝ}
    (hu : EdgeBarrier φ p u) : ∃ x, Supersolution φ p x := by
  let c := Real.log 2 / (p - 1)
  have hc : 0 ≤ c := div_nonneg (Real.log_nonneg (by norm_num)) (by linarith)
  have hnorm : (p - 1) * c = Real.log 2 := by
    dsimp [c]
    field_simp [(sub_pos.mpr hp).ne']
  let x := fun i => Real.exp (2 * u i + c)
  refine ⟨x, fun i => Real.one_le_exp (by linarith [hu.1 i]), ?_⟩
  intro i
  let z := Real.exp (2 * (p * u i) + c)
  have hrow (j : ℕ) (hj : j ∈ range (φ i + 1)) :
      x j ≤ z * (1 / rank (φ i) j ^ 2) := by
    have he := hu.2 i j (Nat.le_of_lt_succ (mem_range.mp hj))
    have hr := zero_lt_one.trans_le (rank_one_le (φ i) j)
    have h := Real.exp_le_exp.mpr (show
      (2 * u j + c) + (Real.log (rank (φ i) j) + Real.log (rank (φ i) j))
          ≤ 2 * (p * u i) + c by linarith)
    have hr2 : Real.exp (Real.log (rank (φ i) j) + Real.log (rank (φ i) j)) =
        rank (φ i) j ^ 2 := by rw [Real.exp_add, Real.exp_log hr, sq]
    rw [Real.exp_add _ (Real.log _ + Real.log _), hr2] at h
    rw [← div_eq_mul_one_div, le_div_iff₀ (sq_pos_of_pos hr)]
    exact h
  have hscale : z * 2 = x i ^ p := by
    dsimp [z, x]
    calc
      _ = Real.exp (2 * (p * u i) + c) * Real.exp (Real.log 2) := by
        rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      _ = _ := by
        rw [← Real.exp_add, ← Real.exp_mul]
        congr 1
        linarith
  calc
    ∑ j ∈ range (φ i + 1), x j ≤ ∑ j ∈ range (φ i + 1), z * (1 / rank (φ i) j ^ 2) :=
      sum_le_sum hrow
    _ = z * ∑ j ∈ range (φ i + 1), 1 / rank (φ i) j ^ 2 := (mul_sum ..).symm
    _ ≤ z * 2 := mul_le_mul_of_nonneg_left (rank_sum _) (Real.exp_pos _).le
    _ = x i ^ p := hscale

/-- A least fixed point above one exists whenever a positive upper barrier above one exists. -/
theorem solution_of_supersolution {φ : ℕ → ℕ} {p : ℝ} (hp : 0 < p)
    (hex : ∃ x, Supersolution φ p x) : ∃ x, PowerSolution φ p x := by
  classical
  let A (i : ℕ) : Set ℝ := {t | ∃ x, Supersolution φ p x ∧ x i = t}
  let u (i : ℕ) := sInf (A i)
  have hne (i) : (A i).Nonempty := by
    obtain ⟨x, hx⟩ := hex
    exact ⟨x i, x, hx, rfl⟩
  have hlo (i) : (1 : ℝ) ∈ lowerBounds (A i) := by
    rintro t ⟨x, hx, rfl⟩
    exact hx.1 i
  have hu (i) : 1 ≤ u i := le_csInf (hne i) (hlo i)
  have hmin (x) (hx : Supersolution φ p x) (i) : u i ≤ x i :=
    csInf_le ⟨1, hlo i⟩ ⟨x, hx, rfl⟩
  let b (i : ℕ) := ∑ j ∈ range (φ i + 1), u j
  have hb (i) : 1 ≤ b i := (hu 0).trans
      (single_le_sum (f := u) (fun j _ => zero_le_one.trans (hu j)) (by simp))
  let v (i : ℕ) := b i ^ p⁻¹
  have hv (i) : 1 ≤ v i := Real.one_le_rpow (hb i) (inv_pos.mpr hp).le
  have hpow (i) : v i ^ p = b i := Real.rpow_inv_rpow (zero_le_one.trans (hb i)) hp.ne'
  have hvu (i) : v i ≤ u i := by
    apply le_csInf (hne i)
    rintro t ⟨x, hx, rfl⟩
    apply (Real.rpow_le_rpow_iff (zero_le_one.trans (hv i)) (zero_le_one.trans (hx.1 i)) hp).mp
    rw [hpow]
    exact (sum_le_sum fun j _ => hmin x hx j).trans (hx.2 i)
  have hvS : Supersolution φ p v := ⟨hv, fun i => by
    rw [hpow]
    exact sum_le_sum fun j _ => hvu j⟩
  refine ⟨u, fun i => zero_lt_one.trans_le (hu i), ?_⟩
  intro i
  exact (congrArg (fun y : ℝ => y ^ p) (le_antisymm (hmin v hvS i) (hvu i))).trans (hpow i)

/-- Exact φ-only finite-path criterion, for any real p > 1 and monotone endpoint map. -/
theorem solution_iff_paths {φ : ℕ → ℕ} (hφ : Monotone φ) {p : ℝ} (hp : 1 < p) :
    (∃ x : ℕ → ℝ, PowerSolution φ p x) ↔ PathBounded φ p := by
  constructor
  · rintro ⟨x, hx⟩
    exact bounded_of_solution hφ hp hx
  · intro hb
    have hp0 : 0 < p := by linarith
    exact solution_of_supersolution hp0 (supersolution_of_edge hp (edge_of_bounded hp0 hb))

end PrefixPaths

#print axioms PrefixPaths.solution_iff_paths

