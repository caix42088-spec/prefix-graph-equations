import PathCriterion
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! The pointwise least positive solution and its quantitative finite-path bounds. -/

namespace PrefixPaths

open Finset Real Set
open scoped BigOperators

open private score_head zero_mem_scores lower_rank rank_one_le from PathCriterion

/-- Supremum of all discounted finite path scores from the given vertex. -/
noncomputable def pathValue (φ : ℕ → ℕ) (p : ℝ) (i : ℕ) : ℝ := sSup (scores φ p i)

/-- Coordinate infimum of all supersolutions above one. Its fixed-point property
requires that the family of supersolutions be nonempty. -/
noncomputable def leastSolution (φ : ℕ → ℕ) (p : ℝ) (i : ℕ) : ℝ :=
  sInf {t : ℝ | ∃ x : ℕ → ℝ, Supersolution φ p x ∧ x i = t}

theorem leastSolution_le_supersolution {φ : ℕ → ℕ} {p : ℝ} {x : ℕ → ℝ}
    (hx : Supersolution φ p x) (i : ℕ) : leastSolution φ p i ≤ x i := by
  unfold leastSolution
  apply csInf_le
  · refine ⟨1, ?_⟩
    rintro t ⟨y, hy, rfl⟩
    exact hy.1 i
  · exact ⟨x, hx, rfl⟩

theorem leastSolution_is_solution {φ : ℕ → ℕ} {p : ℝ} (hp : 0 < p)
    (hex : ∃ x, Supersolution φ p x) : PowerSolution φ p (leastSolution φ p) := by
  classical
  let A (i : ℕ) : Set ℝ := {t | ∃ x, Supersolution φ p x ∧ x i = t}
  let u := leastSolution φ p
  have hne (i) : (A i).Nonempty := by
    obtain ⟨x, hx⟩ := hex
    exact ⟨x i, x, hx, rfl⟩
  have hu (i) : 1 ≤ u i := by
    apply le_csInf (hne i)
    rintro t ⟨x, hx, rfl⟩
    exact hx.1 i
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
    exact (sum_le_sum fun j _ => leastSolution_le_supersolution hx j).trans (hx.2 i)
  have hvS : Supersolution φ p v := ⟨hv, fun i => by
    rw [hpow]
    exact sum_le_sum fun j _ => hvu j⟩
  refine ⟨fun i => zero_lt_one.trans_le (hu i), ?_⟩
  intro i
  exact (congrArg (fun y : ℝ => y ^ p)
    (le_antisymm (leastSolution_le_supersolution hvS i) (hvu i))).trans (hpow i)

/-- Every solution to a monotone prefix equation is nondecreasing. -/
theorem powerSolution_monotone {φ : ℕ → ℕ} (hφ : Monotone φ) {p : ℝ}
    (hp : 0 < p) {x : ℕ → ℝ} (hx : PowerSolution φ p x) : Monotone x := by
  intro i j hij
  apply (Real.rpow_le_rpow_iff (hx.1 i).le (hx.1 j).le hp).mp
  rw [hx.2 i, hx.2 j]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ (hφ hij)))
    (fun k _ _ => (hx.1 k).le)

theorem powerSolution_one_le {φ : ℕ → ℕ} (hφ : Monotone φ) {p : ℝ}
    (hp : 1 < p) {x : ℕ → ℝ} (hx : PowerSolution φ p x) (i : ℕ) : 1 ≤ x i := by
  have hself : x 0 ≤ x 0 ^ p := by
    rw [hx.2 0]
    exact single_le_sum (f := x) (fun k _ => (hx.1 k).le) (by simp)
  have h0 : 1 ≤ x 0 := by
    by_contra! h
    exact (not_lt_of_ge hself) (Real.rpow_lt_self_of_lt_one (hx.1 _) h hp)
  exact h0.trans (powerSolution_monotone hφ (zero_lt_one.trans hp) hx (Nat.zero_le i))

theorem leastSolution_le_solution {φ : ℕ → ℕ} (hφ : Monotone φ) {p : ℝ}
    (hp : 1 < p) {x : ℕ → ℝ} (hx : PowerSolution φ p x) (i : ℕ) :
    leastSolution φ p i ≤ x i :=
  leastSolution_le_supersolution ⟨powerSolution_one_le hφ hp hx, fun j => (hx.2 j).ge⟩ i

/-- A log-barrier controls the supremum itself whenever its paths are bounded. -/
theorem pathValue_le_of_edge {φ : ℕ → ℕ} {p : ℝ} (hp : 0 < p) {u : ℕ → ℝ}
    (hu : EdgeBarrier φ p u) (n : ℕ) : pathValue φ p n ≤ u n := by
  have hscore (k : ℕ) (s : ℕ → ℕ) (had : Admissible φ s k) : score φ p s k ≤ u (s 0) := by
    induction k generalizing s with
    | zero => simpa [score] using hu.1 (s 0)
    | succ k ih =>
      have ht := ih (fun t => s (t + 1)) (fun t ht => had (t + 1) (by omega))
      have hfirst := hu.2 (s 0) (s 1) (had 0 (by omega))
      rw [score_head, ← div_eq_inv_mul, div_le_iff₀ hp]
      dsimp at ht
      linarith
  apply csSup_le ⟨0, zero_mem_scores φ p n⟩
  rintro w ⟨k, s, h0, hs, rfl⟩
  simpa only [h0] using hscore k s hs

theorem pathValue_le_log_solution {φ : ℕ → ℕ} (hφ : Monotone φ) {p : ℝ}
    (hp : 1 < p) {x : ℕ → ℝ} (hx : PowerSolution φ p x) (i : ℕ) :
    pathValue φ p i ≤ Real.log (x i) := by
  apply pathValue_le_of_edge (zero_lt_one.trans hp) (u := fun j => Real.log (x j)) _ i
  constructor
  · exact fun j => Real.log_nonneg (powerSolution_one_le hφ hp hx j)
  · intro j k hk
    have hr := zero_lt_one.trans_le (rank_one_le (φ j) k)
    have hprod := (lower_rank (powerSolution_monotone hφ (zero_lt_one.trans hp) hx)
      (fun t => (hx.1 t).le) hk).trans_eq (hx.2 j).symm
    have h := Real.log_le_log (mul_pos hr (hx.1 k)) hprod
    rwa [Real.log_mul hr.ne' (hx.1 k).ne', Real.log_rpow (hx.1 j)] at h

/-- On q > 1 this is the classical real zeta series, indexed starting at one. -/
noncomputable def prefixZeta (q : ℝ) : ℝ := ∑' k : ℕ, ((k : ℝ) + 1) ^ (-q)

theorem prefixZeta_summable {q : ℝ} (hq : 1 < q) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-q)) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff (f := fun k : ℕ => (k : ℝ) ^ (-q)) 1).2
      (Real.summable_nat_rpow.mpr (by linarith))

theorem one_le_prefixZeta {q : ℝ} (hq : 1 < q) : 1 ≤ prefixZeta q := by
  have h := (prefixZeta_summable hq).le_tsum 0 (fun k _ => Real.rpow_nonneg (by positivity) _)
  simpa [prefixZeta] using h

private theorem rank_moment_le {q : ℝ} (hq : 1 < q) (m : ℕ) :
    ∑ j ∈ range (m + 1), (rank m j) ^ (-q) ≤ prefixZeta q := by
  have href := sum_range_reflect (fun k : ℕ => ((k : ℝ) + 1) ^ (-q)) (m + 1)
  have hsum := (prefixZeta_summable hq).sum_le_tsum (range (m + 1))
    (fun k _ => Real.rpow_nonneg (by positivity) _)
  simpa only [Nat.add_sub_cancel, rank, prefixZeta] using href.le.trans hsum

/-- Exponential supersolution with the exact q-moment normalizer. -/
theorem zeta_supersolution {φ : ℕ → ℕ} {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    {u : ℕ → ℝ} (hu : EdgeBarrier φ p u) :
    Supersolution φ p (fun i => Real.exp (q * u i + Real.log (prefixZeta q) / (p - 1))) := by
  let c := Real.log (prefixZeta q) / (p - 1)
  have hz : 0 < prefixZeta q := zero_lt_one.trans_le (one_le_prefixZeta hq)
  have hc : 0 ≤ c := div_nonneg (Real.log_nonneg (one_le_prefixZeta hq)) (sub_pos.mpr hp).le
  have hnorm : (p - 1) * c = Real.log (prefixZeta q) := by
    dsimp [c]
    field_simp [(sub_pos.mpr hp).ne']
  change Supersolution φ p (fun i => Real.exp (q * u i + c))
  refine ⟨fun i => Real.one_le_exp (add_nonneg (mul_nonneg (zero_lt_one.trans hq).le (hu.1 i)) hc), ?_⟩
  intro i
  let z := Real.exp (q * (p * u i) + c)
  have hrow (j : ℕ) (hj : j ∈ range (φ i + 1)) :
      Real.exp (q * u j + c) ≤ z * rank (φ i) j ^ (-q) := by
    have he := hu.2 i j (Nat.le_of_lt_succ (mem_range.mp hj))
    have hr := zero_lt_one.trans_le (rank_one_le (φ i) j)
    dsimp [z]
    rw [Real.rpow_def_of_pos hr, ← Real.exp_add, Real.exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_left he (zero_lt_one.trans hq).le]
  have hscale : z * prefixZeta q = Real.exp (q * u i + c) ^ p := by
    dsimp [z]
    conv_lhs => rhs; rw [← Real.exp_log hz]
    rw [← Real.exp_add, ← Real.exp_mul]
    congr 1
    nlinarith only [hnorm]
  calc
    ∑ j ∈ range (φ i + 1), Real.exp (q * u j + c)
        ≤ ∑ j ∈ range (φ i + 1), z * rank (φ i) j ^ (-q) := sum_le_sum hrow
    _ = z * ∑ j ∈ range (φ i + 1), rank (φ i) j ^ (-q) := (mul_sum ..).symm
    _ ≤ z * prefixZeta q := mul_le_mul_of_nonneg_left (rank_moment_le hq _) (Real.exp_pos _).le
    _ = _ := hscale

/-- A single least positive solution works simultaneously in every real q > 1 bound. -/
theorem leastSolution_quantitative {φ : ℕ → ℕ} (hφ : Monotone φ) {p : ℝ} (hp : 1 < p)
    (hb : PathBounded φ p) :
    PowerSolution φ p (leastSolution φ p) ∧
      (∀ x : ℕ → ℝ, PowerSolution φ p x → ∀ i, leastSolution φ p i ≤ x i) ∧
      ∀ q : ℝ, 1 < q → ∀ i, pathValue φ p i ≤ Real.log (leastSolution φ p i) ∧
        Real.log (leastSolution φ p i) ≤ q * pathValue φ p i + Real.log (prefixZeta q) / (p - 1) := by
  have hV : EdgeBarrier φ p (pathValue φ p) := edge_of_bounded (zero_lt_one.trans hp) hb
  have hx := leastSolution_is_solution (zero_lt_one.trans hp) (supersolution_of_edge hp hV)
  refine ⟨hx, fun _ hy => leastSolution_le_solution hφ hp hy, ?_⟩
  intro q hq i
  refine ⟨pathValue_le_log_solution hφ hp hx i, ?_⟩
  have h := Real.log_le_log (hx.1 i) (leastSolution_le_supersolution (zeta_supersolution hp hq hV) i)
  simpa only [Real.log_exp] using h

/-- Integral comparison for the zeta series on the half-line q > 1. -/
theorem prefixZeta_le_one_add {q : ℝ} (hq : 1 < q) :
    prefixZeta q ≤ 1 + 1 / (q - 1) := by
  have htail (m : ℕ) : (∑ k ∈ range m, (1 + ((k + 1 : ℕ) : ℝ)) ^ (-q)) ≤ 1 / (q - 1) := by
    have hm : (1 : ℝ) ≤ 1 + (m : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have hanti : AntitoneOn (fun x : ℝ => x ^ (-q)) (Set.Icc 1 (1 + (m : ℝ))) :=
      fun x hx _ _ hxy => Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx.1) hxy (by linarith)
    have hnz : (0 : ℝ) ∉ Set.uIcc 1 (1 + (m : ℝ)) := by
      rw [Set.uIcc_of_le hm]
      intro h
      exact (not_le_of_gt zero_lt_one) h.1
    have hint := hanti.sum_le_integral
    rw [integral_rpow (Or.inr ⟨by linarith, hnz⟩), Real.one_rpow] at hint
    have hnonneg : 0 ≤ (1 + (m : ℝ)) ^ (-q + 1) := Real.rpow_nonneg (by positivity) _
    refine hint.trans ?_
    calc
      ((1 + (m : ℝ)) ^ (-q + 1) - 1) / (-q + 1)
          = (1 - (1 + (m : ℝ)) ^ (-q + 1)) / (q - 1) := by
              rw [show -q + 1 = -(q - 1) by ring, div_neg, ← neg_div]
              congr 1
              ring
      _ ≤ 1 / (q - 1) := div_le_div_of_nonneg_right (sub_le_self _ hnonneg) (sub_pos.mpr hq).le
  apply le_of_tendsto (prefixZeta_summable hq).hasSum.tendsto_sum_nat
  apply Filter.Eventually.of_forall
  intro n
  cases n with
  | zero =>
    simp only [range_zero, sum_empty]
    exact add_nonneg zero_le_one (div_nonneg zero_le_one (sub_pos.mpr hq).le)
  | succ m =>
    rw [sum_range_succ']
    have hh := htail m
    simp only [Nat.cast_succ, Nat.cast_zero, zero_add, Real.one_rpow] at hh ⊢
    simp_rw [show ∀ x : ℝ, 1 + (x + 1) = x + 1 + 1 from fun x => by ring] at hh
    linarith

/-- Explicit optimized error estimate. The positive-V branch uses q = 1 + b / V. -/
theorem leastSolution_log_error {φ : ℕ → ℕ} (hφ : Monotone φ) {p : ℝ} (hp : 1 < p)
    (hb : PathBounded φ p) (n : ℕ) :
    let b : ℝ := 1 / (p - 1)
    0 ≤ Real.log (leastSolution φ p n) - pathValue φ p n ∧
      Real.log (leastSolution φ p n) - pathValue φ p n ≤
        b * (1 + Real.log (1 + pathValue φ p n / b)) := by
  let b : ℝ := 1 / (p - 1)
  let v := pathValue φ p n
  have hbpos : 0 < b := div_pos zero_lt_one (sub_pos.mpr hp)
  have hvnonneg : 0 ≤ v := (edge_of_bounded (zero_lt_one.trans hp) hb).1 n
  have hboth := (leastSolution_quantitative hφ hp hb).2.2
  have hbound (q : ℝ) (hq : 1 < q) :
      Real.log (leastSolution φ p n) - v ≤ (q - 1) * v + b * Real.log (1 + 1 / (q - 1)) := by
    have hz := Real.log_le_log (zero_lt_one.trans_le (one_le_prefixZeta hq)) (prefixZeta_le_one_add hq)
    have hs := (hboth q hq n).2
    calc
      _ ≤ (q - 1) * v + b * Real.log (prefixZeta q) := by
        dsimp [v, b]
        rw [div_eq_mul_inv] at hs
        rw [one_div]
        linarith only [hs]
      _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left hz hbpos.le) _
  change 0 ≤ Real.log (leastSolution φ p n) - v ∧ Real.log (leastSolution φ p n) - v ≤
      b * (1 + Real.log (1 + v / b))
  refine ⟨sub_nonneg.mpr ((hboth 2 (by norm_num) n).1), ?_⟩
  rcases eq_or_lt_of_le hvnonneg with hv0 | hv
  · have hh := hbound 2 (by norm_num)
    have hlog2 : Real.log 2 ≤ 1 := by
      convert Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) using 1
      norm_num
    rw [← hv0] at hh ⊢
    norm_num at hh ⊢
    exact hh.trans ((mul_le_mul_of_nonneg_left hlog2 hbpos.le).trans_eq (mul_one b))
  · have hh := hbound (1 + b / v) (lt_add_of_pos_right _ (div_pos hbpos hv))
    rw [add_sub_cancel_left, div_mul_cancel₀ _ hv.ne', one_div, inv_div] at hh
    linarith only [hh]

end PrefixPaths

#print axioms PrefixPaths.leastSolution_is_solution
#print axioms PrefixPaths.leastSolution_le_solution
#print axioms PrefixPaths.pathValue_le_log_solution
#print axioms PrefixPaths.leastSolution_quantitative
#print axioms PrefixPaths.leastSolution_log_error

