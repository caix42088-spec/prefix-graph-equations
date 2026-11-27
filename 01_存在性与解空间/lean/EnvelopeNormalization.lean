import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact normalization of the finite frontier envelopes for a real power. -/

namespace PrefixEnvelope

open Finset
open scoped BigOperators

/-- Layer zero is the chosen root. Later layers are left-open and right-closed. -/
def layer (g : ℕ → ℕ) : ℕ → Finset ℕ
  | 0 => {g 0}
  | k + 1 => Ioc (g k) (g (k + 1))

def first (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => g 0
  | k + 1 => g k + 1

theorem first_mem {g : ℕ → ℕ} (hg : StrictMono g) (k : ℕ) :
    first g k ∈ layer g k := by
  cases k with
  | zero => simp [first, layer]
  | succ k =>
    exact mem_Ioc.mpr ⟨Nat.lt_succ_self _, hg (Nat.lt_succ_self k)⟩

theorem end_mem {g : ℕ → ℕ} (hg : StrictMono g) (k : ℕ) : g k ∈ layer g k := by
  cases k with
  | zero => simp [layer]
  | succ k => exact mem_Ioc.mpr ⟨hg (Nat.lt_succ_self k), le_rfl⟩

theorem first_le {g : ℕ → ℕ} {k j : ℕ} (hj : j ∈ layer g k) : first g k ≤ j := by
  cases k with
  | zero => simpa [layer, first] using (Finset.mem_singleton.mp hj).ge
  | succ k => exact (mem_Ioc.mp hj).1

/-- Clipping the rank at zero encodes an inadmissible edge. -/
def rank (φ : ℕ → ℕ) (i j : ℕ) : ℝ := (φ i + 1 - j : ℕ)

theorem rank_nonneg (φ : ℕ → ℕ) (i j : ℕ) : 0 ≤ rank φ i j :=
  Nat.cast_nonneg _

theorem rank_pos_iff (φ : ℕ → ℕ) (i j : ℕ) : 0 < rank φ i j ↔ j ≤ φ i := by
  simp only [rank, Nat.cast_pos, Nat.sub_pos_iff_lt, Nat.lt_succ_iff]

/-- One forward update. Only the finite preceding layer is queried. -/
noncomputable def envelope (φ g : ℕ → ℕ) (hg : StrictMono g) (p : ℝ) (k : ℕ)
    (f : ℕ → ℝ) (j : ℕ) : ℝ :=
  (layer g k).sup' ⟨_, first_mem hg k⟩ (fun i => (f i) ^ p * rank φ i j)

theorem envelope_nonneg {φ g : ℕ → ℕ} (hg : StrictMono g) (p : ℝ) (k : ℕ)
    {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (j : ℕ) : 0 ≤ envelope φ g hg p k f j :=
  (mul_nonneg (Real.rpow_nonneg (hf (first g k)) p) (rank_nonneg _ _ _)).trans
    (Finset.le_sup' (fun i => (f i) ^ p * rank φ i j) (first_mem hg k))

theorem envelope_antitone {φ g : ℕ → ℕ} (hg : StrictMono g) (p : ℝ) (k : ℕ)
    {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) : Antitone (envelope φ g hg p k f) := by
  intro j l hjl
  apply Finset.sup'_le
  intro i hi
  apply (le_trans _ (Finset.le_sup' (fun v => (f v) ^ p * rank φ v j) hi))
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (hf i) p)
  unfold rank
  exact_mod_cast Nat.sub_le_sub_left hjl (φ i + 1)

theorem envelope_scale {φ g : ℕ → ℕ} (hg : StrictMono g) (p : ℝ) (k : ℕ)
    {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) {a : ℝ} (ha : 0 ≤ a) (j : ℕ) :
    envelope φ g hg p k (fun i => a * f i) j = a ^ p * envelope φ g hg p k f j := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro i hi
    rw [Real.mul_rpow ha (hf i), mul_assoc]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun v => (f v) ^ p * rank φ v j) hi)
      (Real.rpow_nonneg ha p)
  · obtain ⟨i, hi, hmax⟩ := (layer g k).exists_mem_eq_sup' ⟨_, first_mem hg k⟩
      (fun v => (f v) ^ p * rank φ v j)
    change a ^ p * ((layer g k).sup' _ _) ≤ _
    rw [hmax, ← mul_assoc, ← Real.mul_rpow ha (hf i)]
    exact Finset.le_sup' (fun v => (a * f v) ^ p * rank φ v j) hi

/-- The forward value without dividing by a running scale. -/
noncomputable def raw (φ g : ℕ → ℕ) (hg : StrictMono g) (p : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 1
  | k + 1 => envelope φ g hg p k (raw φ g hg p k)

/-- Normalized values, starting with one at the root. -/
noncomputable def shape (φ g : ℕ → ℕ) (hg : StrictMono g) (p : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 1
  | k + 1 =>
    let w := envelope φ g hg p k (shape φ g hg p k)
    fun j => w j / max 1 (w (first g (k + 1)))

/-- Coefficient for the transition from layer k to layer k+1. -/
noncomputable def coeff (φ g : ℕ → ℕ) (hg : StrictMono g) (p : ℝ) (k : ℕ) : ℝ :=
  max 1 (envelope φ g hg p k (shape φ g hg p k) (first g (k + 1)))

/-- Cumulative multiplicative scale. -/
noncomputable def accumulated (φ g : ℕ → ℕ) (hg : StrictMono g) (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (accumulated φ g hg p k) ^ p * coeff φ g hg p k

variable {φ g : ℕ → ℕ} (hg : StrictMono g) (p : ℝ)

theorem coeff_one_le (k : ℕ) : 1 ≤ coeff φ g hg p k := le_max_left _ _

theorem coeff_pos (k : ℕ) : 0 < coeff φ g hg p k :=
  zero_lt_one.trans_le (coeff_one_le hg p k)

theorem shape_nonneg (k j : ℕ) : 0 ≤ shape φ g hg p k j := by
  induction k generalizing j with
  | zero => exact zero_le_one
  | succ k ih =>
    exact div_nonneg (envelope_nonneg hg p k ih j) (coeff_pos hg p k).le

theorem raw_nonneg (k j : ℕ) : 0 ≤ raw φ g hg p k j := by
  induction k generalizing j with
  | zero => exact zero_le_one
  | succ k ih => exact envelope_nonneg hg p k ih j

theorem shape_le_one {k j : ℕ} (hj : j ∈ layer g k) : shape φ g hg p k j ≤ 1 := by
  cases k with
  | zero => rfl
  | succ k =>
    apply (div_le_one (coeff_pos (φ := φ) hg p k)).mpr
    exact (envelope_antitone hg p k (shape_nonneg hg p k) (first_le hj)).trans
      (le_max_right _ _)

theorem accumulated_pos (k : ℕ) : 0 < accumulated φ g hg p k := by
  induction k with
  | zero => exact zero_lt_one
  | succ k ih => exact mul_pos (Real.rpow_pos_of_pos ih p) (coeff_pos hg p k)

/-- The normalization preserves the forward value at each individual vertex. -/
theorem raw_eq_accumulated_mul_shape (k j : ℕ) :
    raw φ g hg p k j = accumulated φ g hg p k * shape φ g hg p k j := by
  induction k generalizing j with
  | zero => simp [raw, accumulated, shape]
  | succ k ih =>
    change envelope φ g hg p k (raw φ g hg p k) j = (_ ^ p * _) * (_ / _)
    rw [show raw φ g hg p k = fun i => accumulated φ g hg p k * shape φ g hg p k i
      from funext ih, envelope_scale hg p k (shape_nonneg hg p k) (accumulated_pos hg p k).le]
    change _ = (_ ^ p * coeff φ g hg p k) * (_ / coeff φ g hg p k)
    field_simp [(coeff_pos (φ := φ) hg p k).ne']
    ring

/-- The scale accounts for the option of stopping at an earlier layer. -/
theorem accumulated_eq_stopping_update (k : ℕ) :
    accumulated φ g hg p (k + 1) =
      max ((accumulated φ g hg p k) ^ p) (raw φ g hg p (k + 1) (first g (k + 1))) := by
  let a := accumulated φ g hg p k
  let w := envelope φ g hg p k (shape φ g hg p k) (first g (k + 1))
  have he : raw φ g hg p (k + 1) (first g (k + 1)) = a ^ p * w := by
    change envelope φ g hg p k (raw φ g hg p k) _ = _
    rw [show raw φ g hg p k = fun i => accumulated φ g hg p k * shape φ g hg p k i
      from funext (raw_eq_accumulated_mul_shape hg p k)]
    exact envelope_scale hg p k (shape_nonneg hg p k) (accumulated_pos hg p k).le _
  rw [he]
  change a ^ p * max 1 w = max (a ^ p) (a ^ p * w)
  have ha : 0 ≤ a ^ p := Real.rpow_nonneg (accumulated_pos (φ := φ) hg p k).le p
  rcases le_total 1 w with hw | hw
  · rw [max_eq_right hw, max_eq_right (by simpa using mul_le_mul_of_nonneg_left hw ha)]
  · rw [max_eq_left hw, mul_one, max_eq_left (by simpa using mul_le_mul_of_nonneg_left hw ha)]

/-- Exact discounted logarithmic identity at an arbitrary finite horizon. -/
theorem normalized_finite_horizon {p : ℝ} (hp : 0 < p) (N : ℕ) :
    (p⁻¹) ^ N * Real.log (accumulated φ g hg p N) =
      ∑ k ∈ range N, (p⁻¹) ^ (k + 1) * Real.log (coeff φ g hg p k) := by
  induction N with
  | zero => simp [accumulated]
  | succ k ih =>
    rw [sum_range_succ, accumulated,
      Real.log_mul (Real.rpow_pos_of_pos (accumulated_pos hg p k) p).ne' (coeff_pos hg p k).ne',
      Real.log_rpow (accumulated_pos hg p k) p, mul_add, ← ih]
    congr 1
    rw [pow_succ, mul_assoc, inv_mul_cancel_left₀ hp.ne']

/-- A full path advances one layer at a time and may only use legal prefix edges. -/
inductive PathScore (φ g : ℕ → ℕ) (p : ℝ) : ℕ → ℕ → ℝ → Prop
  | root : PathScore φ g p 0 (g 0) 0
  | step {k i j : ℕ} {s : ℝ} (prev : PathScore φ g p k i s)
      (hj : j ∈ layer g (k + 1)) (hij : j ≤ φ i) :
      PathScore φ g p (k + 1) j (s + (p⁻¹) ^ (k + 1) * Real.log (rank φ i j))

theorem PathScore.at_layer {k i : ℕ} {s : ℝ} (w : PathScore φ g p k i s) :
    i ∈ layer g k := by
  cases w with
  | root => simp [layer]
  | step _ hj _ => exact hj

/-- Each vertex has a legal predecessor at the preceding endpoint. -/
theorem raw_active_pos (hend : ∀ k, φ (g k) = g (k + 1)) (k j : ℕ)
    (hj : j ∈ layer g k) : 0 < raw φ g hg p k j := by
  induction k generalizing j with
  | zero => exact zero_lt_one
  | succ k ih =>
    have hle : j ≤ φ (g k) := by rw [hend]; exact (mem_Ioc.mp hj).2
    exact (mul_pos (Real.rpow_pos_of_pos (ih _ (end_mem hg k)) p)
      ((rank_pos_iff _ _ _).2 hle)).trans_le
      (Finset.le_sup' (fun i => (raw φ g hg p k i) ^ p * rank φ i j) (end_mem hg k))

noncomputable def discounted (p : ℝ) (k : ℕ) (a : ℝ) : ℝ := (p⁻¹) ^ k * Real.log a

private theorem discounted_pow {p : ℝ} (hp : 0 < p) (k : ℕ) {a : ℝ} (ha : 0 < a) :
    discounted p (k + 1) (a ^ p) = discounted p k a := by
  unfold discounted
  rw [Real.log_rpow ha p, pow_succ, mul_assoc, inv_mul_cancel_left₀ hp.ne']

private theorem discounted_edge {p : ℝ} (hp : 0 < p) (k : ℕ) {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) :
    discounted p (k + 1) (a ^ p * r) =
      discounted p k a + (p⁻¹) ^ (k + 1) * Real.log r := by
  unfold discounted
  rw [Real.log_mul (Real.rpow_pos_of_pos ha p).ne' hr.ne', mul_add]
  exact congrArg (· + (p⁻¹) ^ (k + 1) * Real.log r) (discounted_pow hp k ha)

private theorem discounted_mono {p : ℝ} (hp : 0 < p) (k : ℕ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) : discounted p k a ≤ discounted p k b :=
  mul_le_mul_of_nonneg_left (Real.log_le_log ha hab) (pow_nonneg (inv_nonneg.mpr hp.le) _)

theorem path_score_le_raw {p : ℝ} (hp : 0 < p) (hend : ∀ k, φ (g k) = g (k + 1))
    {k j : ℕ} {s : ℝ} (w : PathScore φ g p k j s) : s ≤ discounted p k (raw φ g hg p k j) := by
  induction w with
  | root => simp [raw, discounted]
  | @step k i j s prev _ hij ih =>
    have hi := raw_active_pos hg p hend k i (prev.at_layer p)
    have hr := (rank_pos_iff _ _ _).2 hij
    apply (add_le_add_right ih _).trans
    rw [← discounted_edge hp k hi hr]
    exact discounted_mono hp _ (mul_pos (Real.rpow_pos_of_pos hi p) hr)
      (Finset.le_sup' (fun v => (raw φ g hg p k v) ^ p * rank φ v j) (prev.at_layer p))

theorem raw_path_attained {p : ℝ} (hp : 0 < p) (hend : ∀ k, φ (g k) = g (k + 1))
    (k j : ℕ) (hj : j ∈ layer g k) : PathScore φ g p k j (discounted p k (raw φ g hg p k j)) := by
  induction k generalizing j with
  | zero =>
    have hroot : j = g 0 := Finset.mem_singleton.mp hj
    subst j
    simpa [raw, discounted] using (PathScore.root (φ := φ) (g := g) (p := p))
  | succ k ih =>
    obtain ⟨i, hi, he⟩ := (layer g k).exists_mem_eq_sup' ⟨_, first_mem hg k⟩
      (fun v => (raw φ g hg p k v) ^ p * rank φ v j)
    change raw φ g hg p (k + 1) j = (raw φ g hg p k i) ^ p * rank φ i j at he
    have hv := raw_active_pos hg p hend (k + 1) j hj
    rw [he] at hv
    have ha := raw_active_pos hg p hend k i hi
    have hr := pos_of_mul_pos_right hv (Real.rpow_nonneg ha.le p)
    rw [he, discounted_edge hp k ha hr]
    exact (ih i hi).step hj ((rank_pos_iff _ _ _).1 hr)

private theorem discounted_accumulated_mono {p : ℝ} (hp : 0 < p) :
    Monotone (fun k => discounted p k (accumulated φ g hg p k)) := by
  apply monotone_nat_of_le_succ
  intro k
  change (p⁻¹) ^ k * Real.log _ ≤ (p⁻¹) ^ (k + 1) * Real.log _
  rw [normalized_finite_horizon hg hp k, normalized_finite_horizon hg hp (k + 1), sum_range_succ]
  exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg (inv_nonneg.mpr hp.le) _)
    (Real.log_nonneg (coeff_one_le hg p k)))

private theorem stopping_attained {p : ℝ} (hp : 0 < p) (hend : ∀ k, φ (g k) = g (k + 1))
    (N : ℕ) : ∃ k ≤ N, ∃ j, PathScore φ g p k j (discounted p N (accumulated φ g hg p N)) := by
  induction N with
  | zero =>
    refine ⟨0, le_rfl, g 0, ?_⟩
    simpa [accumulated, discounted] using (PathScore.root (φ := φ) (g := g) (p := p))
  | succ k ih =>
    rw [accumulated_eq_stopping_update hg p k]
    rcases le_total ((accumulated φ g hg p k) ^ p)
        (raw φ g hg p (k + 1) (first g (k + 1))) with hl | hr
    · rw [max_eq_right hl]
      exact ⟨k + 1, le_rfl, first g (k + 1), raw_path_attained hg hp hend _ _ (first_mem hg _)⟩
    · rw [max_eq_left hr, discounted_pow hp k (accumulated_pos hg p k)]
      obtain ⟨l, hl, j, hw⟩ := ih
      exact ⟨l, hl.trans (Nat.le_succ k), j, hw⟩

/-- The scalar coefficient sum is the greatest score of all paths stopped by horizon N. -/
theorem normalized_path_maximum {p : ℝ} (hp : 0 < p) (hend : ∀ k, φ (g k) = g (k + 1))
    (N : ℕ) : IsGreatest {s : ℝ | ∃ k ≤ N, ∃ j, PathScore φ g p k j s}
      (∑ k ∈ range N, (p⁻¹) ^ (k + 1) * Real.log (coeff φ g hg p k)) := by
  rw [← normalized_finite_horizon hg hp N]
  refine ⟨stopping_attained hg hp hend N, ?_⟩
  rintro s ⟨k, hk, j, hj⟩
  have hi := hj.at_layer p
  have hle : raw φ g hg p k j ≤ accumulated φ g hg p k := by
    rw [raw_eq_accumulated_mul_shape hg p k j]
    simpa using mul_le_mul_of_nonneg_left (shape_le_one (φ := φ) hg p hi)
      (accumulated_pos (φ := φ) hg p k).le
  exact (path_score_le_raw hg hp hend hj).trans
    ((discounted_mono hp k (raw_active_pos hg p hend k j hi) hle).trans
      (discounted_accumulated_mono hg hp hk))

/-- Summability is equivalent to one common bound over all lengths of legal layered paths. -/
theorem summable_iff_bounded_path_scores {p : ℝ} (hp : 0 < p)
    (hend : ∀ k, φ (g k) = g (k + 1)) :
    (Summable fun k : ℕ => (p⁻¹) ^ (k + 1) * Real.log (coeff φ g hg p k)) ↔
      ∃ c : ℝ, ∀ k j s, PathScore φ g p k j s → s ≤ c := by
  let term := fun k : ℕ => (p⁻¹) ^ (k + 1) * Real.log (coeff φ g hg p k)
  have ht (k : ℕ) : 0 ≤ term k := mul_nonneg (pow_nonneg (inv_nonneg.mpr hp.le) _)
    (Real.log_nonneg (coeff_one_le hg p k))
  constructor
  · intro h
    refine ⟨∑' k, term k, ?_⟩
    intro k j s hw
    have hmax := (normalized_path_maximum hg hp hend k).2
    exact (hmax ⟨k, le_rfl, j, hw⟩).trans (h.sum_le_tsum (range k) (fun i _ => ht i))
  · rintro ⟨c, hc⟩
    apply summable_of_sum_range_le ht (c := c)
    intro N
    obtain ⟨k, _, j, hw⟩ := (normalized_path_maximum hg hp hend N).1
    exact hc k j _ hw

end PrefixEnvelope

#print axioms PrefixEnvelope.raw_eq_accumulated_mul_shape
#print axioms PrefixEnvelope.accumulated_eq_stopping_update
#print axioms PrefixEnvelope.normalized_finite_horizon
#print axioms PrefixEnvelope.normalized_path_maximum
#print axioms PrefixEnvelope.summable_iff_bounded_path_scores
