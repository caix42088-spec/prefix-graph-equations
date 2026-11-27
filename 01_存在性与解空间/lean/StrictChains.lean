import PathCriterion
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The strict infinite-chain form of the real-power prefix criterion.
The auxiliary potential absorbs edges that stay below an earlier index. -/

namespace PrefixPaths

open Finset Real Set
open scoped BigOperators

/-- A finite path whose edges are legal and strictly increase the index. -/
def StrictAdmissible (φ s : ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ t < k, s t < s (t + 1) ∧ s (t + 1) ≤ φ (s t)

/-- Scores of all finite strictly increasing paths from one root. -/
def strictScores (φ : ℕ → ℕ) (p : ℝ) (n : ℕ) : Set ℝ :=
  {w | ∃ (k : ℕ) (s : ℕ → ℕ), s 0 = n ∧ StrictAdmissible φ s k ∧ score φ p s k = w}

/-- Summability is tested separately on each strictly increasing infinite admissible chain. -/
def StrictChainSummable (φ : ℕ → ℕ) (p : ℝ) : Prop :=
  ∀ s : ℕ → ℕ, StrictMono s → (∀ t, s (t + 1) ≤ φ (s t)) →
    Summable (fun t : ℕ => p⁻¹ ^ (t + 1) * Real.log (rank (φ (s t)) (s (t + 1))))

private theorem logRank_nonneg (m j : ℕ) : 0 ≤ Real.log (rank m j) :=
  Real.log_nonneg (by unfold rank; exact le_add_of_nonneg_left (Nat.cast_nonneg _))

private theorem logRank_mono_left {a b : ℕ} (hab : a ≤ b) (j : ℕ) :
    Real.log (rank a j) ≤ Real.log (rank b j) := by
  apply Real.log_le_log (by unfold rank; positivity)
  unfold rank
  exact add_le_add_right (Nat.cast_le.mpr (Nat.sub_le_sub_right hab j)) 1

private theorem logRank_antitone_right (m : ℕ) {j k : ℕ} (hjk : j ≤ k) :
    Real.log (rank m k) ≤ Real.log (rank m j) := by
  apply Real.log_le_log (by unfold rank; positivity)
  unfold rank
  exact add_le_add_right (Nat.cast_le.mpr (Nat.sub_le_sub_left hjk m)) 1

private theorem strictScore_head (φ : ℕ → ℕ) (p : ℝ) (s : ℕ → ℕ) (k : ℕ) :
    score φ p s (k + 1) = p⁻¹ * (Real.log (rank (φ (s 0)) (s 1)) +
      score φ p (fun t => s (t + 1)) k) := by
  unfold score
  rw [sum_range_succ', mul_add, mul_sum, add_comm]
  simp only [Nat.zero_add, pow_one]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

private def withHead (i : ℕ) (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => i
  | k + 1 => s k

private theorem strict_withHead {φ s : ℕ → ℕ} {k i : ℕ}
    (hs : StrictAdmissible φ s k) (hij : i < s 0) (hj : s 0 ≤ φ i) :
    StrictAdmissible φ (withHead i s) (k + 1) := by
  intro t ht
  cases t with
  | zero => exact ⟨hij, hj⟩
  | succ t => exact hs t (by omega)

private theorem strict_zero_mem (φ : ℕ → ℕ) (p : ℝ) (i : ℕ) :
    0 ∈ strictScores φ p i :=
  ⟨0, fun _ => i, rfl, by simp [StrictAdmissible], by simp [score]⟩

private theorem strictEdge_of_bounds {φ : ℕ → ℕ} {p : ℝ} (hp : 0 < p)
    (hb : ∀ i, BddAbove (strictScores φ p i)) {i j : ℕ} (hij : i < j) (hj : j ≤ φ i) :
    Real.log (rank (φ i) j) + sSup (strictScores φ p j) ≤ p * sSup (strictScores φ p i) := by
  suffices h : sSup (strictScores φ p j) ≤ p * sSup (strictScores φ p i) -
      Real.log (rank (φ i) j) by linarith
  apply csSup_le ⟨0, strict_zero_mem φ p j⟩
  rintro w ⟨k, s, h0, hs, rfl⟩
  have hmem : score φ p (withHead i s) (k + 1) ∈ strictScores φ p i :=
    ⟨k + 1, withHead i s, rfl, strict_withHead hs (h0 ▸ hij) (h0 ▸ hj), rfl⟩
  have h := le_csSup (hb i) hmem
  rw [strictScore_head] at h
  change p⁻¹ * (Real.log (rank (φ i) (s 0)) + score φ p s k) ≤ _ at h
  rw [h0, ← div_eq_inv_mul, div_le_iff₀ hp] at h
  linarith

/-- Pointwise bounded scores of finite strict chains already bound all finite paths.
This implication uses the prefix in each row, without requiring monotonicity between rows. -/
theorem paths_of_strict_finite_bounds {φ : ℕ → ℕ} {p : ℝ} (hp : 1 < p)
    (hb : ∀ i, BddAbove (strictScores φ p i)) : PathBounded φ p := by
  classical
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  let E := fun i => sSup (strictScores φ p i)
  have hE (i) : 0 ≤ E i := le_csSup (hb i) (strict_zero_mem φ p i)
  have hEdge {i j} (hij : i < j) (hj : j ≤ φ i) :
      Real.log (rank (φ i) j) + E j ≤ p * E i := strictEdge_of_bounds hp0 hb hij hj
  let M := fun i : ℕ => max (p * E i) (Real.log ((i : ℝ) + 1))
  have hM (i) : 0 ≤ M i := (mul_nonneg hp0.le (hE i)).trans (le_max_left ..)
  have hwidth (i) : Real.log ((φ i : ℝ) + 1) ≤ M i + Real.log 2 := by
    have hli : Real.log ((i : ℝ) + 1) ≤ M i := le_max_right .. 
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    by_cases h : φ i ≤ i
    · have hlog := Real.log_le_log (by positivity : 0 < (φ i : ℝ) + 1)
        (add_le_add_right (Nat.cast_le.mpr h) 1)
      linarith
    · have hi : i + 1 ≤ φ i := by omega
      have he := hEdge (Nat.lt_succ_self i) hi
      have hlog : Real.log (rank (φ i) (i + 1)) ≤ M i :=
        (by linarith [hE (i + 1)] : Real.log (rank (φ i) (i + 1)) ≤ p * E i).trans
          (le_max_left ..)
      have hsum : (φ i : ℝ) + 1 = ((i : ℝ) + 1) + rank (φ i) (i + 1) := by
        unfold rank
        rw [Nat.cast_sub hi]
        simp only [Nat.cast_add, Nat.cast_one]
        ring
      have hexp₁ := (Real.log_le_iff_le_exp (by positivity : 0 < (i : ℝ) + 1)).mp hli
      have hexp₂ := (Real.log_le_iff_le_exp (by unfold rank; positivity :
        0 < rank (φ i) (i + 1))).mp hlog
      apply (Real.log_le_iff_le_exp (by positivity)).mpr
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), hsum]
      linarith
  let c := Real.log 2 + Real.log 2 / (p - 1)
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hc : Real.log 2 ≤ c := le_add_of_nonneg_right (div_nonneg hl2 hp1.le)
  have hc0 : 0 ≤ c := hl2.trans hc
  have hpc : Real.log 2 + c ≤ p * c := by
    have hid := div_mul_cancel₀ (Real.log 2) hp1.ne'
    dsimp [c]
    nlinarith [mul_nonneg hl2 hp1.le]
  let D := fun i => M i + c
  have hD (i) : 0 ≤ D i := add_nonneg (hM i) hc0
  have hfull (i) : Real.log ((φ i : ℝ) + 1) ≤ D i :=
    (hwidth i).trans (add_le_add_left hc _)
  have hDedge {i j} (hij : i < j) (hj : j ≤ φ i) : D j ≤ p * D i := by
    have hej : E j ≤ p * E i := by linarith [hEdge hij hj, logRank_nonneg (φ i) j]
    have hlogj := Real.log_le_log (by positivity : 0 < (j : ℝ) + 1)
      (add_le_add_right (Nat.cast_le.mpr hj) 1)
    have hm₁ : p * E j ≤ p * M i := (mul_le_mul_of_nonneg_left hej hp0.le).trans
      (mul_le_mul_of_nonneg_left (le_max_left ..) hp0.le)
    have hm₂ : M i ≤ p * M i := by nlinarith [mul_nonneg (hM i) hp1.le]
    dsimp only [D]
    rw [mul_add]
    apply add_le_of_le_sub_right
    apply max_le
    · nlinarith [mul_nonneg hc0 hp1.le]
    · linarith [hwidth i]
  let u := fun i => E i + D i / (p - 1)
  have hu (i) : 0 ≤ u i := add_nonneg (hE i) (div_nonneg (hD i) hp1.le)
  have hue {i j} (hij : i < j) (hj : j ≤ φ i) :
      Real.log (rank (φ i) j) + u j ≤ p * u i := by
    have hd := div_le_div_of_nonneg_right (hDedge hij hj) hp1.le
    dsimp only [u]
    rw [mul_add, ← mul_div_assoc]
    linarith [hEdge hij hj]
  have hur (i j) : Real.log (rank (φ i) j) ≤ (p - 1) * u i := by
    have ha := logRank_antitone_right (φ i) (Nat.zero_le j)
    change Real.log (rank (φ i) j) ≤ Real.log (rank (φ i) 0) at ha
    have hz : rank (φ i) 0 = (φ i : ℝ) + 1 := by simp [rank]
    rw [hz] at ha
    calc
      _ ≤ D i := ha.trans (hfull i)
      _ = (p - 1) * (D i / (p - 1)) := by rw [mul_comm, div_mul_cancel₀ _ hp1.ne']
      _ ≤ (p - 1) * u i :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hE i)) hp1.le
  let U (i : ℕ) : ℝ := (range (i + 1)).sup' (by simp) u
  have hmaj {i j : ℕ} (hj : j ≤ i) : u j ≤ U i :=
    Finset.le_sup' u (mem_range.mpr (by omega))
  apply bounded_of_edge hp0 (u := U)
  refine ⟨fun i => (hu i).trans (hmaj (le_refl i)), ?_⟩
  intro i j hj
  suffices hub : U j ≤ p * U i - Real.log (rank (φ i) j) by linarith
  apply Finset.sup'_le
  intro k hk
  have hkj : k ≤ j := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk
  by_cases hki : k ≤ i
  · have hz := (hur i j).trans (mul_le_mul_of_nonneg_left (hmaj (le_refl i)) hp1.le)
    linarith [hmaj hki]
  · have hh := hue (by omega : i < k) (hkj.trans hj)
    have hpi := mul_le_mul_of_nonneg_left (hmaj (le_refl i)) hp0.le
    linarith [logRank_antitone_right (φ i) hkj]

/-- If strict scores are bounded from a larger root, they are bounded from every smaller
root. On the first step crossing the larger root the source can be raised to that root. -/
private theorem strict_bounds_downward {φ : ℕ → ℕ} (hφ : Monotone φ) {p : ℝ}
    (hp : 1 < p) {n m : ℕ} (hnm : n ≤ m) (hb : BddAbove (strictScores φ p m)) :
    BddAbove (strictScores φ p n) := by
  obtain ⟨B, hB⟩ := hb
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  let L := Real.log ((φ m : ℝ) + 1)
  let W := max B (L / (p - 1))
  have hBW : B ≤ W := le_max_left .. 
  have h0 : 0 ≤ W := (hB (strict_zero_mem φ p m)).trans hBW
  have hLW : L ≤ W * (p - 1) :=
    (div_le_iff₀ hp1).mp (by exact le_max_right ..)
  have aux (k : ℕ) (s : ℕ → ℕ) (hi : s 0 ≤ m) (hs : StrictAdmissible φ s k) :
      score φ p s k ≤ W := by
    induction k generalizing s with
    | zero => simpa [score] using h0
    | succ k ih =>
      let r := fun t => s (t + 1)
      have hr : StrictAdmissible φ r k := fun t ht => hs (t + 1) (by omega)
      have hrow := logRank_mono_left (hφ hi) (s 1)
      by_cases hj : s 1 ≤ m
      · have hlast := ih r hj hr
        have hf : Real.log (rank (φ m) (s 1)) ≤ L := by
          simpa [L, rank] using logRank_antitone_right (φ m) (Nat.zero_le (s 1))
        rw [strictScore_head, ← div_eq_inv_mul, div_le_iff₀ hp0]
        change Real.log (rank (φ (s 0)) (s 1)) + score φ p r k ≤ W * p
        linarith
      · have hh : StrictAdmissible φ (withHead m r) (k + 1) :=
          strict_withHead hr (by change m < s 1; omega) ((hs 0 (by omega)).2.trans (hφ hi))
        have hmem : score φ p (withHead m r) (k + 1) ∈ strictScores φ p m :=
          ⟨k + 1, _, rfl, hh, rfl⟩
        have hmax := (hB hmem).trans hBW
        rw [strictScore_head] at hmax ⊢
        change p⁻¹ * (Real.log (rank (φ m) (s 1)) + score φ p r k) ≤ W at hmax
        exact (mul_le_mul_of_nonneg_left (add_le_add_right hrow _) (inv_nonneg.mpr hp0.le)).trans
          hmax
  refine ⟨W, ?_⟩
  rintro w ⟨k, s, hstart, hs, rfl⟩
  exact aux k s (hstart ▸ hnm) hs

private theorem score_eq_of_prefix {φ s r : ℕ → ℕ} (p : ℝ) {k : ℕ}
    (h : ∀ t ≤ k, s t = r t) : score φ p s k = score φ p r k := by
  apply Finset.sum_congr rfl
  intro t ht
  have ht' := Finset.mem_range.mp ht
  rw [h t (by omega), h (t + 1) (by omega)]

private theorem score_split (φ : ℕ → ℕ) (p : ℝ) (s : ℕ → ℕ) (k l : ℕ) :
    score φ p s (k + l) = score φ p s k +
      p⁻¹ ^ k * score φ p (fun t => s (k + t)) l := by
  unfold score
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [Nat.add_assoc, pow_add, mul_assoc]

private def splice (k : ℕ) (s r : ℕ → ℕ) (t : ℕ) : ℕ :=
  if t ≤ k then s t else r (t - k)

private theorem splice_left {k t : ℕ} {s r : ℕ → ℕ} (ht : t ≤ k) :
    splice k s r t = s t := if_pos ht

private theorem splice_right {k : ℕ} {s r : ℕ → ℕ} (h0 : r 0 = s k) (i : ℕ) :
    splice k s r (k + i) = r i := by
  cases i with
  | zero => simpa [splice] using h0.symm
  | succ i => simp [splice]

private structure Piece (φ : ℕ → ℕ) (n : ℕ) where
  len : ℕ
  vertex : ℕ → ℕ
  start : vertex 0 = n
  legal : StrictAdmissible φ vertex len

private def Piece.empty (φ : ℕ → ℕ) (n : ℕ) : Piece φ n :=
  ⟨0, fun _ => n, rfl, by simp [StrictAdmissible]⟩

private theorem Piece.start_le_end {φ : ℕ → ℕ} {n : ℕ} (a : Piece φ n) :
    n ≤ a.vertex a.len := by
  have h (t : ℕ) (ht : t ≤ a.len) : n ≤ a.vertex t := by
    induction t with
    | zero => exact a.start.ge
    | succ t ih => exact (ih (by omega)).trans (a.legal t (by omega)).1.le
  exact h _ le_rfl

private def Piece.append {φ : ℕ → ℕ} {n : ℕ} (a : Piece φ n)
    (b : Piece φ (a.vertex a.len)) : Piece φ n where
  len := a.len + b.len
  vertex := splice a.len a.vertex b.vertex
  start := (splice_left (Nat.zero_le a.len)).trans a.start
  legal := by
    intro t ht
    by_cases ht' : t < a.len
    · rw [splice_left ht'.le, splice_left (by omega : t + 1 ≤ a.len)]
      exact a.legal t ht'
    · have hta : a.len ≤ t := by omega
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hta
      rw [splice_right b.start i, Nat.add_assoc, splice_right b.start (i + 1)]
      exact b.legal i (by omega)

private theorem Piece.score_append {φ : ℕ → ℕ} {n : ℕ} (a : Piece φ n)
    (b : Piece φ (a.vertex a.len)) (p : ℝ) :
    score φ p (a.append b).vertex (a.append b).len =
      score φ p a.vertex a.len + p⁻¹ ^ a.len * score φ p b.vertex b.len := by
  change score φ p (splice a.len a.vertex b.vertex) (a.len + b.len) = _
  rw [score_split]
  rw [score_eq_of_prefix p (fun _ ht => splice_left ht)]
  rw [score_eq_of_prefix p (fun i _ => splice_right b.start i)]

private def GoodExtension {φ : ℕ → ℕ} {n : ℕ} (p : ℝ) (a b : Piece φ n) : Prop :=
  a.len < b.len ∧ (∀ t ≤ a.len, b.vertex t = a.vertex t) ∧
    score φ p a.vertex a.len + 1 ≤ score φ p b.vertex b.len

private theorem exists_good_extension {φ : ℕ → ℕ} (hφ : Monotone φ) {p : ℝ}
    (hp : 1 < p) {n : ℕ} (hbad : ¬ BddAbove (strictScores φ p n)) (a : Piece φ n) :
    ∃ b, GoodExtension p a b := by
  have hp0 : 0 < p := by linarith
  have htail : ¬ BddAbove (strictScores φ p (a.vertex a.len)) :=
    fun h => hbad (strict_bounds_downward hφ hp a.start_le_end h)
  have hlarge : ∃ w ∈ strictScores φ p (a.vertex a.len), p ^ a.len < w := by
    by_contra! h
    exact htail ⟨p ^ a.len, h⟩
  obtain ⟨_, ⟨k, r, hr0, hr, rfl⟩, hw⟩ := hlarge
  let b : Piece φ (a.vertex a.len) := ⟨k, r, hr0, hr⟩
  have hk : 0 < k := by
    by_contra! h
    obtain rfl : k = 0 := by omega
    simp only [score, Finset.range_zero, Finset.sum_empty] at hw
    exact (not_lt_of_ge (pow_nonneg hp0.le a.len)) hw
  refine ⟨a.append b, ?_, fun t ht => splice_left ht, ?_⟩
  · change a.len < a.len + k
    omega
  · rw [Piece.score_append]
    apply add_le_add_left
    change 1 ≤ p⁻¹ ^ a.len * score φ p r k
    rw [inv_pow, ← div_eq_inv_mul]
    exact (le_div_iff₀ (pow_pos hp0 _)).mpr (by simpa using hw.le)

private theorem term_nonneg {φ s : ℕ → ℕ} {p : ℝ} (hp : 0 ≤ p) (t : ℕ) :
    0 ≤ p⁻¹ ^ (t + 1) * Real.log (rank (φ (s t)) (s (t + 1))) :=
  mul_nonneg (pow_nonneg (inv_nonneg.mpr hp) _) (logRank_nonneg ..)

/-- A common bound on all truncated paths bounds the partial sums of each infinite chain. -/
theorem strict_summable_of_paths {φ : ℕ → ℕ} {p : ℝ} (hp : 0 < p) (hb : PathBounded φ p) :
    StrictChainSummable φ p := by
  intro s _ hs
  obtain ⟨B, hB⟩ := hb (s 0)
  apply summable_of_sum_range_le (fun t => term_nonneg hp.le t) (c := B)
  intro k
  exact hB ⟨k, s, rfl, fun t _ => hs t, rfl⟩

/-- If the bounds fail, glue strictly increasing finite paths, each adding at least one
to the discounted score already accumulated. -/
theorem strict_finite_bounds_of_summable {φ : ℕ → ℕ} (hφ : Monotone φ) {p : ℝ}
    (hp : 1 < p) (hsum : StrictChainSummable φ p) : ∀ n, BddAbove (strictScores φ p n) := by
  classical
  intro n
  by_contra hbad
  let next := fun a : Piece φ n => Classical.choose (exists_good_extension hφ hp hbad a)
  have hnext (a : Piece φ n) : GoodExtension p a (next a) :=
    Classical.choose_spec (exists_good_extension hφ hp hbad a)
  let A : ℕ → Piece φ n := Nat.rec (.empty φ n) (fun _ a => next a)
  have hA (k) : GoodExtension p (A k) (A (k + 1)) := hnext (A k)
  have hmono : StrictMono (fun k => (A k).len) := strictMono_nat_of_lt_succ fun k => (hA k).1
  have hlen (k : ℕ) : k ≤ (A k).len := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.succ_le_of_lt (ih.trans_lt (hA k).1)
  have agree {i j : ℕ} (hij : i ≤ j) (t : ℕ) (ht : t ≤ (A i).len) :
      (A j).vertex t = (A i).vertex t := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      exact ((hA j).2.1 t (ht.trans (hmono.monotone hj))).trans ih
  let s (t : ℕ) := (A t).vertex t
  have hlim (k t : ℕ) (ht : t ≤ (A k).len) : s t = (A k).vertex t := by
    rcases le_total t k with h | h
    · exact (agree h t (hlen t)).symm
    · exact agree h t ht
  have hs (t : ℕ) : s t < s (t + 1) ∧ s (t + 1) ≤ φ (s t) := by
    have ht := hlen (t + 1)
    rw [hlim (t + 1) t (by omega), hlim (t + 1) (t + 1) ht]
    exact (A (t + 1)).legal t (by omega)
  let f (t : ℕ) := p⁻¹ ^ (t + 1) * Real.log (rank (φ (s t)) (s (t + 1)))
  have hf : Summable f :=
    hsum s (strictMono_nat_of_lt_succ (fun t => (hs t).1)) (fun t => (hs t).2)
  have hgain (k : ℕ) : (k : ℝ) ≤ score φ p (A k).vertex (A k).len := by
    induction k with
    | zero => simp [A, Piece.empty, score]
    | succ k ih =>
      rw [Nat.cast_succ]
      linarith [(hA k).2.2]
  obtain ⟨k, hk⟩ := exists_nat_gt (∑' t, f t)
  have hpartial : score φ p s (A k).len ≤ ∑' t, f t :=
    hf.sum_le_tsum (Finset.range _) (fun t _ => term_nonneg (by linarith : 0 ≤ p) t)
  rw [score_eq_of_prefix p (hlim k)] at hpartial
  exact (not_le_of_gt hk) ((hgain k).trans hpartial)

/-- The finite-path and infinite strictly increasing chain tests are equivalent. -/
theorem paths_iff_strict_chains {φ : ℕ → ℕ} (hφ : Monotone φ) {p : ℝ} (hp : 1 < p) :
    PathBounded φ p ↔ StrictChainSummable φ p :=
  ⟨strict_summable_of_paths (by linarith), fun h =>
    paths_of_strict_finite_bounds hp (strict_finite_bounds_of_summable hφ hp h)⟩

/-- A positive solution of the original real-power equations exists exactly when every
infinite strictly increasing admissible chain has summable discounted logarithmic slacks. -/
theorem solution_iff_strict_chains {φ : ℕ → ℕ} (hφ : Monotone φ) {p : ℝ} (hp : 1 < p) :
    (∃ x : ℕ → ℝ, (∀ i, 0 < x i) ∧
      ∀ i, x i ^ p = ∑ j ∈ Finset.range (φ i + 1), x j) ↔
      StrictChainSummable φ p :=
  (solution_iff_paths hφ hp).trans (paths_iff_strict_chains hφ hp)

end PrefixPaths

#print axioms PrefixPaths.paths_iff_strict_chains
#print axioms PrefixPaths.solution_iff_strict_chains
