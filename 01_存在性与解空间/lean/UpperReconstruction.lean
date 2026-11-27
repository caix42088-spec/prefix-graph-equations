import P1Main

namespace IndependentAudit

open PrefixClassification Finset Filter
open scoped BigOperators Topology

/-- The descending half of the paper's formula (4), for any base solution. -/
theorem reconstruction_from_above {φ : ℕ → ℕ} (hφ : Monotone φ)
    {p : ℝ} (hp : 1 < p) {star b h : ℕ → ℝ}
    (hstar : LogSolution φ p star) (hb : OrbitTrace φ p star b) (hh : Scales φ p h) :
    ∃ u, LogSolution φ p u ∧ OrbitTrace φ p u (b + h) ∧
      Antitone (fun k : ℕ => ((logF φ p)^[k]) (star + h)) ∧
      ∀ i, Tendsto (fun k : ℕ => (((logF φ p)^[k]) (star + h)) i)
        atTop (𝓝 (u i)) := by
  have hp0 := zero_lt_one.trans hp
  obtain ⟨baseTrace, hbase, hscale, hle⟩ := trace_exists hφ hp hstar
  have hbaseEq : baseTrace = b := unique_trace hbase hb
  rw [hbaseEq] at hscale hle
  obtain ⟨u, hu, htrace, _, hub⟩ :=
    log_solution_realizes_profiles hφ hp hstar hb hscale hle hh
  let a (k : ℕ) := ((logF φ p)^[k]) (star + h)
  have hstep (k : ℕ) : a (k + 1) = logF φ p (a k) := Function.iterate_succ_apply' _ _ _
  have hsuper : logF φ p (star + h) ≤ star + h := by
    intro i
    have hsum : (∑ j ∈ range (φ i + 1), Real.exp ((star + h) j)) ≤
        (∑ j ∈ range (φ i + 1), Real.exp (star j)) * Real.exp (h (φ i)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j hj
      rw [Pi.add_apply, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (hh.2.1 (Nat.le_of_lt_succ (mem_range.mp hj)))) (Real.exp_pos _).le
    have bound := Real.log_le_log (range_sum_exp_pos (star + h) (φ i)) hsum
    rw [Real.log_mul (range_sum_exp_pos star (φ i)).ne' (Real.exp_pos _).ne',
      Real.log_exp, hh.2.2 i] at bound
    have scaled := mul_le_mul_of_nonneg_left bound (inv_nonneg.mpr hp0.le)
    rw [mul_add, inv_mul_cancel_left₀ hp0.ne'] at scaled
    change logF φ p (star + h) i ≤ star i + h i
    change logF φ p (star + h) i ≤ logF φ p star i + h i at scaled
    simpa only [hstar.2.2] using scaled
  have ha : Antitone a := by
    apply antitone_nat_of_succ_le
    intro k
    induction k with
    | zero => exact hsuper
    | succ k ih => simpa only [← hstep] using (logF_mono (φ := φ) hp0 ih)
  have hlow (k : ℕ) : u ≤ a k := by
    induction k with
    | zero => exact hub
    | succ k ih =>
      calc
        u = logF φ p u := hu.2.2.symm
        _ ≤ logF φ p (a k) := logF_mono hp0 ih
        _ = a (k + 1) := (hstep k).symm
  have hbounded (i : ℕ) : BddBelow (Set.range (fun k => a k i)) :=
    ⟨u i, fun _ ⟨k, hk⟩ => hk ▸ hlow k i⟩
  let z (i : ℕ) := ⨅ k, a k i
  have hz (i : ℕ) : Tendsto (fun k => a k i) atTop (𝓝 (z i)) :=
    tendsto_atTop_ciInf (fun _ _ hij => ha hij i) (hbounded i)
  have huz : u ≤ z := fun i => le_ciInf (fun k => hlow k i)
  have hzu : z ≤ star + h := fun i => ciInf_le (hbounded i) 0
  have hfixed : logF φ p z = z := by
    funext i
    apply tendsto_nhds_unique (logF_tendsto hz i)
    have shifted := (hz i).comp (tendsto_add_atTop_nat 1)
    change Tendsto (fun k : ℕ => a (k+1) i) atTop (𝓝 (z i)) at shifted
    simpa only [hstep] using shifted
  have hzsol : LogSolution φ p z :=
    ⟨fun i => (hu.1 i).trans (huz i), hfixed ▸ logF_ordered hφ hp0 z, hfixed⟩
  have hhtrace : OrbitTrace φ p h h := by
    intro i
    simpa only [scales_iterate hp0 hh] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => h i) atTop (𝓝 (h i)))
  have hupperTrace := trace_add hb hhtrace
  have hztrace : OrbitTrace φ p z (b + h) := by
    intro i
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (htrace i) (hupperTrace i)
    · intro k
      exact mul_le_mul_of_nonneg_left (huz _) (pow_nonneg (inv_nonneg.mpr hp0.le) k)
    · intro k
      exact mul_le_mul_of_nonneg_left (hzu _) (pow_nonneg (inv_nonneg.mpr hp0.le) k)
  have hsame : z = u :=
    le_antisymm (trace_order_reflects hφ hp hzsol hu hztrace htrace le_rfl) huz
  exact ⟨u, hu, htrace, ha, fun i => hsame ▸ hz i⟩

/-- The two signs and the explicit upper bound in the paper's formula (5). -/
theorem readout_error {φ : ℕ → ℕ} (hφ : Monotone φ) {p : ℝ} (hp : 1 < p)
    {star b h u : ℕ → ℝ} (hstar : LogSolution φ p star)
    (hb : OrbitTrace φ p star b) (hh : Scales φ p h) (hu : LogSolution φ p u)
    (ht : OrbitTrace φ p u (b + h)) (i k : ℕ) :
    0 ≤ h i - p⁻¹ ^ k * (u ((φ^[k]) i) - star ((φ^[k]) i)) ∧
      h i - p⁻¹ ^ k * (u ((φ^[k]) i) - star ((φ^[k]) i))
        ≤ p⁻¹ ^ k * star ((φ^[k]) i) - b i := by
  have hp0 := zero_lt_one.trans hp
  obtain ⟨baseTrace, hbase, hscale, hle⟩ := trace_exists hφ hp hstar
  have hbaseEq : baseTrace = b := unique_trace hbase hb
  rw [hbaseEq] at hscale hle
  obtain ⟨v, hv, hvt, hlow, hhigh⟩ :=
    log_solution_realizes_profiles hφ hp hstar hb hscale hle hh
  have hvu : v = u := le_antisymm
    (trace_order_reflects hφ hp hv hu hvt ht le_rfl)
    (trace_order_reflects hφ hp hu hv ht hvt le_rfl)
  rw [hvu] at hlow hhigh
  have hn := pow_nonneg (inv_nonneg.mpr hp0.le) k
  have lower := mul_le_mul_of_nonneg_left (hlow ((φ^[k]) i)) hn
  have upper := mul_le_mul_of_nonneg_left (hhigh ((φ^[k]) i)) hn
  simp only [Pi.add_apply, mul_add, scales_iterate hp0 hscale, scales_iterate hp0 hh] at lower upper
  rw [mul_sub]
  constructor <;> linarith


end IndependentAudit

#print axioms IndependentAudit.reconstruction_from_above
#print axioms IndependentAudit.readout_error
