import LeastSolution
import LeastRatio
import ProfileConstruction
import TraceRigidity

namespace PrefixClassification

open Filter Finset
open scoped BigOperators Topology

theorem unique_trace {φ : ℕ → ℕ} {p : ℝ} {u g h : ℕ → ℝ}
    (hg : OrbitTrace φ p u g) (hh : OrbitTrace φ p u h) : g = h :=
  funext fun n => tendsto_nhds_unique (hg n) (hh n)

theorem trace_sub {φ : ℕ → ℕ} {p : ℝ} {u v g b : ℕ → ℝ}
    (hg : OrbitTrace φ p u g) (hb : OrbitTrace φ p v b) :
    OrbitTrace φ p (u - v) (g - b) := by
  intro n
  simpa only [Pi.sub_apply, mul_sub] using (hg n).sub (hb n)

theorem trace_add {φ : ℕ → ℕ} {p : ℝ} {u v g b : ℕ → ℝ}
    (hg : OrbitTrace φ p u g) (hb : OrbitTrace φ p v b) :
    OrbitTrace φ p (u + v) (g + b) := by
  intro n
  simpa only [Pi.add_apply, mul_add] using (hg n).add (hb n)

private theorem reassemble_trace {φ : ℕ → ℕ} {p : ℝ} {u star h b : ℕ → ℝ}
    (hu : OrbitTrace φ p (u - star) h) (hb : OrbitTrace φ p star b) :
    OrbitTrace φ p u (b + h) := by
  have hr := trace_add hb hu
  have he : star + (u - star) = u := by
    ext n
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rwa [he] at hr

private theorem relative_scales {φ : ℕ → ℕ} (hφ : Monotone φ) {p : ℝ} (hp : 0 < p)
    {u star g b : ℕ → ℝ} (hle : star ≤ u) (hmono : Monotone (fun n => u n - star n))
    (hg : Scales φ p g) (hb : Scales φ p b)
    (ht : OrbitTrace φ p (u - star) (g - b)) :
    Scales φ p (g - b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    apply ge_of_tendsto' (ht n)
    intro k
    exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hp.le) k) (sub_nonneg.mpr (hle _))
  · intro i j hij
    apply le_of_tendsto_of_tendsto' (ht i) (ht j)
    intro k
    exact mul_le_mul_of_nonneg_left (hmono ((hφ.iterate k) hij))
      (pow_nonneg (inv_nonneg.mpr hp.le) k)
  · intro n
    simp only [Pi.sub_apply, hg.2.2, hb.2.2, mul_sub]

private theorem relative_trace_order {φ : ℕ → ℕ} (hφ : Monotone φ)
    {p : ℝ} (hp : 1 < p) {star b u v h k : ℕ → ℝ} (hb : OrbitTrace φ p star b)
    (hu : LogSolution φ p u) (hv : LogSolution φ p v)
    (ht : OrbitTrace φ p (u - star) h) (hs : OrbitTrace φ p (v - star) k) :
    u ≤ v ↔ h ≤ k := by
  constructor
  · intro huv n
    apply le_of_tendsto_of_tendsto' (ht n) (hs n)
    intro j
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (huv _) _)
      (pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans hp).le) j)
  · intro hhk
    exact trace_order_reflects hφ hp hu hv (reassemble_trace ht hb)
      (reassemble_trace hs hb) (fun n => add_le_add_left (hhk n) (b n))

theorem log_normalized_classification {φ : ℕ → ℕ} (hφ : Monotone φ)
    {p : ℝ} (hp : 1 < p) (hex : ∃ u, LogSolution φ p u) :
    ∃ star : ℕ → ℝ, LogSolution φ p star ∧
      (∀ u, LogSolution φ p u → star ≤ u) ∧
      (∀ u, LogSolution φ p u → ∃! h, Scales φ p h ∧ OrbitTrace φ p (u - star) h) ∧
      (∀ h, Scales φ p h → ∃! u, LogSolution φ p u ∧ OrbitTrace φ p (u - star) h) ∧
      ∀ u v h k, LogSolution φ p u → LogSolution φ p v →
        OrbitTrace φ p (u - star) h → OrbitTrace φ p (v - star) k → (u ≤ v ↔ h ≤ k) := by
  obtain ⟨star, hstar, hleast⟩ := least_log_solution_exists hφ (zero_lt_one.trans hp) hex
  obtain ⟨b, hb, hbs, hble⟩ := trace_exists hφ hp hstar
  refine ⟨star, hstar, fun u hu => (hleast u hu).1, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨g, hg, hgs, _⟩ := trace_exists hφ hp hu
    obtain ⟨hule, humo⟩ := hleast u hu
    have ht := trace_sub hg hb
    exact ⟨g - b, ⟨relative_scales hφ (zero_lt_one.trans hp) hule humo hgs hbs ht, ht⟩,
      fun _ hx => unique_trace hx.2 ht⟩
  · intro h hh
    obtain ⟨v, hv, hvb, _, _⟩ := log_solution_realizes_profiles hφ hp hstar hb hbs hble hh
    have ht := trace_sub hvb hb
    have he : b + h - b = h := by
      ext n
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    rw [he] at ht
    refine ⟨v, ⟨hv, ht⟩, ?_⟩
    intro u hu
    exact le_antisymm ((relative_trace_order hφ hp hb hu.1 hv hu.2 ht).mpr le_rfl)
      ((relative_trace_order hφ hp hb hv hu.1 ht hu.2).mpr le_rfl)
  · intro u v h k hu hv hg hk
    exact relative_trace_order hφ hp hb hu hv hg hk

theorem log_of_power_solution {φ : ℕ → ℕ} (hφ : Monotone φ)
    {p : ℝ} (hp : 1 < p) {x : ℕ → ℝ} (hx : PrefixPaths.PowerSolution φ p x) :
    LogSolution φ p (fun n => Real.log (x n)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine ⟨fun n => Real.log_nonneg (PrefixPaths.powerSolution_one_le hφ hp hx n), ?_, ?_⟩
  · intro i j hij
    exact Real.log_le_log (hx.1 i) (PrefixPaths.powerSolution_monotone hφ hp0 hx hij)
  · funext i
    unfold logF
    simp_rw [Real.exp_log (hx.1 _)]
    rw [← hx.2 i, Real.log_rpow (hx.1 i), ← mul_assoc, inv_mul_cancel₀ hp0.ne', one_mul]

theorem exp_of_log_solution {φ : ℕ → ℕ} {p : ℝ} (hp : 1 < p)
    {u : ℕ → ℝ} (hu : LogSolution φ p u) :
    PrefixPaths.PowerSolution φ p (fun n => Real.exp (u n)) := by
  refine ⟨fun n => Real.exp_pos (u n), ?_⟩
  intro i
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hfix := congrFun hu.2.2 i
  unfold logF at hfix
  rw [← div_eq_inv_mul, div_eq_iff hp0.ne'] at hfix
  rw [← Real.exp_mul, ← hfix, Real.exp_log (range_sum_exp_pos u (φ i))]

def RelativePowerTrace (φ : ℕ → ℕ) (p : ℝ) (x star h : ℕ → ℝ) : Prop :=
  OrbitTrace φ p (fun n => Real.log (x n / star n)) h

private theorem trace_of_log_ratio {φ : ℕ → ℕ} {p : ℝ} {x star h : ℕ → ℝ}
    (hx : ∀ n, 0 < x n) (hs : ∀ n, 0 < star n) :
    RelativePowerTrace φ p x star h ↔
      OrbitTrace φ p ((fun n => Real.log (x n)) - (fun n => Real.log (star n))) h := by
  unfold RelativePowerTrace
  have he : (fun n => Real.log (x n / star n)) =
      ((fun n => Real.log (x n)) - (fun n => Real.log (star n))) := by
    funext n
    exact Real.log_div (hx n).ne' (hs n).ne'
  rw [he]

/-- All strictly positive real-power solutions are classified by their relative traces. -/
theorem all_positive_solutions {φ : ℕ → ℕ} (hφ : Monotone φ)
    {p : ℝ} (hp : 1 < p) (hb : PrefixPaths.PathBounded φ p) :
    ∃ star : ℕ → ℝ, PrefixPaths.PowerSolution φ p star ∧
      (∀ x, PrefixPaths.PowerSolution φ p x → star ≤ x) ∧
      (∀ x, PrefixPaths.PowerSolution φ p x → ∃! h, Scales φ p h ∧ RelativePowerTrace φ p x star h) ∧
      (∀ h, Scales φ p h → ∃! x, PrefixPaths.PowerSolution φ p x ∧ RelativePowerTrace φ p x star h) ∧
      ∀ x y h k, PrefixPaths.PowerSolution φ p x → PrefixPaths.PowerSolution φ p y →
        RelativePowerTrace φ p x star h → RelativePowerTrace φ p y star k → (x ≤ y ↔ h ≤ k) := by
  obtain ⟨x, hx⟩ := (PrefixPaths.solution_iff_paths hφ hp).mpr hb
  obtain ⟨star, hstar, hleast, hnecessary, hsufficient, horder⟩ :=
    log_normalized_classification hφ hp ⟨_, log_of_power_solution hφ hp hx⟩
  let s : ℕ → ℝ := fun n => Real.exp (star n)
  have hs := exp_of_log_solution hp hstar
  have hslog : (fun n => Real.log (s n)) = star := funext fun n => Real.log_exp (star n)
  have trace_convert {z h : ℕ → ℝ} (hz : ∀ n, 0 < z n) :
      RelativePowerTrace φ p z s h ↔ OrbitTrace φ p ((fun n => Real.log (z n)) - star) h := by
    rw [trace_of_log_ratio hz hs.1, hslog]
  refine ⟨s, hs, ?_, ?_, ?_, ?_⟩
  · intro z hz n
    have h := hleast _ (log_of_power_solution hφ hp hz) n
    simpa only [s, Real.exp_log (hz.1 n)] using Real.exp_le_exp.mpr h
  · intro z hz
    obtain ⟨h, hh, hu⟩ := hnecessary _ (log_of_power_solution hφ hp hz)
    exact ⟨h, ⟨hh.1, (trace_convert hz.1).mpr hh.2⟩,
      fun k hk => hu k ⟨hk.1, (trace_convert hz.1).mp hk.2⟩⟩
  · intro h hh
    obtain ⟨u, hu, hu'⟩ := hsufficient h hh
    let z : ℕ → ℝ := fun n => Real.exp (u n)
    have hz := exp_of_log_solution hp hu.1
    have hzlog : (fun n => Real.log (z n)) = u := funext fun n => Real.log_exp (u n)
    have hzTrace : OrbitTrace φ p ((fun n => Real.log (z n)) - star) h := by
      rw [hzlog]
      exact hu.2
    refine ⟨z, ⟨hz, (trace_convert (z := z) hz.1).mpr hzTrace⟩, ?_⟩
    intro y hy
    have e := hu' _ ⟨log_of_power_solution hφ hp hy.1, (trace_convert hy.1.1).mp hy.2⟩
    funext n
    have eqn := congrFun e n
    simpa only [z, Real.exp_log (hy.1.1 n)] using congrArg Real.exp eqn
  · intro x y h k hx hy ht hk
    have e := horder _ _ h k (log_of_power_solution hφ hp hx)
      (log_of_power_solution hφ hp hy) ((trace_convert hx.1).mp ht) ((trace_convert hy.1).mp hk)
    exact (show x ≤ y ↔ (fun n => Real.log (x n)) ≤ (fun n => Real.log (y n)) from
      ⟨fun hxy n => Real.log_le_log (hx.1 n) (hxy n),
       fun hl n => (Real.log_le_log_iff (hx.1 n) (hy.1 n)).mp (hl n)⟩).trans e

end PrefixClassification

#print axioms PrefixClassification.log_normalized_classification
#print axioms PrefixClassification.all_positive_solutions

