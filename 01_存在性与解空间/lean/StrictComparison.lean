import P1Main

namespace PrefixClassification

open Finset Filter
open scoped BigOperators Topology

private theorem strict_at_parent {φ : ℕ → ℕ} {p : ℝ} (hp : 0 < p)
    {u v : ℕ → ℝ} (hu : LogSolution φ p u) (hv : LogSolution φ p v)
    (hle : u ≤ v) {i j : ℕ} (hj : j ≤ φ i) (hlt : u j < v j) : u i < v i := by
  rw [← congrFun hu.2.2 i, ← congrFun hv.2.2 i]
  unfold logF
  apply mul_lt_mul_of_pos_left _ (inv_pos.mpr hp)
  apply Real.log_lt_log (range_sum_exp_pos u (φ i))
  apply Finset.sum_lt_sum
  · intro l _
    exact Real.exp_le_exp.mpr (hle l)
  · exact ⟨j, mem_range.mpr (Nat.lt_succ_of_le hj), Real.exp_lt_exp.mpr hlt⟩

/-- A strict ordered difference anywhere propagates to every unbounded endpoint orbit. -/
theorem strict_on_unbounded_orbit {φ : ℕ → ℕ} {p : ℝ} (hp : 0 < p)
    {u v : ℕ → ℝ} (hu : LogSolution φ p u) (hv : LogSolution φ p v)
    (hle : u ≤ v) (hne : u ≠ v) {n : ℕ}
    (hescape : ∀ j : ℕ, ∃ m : ℕ, j ≤ (φ^[m]) n) : u n < v n := by
  classical
  have hlocal : ∀ m : ℕ, u ((φ^[m]) n) < v ((φ^[m]) n) → u n < v n := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hlt
      rw [Function.iterate_succ_apply'] at hlt
      exact ih (strict_at_parent hp hu hv hle le_rfl hlt)
  have hex : ∃ j, u j < v j := by
    apply Classical.byContradiction
    intro hnone
    apply hne
    funext j
    exact le_antisymm (hle j) (le_of_not_gt fun hlt => hnone ⟨j, hlt⟩)
  obtain ⟨j, hj⟩ := hex
  obtain ⟨m, hm⟩ := hescape (max j (n + 1))
  cases m with
  | zero =>
    change max j (n + 1) ≤ n at hm
    exact (not_le_of_gt (Nat.lt_succ_self n) ((le_max_right j (n + 1)).trans hm)).elim
  | succ m =>
    have hjm := (le_max_left j (n + 1)).trans hm
    rw [Function.iterate_succ_apply'] at hjm
    exact hlocal m (strict_at_parent hp hu hv hle hjm hj)

/-- Strict increase applies to any distinct ordered pair of normalized profiles. -/
theorem strict_on_unbounded_orbit_of_profiles {φ : ℕ → ℕ} (hφ : Monotone φ)
    {p : ℝ} (hp : 1 < p) {star u v h k : ℕ → ℝ}
    (hstar : LogSolution φ p star) (hu : LogSolution φ p u) (hv : LogSolution φ p v)
    (ht : OrbitTrace φ p (u - star) h) (hs : OrbitTrace φ p (v - star) k)
    (horder : h ≤ k) (hne : h ≠ k) {n : ℕ}
    (hescape : ∀ j : ℕ, ∃ m : ℕ, j ≤ (φ^[m]) n) : u n < v n := by
  have hp0 := zero_lt_one.trans hp
  obtain ⟨b, hb, _, _⟩ := trace_exists hφ hp hstar
  have hr (w t : ℕ → ℝ) (hw : OrbitTrace φ p (w - star) t) :
      OrbitTrace φ p w (b + t) := by
    have ha := trace_add hb hw
    have he : star + (w - star) = w := by
      funext i
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    exact he ▸ ha
  have hle := trace_order_reflects hφ hp hu hv (hr u h ht) (hr v k hs)
    (fun j => add_le_add_left (horder j) (b j))
  have huv : u ≠ v := by
    intro huv
    cases huv
    exact hne (unique_trace ht hs)
  exact strict_on_unbounded_orbit hp0 hu hv hle huv hescape

#print axioms PrefixClassification.strict_on_unbounded_orbit_of_profiles

private theorem iterate_from_trace {φ : ℕ → ℕ} (hφ : Monotone φ)
    {p : ℝ} (hp : 1 < p) {u g : ℕ → ℝ}
    (hu : LogSolution φ p u) (hg : OrbitTrace φ p u g) (hgs : Scales φ p g)
    (i : ℕ) :
    Filter.Tendsto (fun k : ℕ => (((logF φ p)^[k]) g) i) Filter.atTop (nhds (u i)) := by
  have hp0 := zero_lt_one.trans hp
  let a (k : ℕ) := ((logF φ p)^[k]) g
  have ha0 : a 0 = g := rfl
  have hstep (k : ℕ) : a (k + 1) = logF φ p (a k) :=
    Function.iterate_succ_apply' _ _ _
  have hsub : g ≤ logF φ p g := by
    intro j
    calc
      g j = p⁻¹ * g (φ j) := by rw [hgs.2.2, inv_mul_cancel_left₀ hp0.ne']
      _ ≤ logF φ p g j := logF_edge_lower (φ := φ) hp0 g le_rfl
  have ha : Monotone a := by
    apply monotone_nat_of_le_succ
    intro k
    induction k with
    | zero => exact hsub
    | succ k ih =>
      simpa only [← hstep] using (logF_mono (φ := φ) hp0 ih)
  have hbound (k : ℕ) : a k ≤ u := by
    induction k with
    | zero =>
      obtain ⟨g₁, hg₁, _, hle⟩ := trace_exists hφ hp hu
      change g ≤ u
      exact unique_trace hg₁ hg ▸ hle
    | succ k ih =>
      rw [hstep k, ← hu.2.2]
      exact logF_mono hp0 ih
  have hbdd (j : ℕ) : BddAbove (Set.range (fun k => a k j)) :=
    ⟨u j, fun _ ⟨k, hk⟩ => hk ▸ hbound k j⟩
  let z (j : ℕ) := ⨆ k : ℕ, a k j
  have hz (j : ℕ) : Filter.Tendsto (fun k => a k j) Filter.atTop (nhds (z j)) :=
    tendsto_atTop_ciSup (fun _ _ hle => ha hle j) (hbdd j)
  have hgz (j : ℕ) : g j ≤ z j := by
    rw [← ha0]
    exact le_ciSup (hbdd j) (0 : ℕ)
  have hzu (j : ℕ) : z j ≤ u j := ciSup_le (fun k => hbound k j)
  have hfix : logF φ p z = z := by
    funext j
    apply tendsto_nhds_unique (logF_tendsto hz j)
    have hshift := (hz j).comp (tendsto_add_atTop_nat 1)
    change Tendsto (fun k : ℕ => a (k + 1) j) atTop (𝓝 (z j)) at hshift
    simpa only [hstep] using hshift
  have hzsol : LogSolution φ p z :=
    ⟨fun j => (hgs.1 j).trans (hgz j), hfix ▸ logF_ordered hφ hp0 z, hfix⟩
  have hzt : OrbitTrace φ p z g := by
    intro j
    have hc : Tendsto (fun _ : ℕ => g j) atTop (𝓝 (g j)) := tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hc (hg j) (fun k => ?_) (fun k => ?_)
    · rw [← scales_iterate hp0 hgs j k]
      exact mul_le_mul_of_nonneg_left (hgz _) (pow_nonneg (inv_nonneg.mpr hp0.le) k)
    · exact mul_le_mul_of_nonneg_left (hzu _) (pow_nonneg (inv_nonneg.mpr hp0.le) k)
  have he : z = u :=
    le_antisymm hzu (trace_order_reflects hφ hp hu hzsol hg hzt le_rfl)
  simpa only [he] using hz i

/-- Monotonicity of a logarithmic ratio is equivalent to monotonicity of
the difference of the corresponding traces. -/
theorem log_ratio_monotone_iff_trace_difference_monotone
    {φ : ℕ → ℕ} (hφ : Monotone φ) {p : ℝ} (hp : 1 < p)
    {u v g b : ℕ → ℝ} (hu : LogSolution φ p u) (hv : LogSolution φ p v)
    (hg : OrbitTrace φ p u g) (hb : OrbitTrace φ p v b) :
    Monotone (fun n => u n - v n) ↔ Monotone (fun n => g n - b n) := by
  have hp0 := zero_lt_one.trans hp
  constructor
  · intro hmono i j hij
    have htrace := trace_sub hg hb
    apply le_of_tendsto_of_tendsto' (htrace i) (htrace j)
    intro k
    exact mul_le_mul_of_nonneg_left (hmono ((hφ.iterate k) hij))
      (pow_nonneg (inv_nonneg.mpr hp0.le) k)
  · intro hmono i j hij
    obtain ⟨g', hg', hgs, _⟩ := trace_exists hφ hp hu
    obtain ⟨b', hb', hbs, _⟩ := trace_exists hφ hp hv
    have he := unique_trace hg' hg
    have hf := unique_trace hb' hb
    rw [he] at hgs
    rw [hf] at hbs
    have hiterate (k : ℕ) :
        Monotone (fun n => (((logF φ p)^[k]) g) n - (((logF φ p)^[k]) b) n) := by
      induction k with
      | zero => exact hmono
      | succ k ih =>
        simpa only [Function.iterate_succ_apply'] using (logF_sub_monotone hφ hp0 ih)
    exact le_of_tendsto_of_tendsto'
      ((iterate_from_trace hφ hp hu hg hgs i).sub (iterate_from_trace hφ hp hv hb hbs i))
      ((iterate_from_trace hφ hp hu hg hgs j).sub (iterate_from_trace hφ hp hv hb hbs j))
      (fun k => hiterate k hij)

#print axioms PrefixClassification.log_ratio_monotone_iff_trace_difference_monotone

end PrefixClassification

