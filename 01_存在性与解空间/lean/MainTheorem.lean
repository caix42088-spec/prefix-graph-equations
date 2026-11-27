import StrictChains
import LeastSolution

namespace PrefixPaths

/-- The three formulations and the two-sided bound in Theorem 1 of the third draft. -/
theorem positive_prefix_main {φ : ℕ → ℕ} (hφ : Monotone φ) {p : ℝ} (hp : 1 < p) :
    ((∃ x : ℕ → ℝ, PowerSolution φ p x) ↔ PathBounded φ p) ∧
      (PathBounded φ p ↔ StrictChainSummable φ p) ∧
      (PathBounded φ p → ∃ xStar : ℕ → ℝ, PowerSolution φ p xStar ∧
        (∀ x : ℕ → ℝ, PowerSolution φ p x → ∀ i, xStar i ≤ x i) ∧
        ∀ q : ℝ, 1 < q → ∀ i,
          pathValue φ p i ≤ Real.log (xStar i) ∧
          Real.log (xStar i) ≤ q * pathValue φ p i + Real.log (prefixZeta q) / (p - 1)) := by
  refine ⟨solution_iff_paths hφ hp, paths_iff_strict_chains hφ hp, ?_⟩
  intro hb
  exact ⟨leastSolution φ p, leastSolution_quantitative hφ hp hb⟩

end PrefixPaths

#print axioms PrefixPaths.positive_prefix_main

