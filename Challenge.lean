module

public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

/-! # Counting binary expansions and equidistribution of the remainders

The distribution is the fixed point of two affine maps chosen with equal
probability. The digit weights start at 1/b. All almost-everywhere claims
refer to Lebesgue measure, with the base chosen first.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Kempton

def stepMeasure (b : ℝ) (μ : Measure ℝ) : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • μ.map (fun x => x / b) +
  (2 : ℝ≥0∞)⁻¹ • μ.map (fun x => (x+1) / b)

/-- The fair series starting with the coefficient b⁻¹. -/
def IsLaw (b : ℝ) (μ : Measure ℝ) : Prop := μ = stepMeasure b μ

/-- Number of binary words whose remainder is in [u,v]. A word w contributes
b^n (x − ∑ᵢ wᵢ / b^(i+1)), with indices i starting at zero. Coincident
values from different words are counted separately. -/
def prefixCount (b x u v : ℝ) (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun w : Fin n → Fin 2 =>
    b^n * (x - ∑ i : Fin n, (w i).val / b^(i.val+1)) ∈ Icc u v)).card

/-- The probability law of the sum of independent fair binary digits with
weights 1/b, 1/b², ... is characterized by the two-branch equation. -/
theorem binary_law (b : ℝ) (hb : 1 < b) :
    ∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧ IsLaw b μ := by
  sorry

/-- For each base, at Lebesgue almost every center, the rescaled counts on
all bounded closed intervals converge to their length times the density of
the absolutely continuous part. -/
theorem interval_counts (b : ℝ) (hb : 1 < b) (hb' : b < 2)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : IsLaw b μ) :
    ∀ᵐ x : ℝ, ∀ u v : ℝ, u ≤ v →
      Tendsto (fun n : ℕ => (b/2)^n * (prefixCount b x u v n : ℝ)) atTop
        (𝓝 ((μ.rnDeriv volume x).toReal * (v-u))) := by
  sorry

/-- Kempton's Conjecture 1. On the full remainder interval the count is
the number of prefixes that can be completed to an expansion. The limiting
density is zero almost everywhere for a singular law. -/
theorem prefix_limit (b : ℝ) (hb : 1 < b) (hb' : b < 2)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : IsLaw b μ) :
    ∀ᵐ x : ℝ, Tendsto (fun n : ℕ =>
      (b-1) * (b/2)^n * (prefixCount b x 0 (1/(b-1)) n : ℝ)) atTop
      (𝓝 (μ.rnDeriv volume x).toReal) := by
  sorry

/-- When the law is absolutely continuous, give each admissible word equal
weight. For almost every center in [0,1/(b−1)], the fraction of remainders
in [u,v] tends to (b−1)(v−u), uniformly over all closed subintervals.
The base and center are fixed before taking the limit. -/
theorem uniform_remainders (b : ℝ) (hb : 1 < b) (hb' : b < 2)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : IsLaw b μ) (ha : μ ≪ volume) :
    ∀ᵐ x ∂volume.restrict (Icc 0 (1/(b-1))), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1/(b-1) →
        |(prefixCount b x u v n : ℝ) / (prefixCount b x 0 (1/(b-1)) n : ℝ)
          - (b-1)*(v-u)| < ε := by
  sorry

end Kempton
