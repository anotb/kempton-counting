module

import Solution

/-! Independent import with the affine equation and word condition expanded. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section

example (b : ℝ) (hb : 1 < b) :
    ∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧
      μ = (2 : ℝ≥0∞)⁻¹ • μ.map (fun y => y/b) +
        (2 : ℝ≥0∞)⁻¹ • μ.map (fun y => (y+1)/b) := Kempton.binary_law b hb

example (b : ℝ) (hb : 1 < b) (hb' : b < 2) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : μ = (2 : ℝ≥0∞)⁻¹ • μ.map (fun y => y/b) +
      (2 : ℝ≥0∞)⁻¹ • μ.map (fun y => (y+1)/b)) :
    ∀ᵐ x : ℝ, ∀ u v : ℝ, u ≤ v →
      Tendsto (fun n : ℕ => (b/2)^n *
        (((Finset.univ.filter (fun w : Fin n → Fin 2 =>
          b^n*(x - ∑ i : Fin n, (w i).val / b^(i.val+1)) ∈ Icc u v)).card) : ℝ))
        atTop (𝓝 ((μ.rnDeriv volume x).toReal * (v-u))) :=
  Kempton.interval_counts b hb hb' μ h

example (b : ℝ) (hb : 1 < b) (hb' : b < 2) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : μ = (2 : ℝ≥0∞)⁻¹ • μ.map (fun y => y/b) +
      (2 : ℝ≥0∞)⁻¹ • μ.map (fun y => (y+1)/b)) (ha : μ ≪ volume) :
    ∀ᵐ x ∂volume.restrict (Icc 0 (1/(b-1))), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1/(b-1) →
        |(Kempton.prefixCount b x u v n : ℝ) / Kempton.prefixCount b x 0 (1/(b-1)) n
          - (b-1)*(v-u)| < ε := Kempton.uniform_remainders b hb hb' μ h ha

#print Kempton.IsLaw
#print Kempton.stepMeasure
#print Kempton.prefixCount
#print axioms Kempton.binary_law
#print axioms Kempton.interval_counts
#print axioms Kempton.prefix_limit
#print axioms Kempton.uniform_remainders
#print axioms Kempton.positive_count
#print axioms Kempton.extends_iff
#print axioms Kempton.positive_ae
#print axioms Kempton.remove_bit
