module

public import Kempton.Modulus
public import Kempton.Words

/-! # Counting prefixes in every binary base between one and two -/

@[expose] public section
noncomputable section
namespace Kempton
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

variable {b : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- At almost every center, counts on all fixed closed intervals have the
same limiting intensity. The exceptional set may depend on the base. -/
theorem local_limit (hb : 1 < b) (hb' : b < 2) (h : IsLaw b μ) :
    ∀ᵐ x : ℝ, ∀ u v : ℝ, u ≤ v →
      Tendsto (fun n : ℕ => (b/2)^n * (count b x u v n : ℝ)) atTop
        (𝓝 ((μ.rnDeriv volume x).toReal * (v-u))) := by
  have hF := h.stationary hb
  by_cases hn : part μ = 0
  · have hz : μ.rnDeriv volume =ᵐ[volume] 0 :=
      (Measure.rnDeriv_eq_zero _ _).mpr ((Measure.withDensity_rnDeriv_eq_zero _ _).mp hn)
    filter_upwards [cdf_derivative μ, hz] with x hx hx0
    intro u v huv
    simp only [hx0, Pi.zero_apply, ENNReal.toReal_zero, zero_mul] at hx ⊢
    exact (window_zero hF hb hx huv).congr (window_eq b x u v)
  filter_upwards [cdf_derivative μ] with x hx
  intro u v huv
  exact (window_limit hF hb hb' hx (h.decay hb hn) huv).congr (window_eq b x u v)

/-- Kempton, Counting β-expansions and the absolute continuity of Bernoulli
convolutions, Conjecture 1. In the singular case the right side vanishes
almost everywhere. In the absolutely continuous case it is the density. -/
theorem kempton_conjecture_one (hb : 1 < b) (hb' : b < 2) (h : IsLaw b μ) :
    ∀ᵐ x : ℝ, Tendsto (fun n : ℕ =>
      (b-1) * (b/2)^n * (count b x 0 (1/(b-1)) n : ℝ)) atTop
      (𝓝 (μ.rnDeriv volume x).toReal) := by
  have hp : 0 < b-1 := sub_pos.mpr hb
  filter_upwards [local_limit hb hb' h] with x hx
  have ht := (hx 0 (1/(b-1)) (by positivity)).const_mul (b-1)
  have hr (y : ℝ) : (b-1)*(y*(1/(b-1) - 0)) = y := by rw [sub_zero]; field_simp
  simp only [hr, ← mul_assoc] at ht
  exact ht

end Kempton
