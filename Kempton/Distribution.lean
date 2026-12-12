module

public import Kempton.Smoothing
public import Mathlib.Probability.CDF
public import Mathlib.Analysis.Calculus.Monotone

/-! # The invariant probability and its distribution function -/

@[expose] public section
noncomputable section
namespace Kempton

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

def stepMeasure (b : ℝ) (μ : Measure ℝ) : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • μ.map (fun x => x / b) +
  (2 : ℝ≥0∞)⁻¹ • μ.map (fun x => (x+1) / b)

/-- The fair series starting with the coefficient b⁻¹. -/
def IsLaw (b : ℝ) (μ : Measure ℝ) : Prop := μ = stepMeasure b μ

variable {b : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem IsLaw.cdf_step (hl : IsLaw b μ) (hb : 1 < b) (x : ℝ) :
    cdf μ x = (cdf μ (b*x) + cdf μ (b*x-1)) / 2 := by
  have hp : 0 < b := by linarith
  have h0 : (fun z : ℝ => z/b) ⁻¹' Iic x = Iic (b*x) := by
    ext y
    simp only [mem_preimage, mem_Iic, div_le_iff₀ hp, mul_comm x]
  have h1 : (fun z : ℝ => (z+1)/b) ⁻¹' Iic x = Iic (b*x-1) := by
    ext y
    simp only [mem_preimage, mem_Iic, div_le_iff₀ hp, mul_comm x, le_sub_iff_add_le]
  simp only [cdf_eq_real, measureReal_def]
  have hh : μ (Iic x) = stepMeasure b μ (Iic x) := by rw [← show μ = stepMeasure b μ from hl]
  rw [hh, stepMeasure, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      Measure.map_apply (by fun_prop) measurableSet_Iic,
      Measure.map_apply (by fun_prop) measurableSet_Iic, h0, h1, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

theorem IsLaw.stationary (hl : IsLaw b μ) (hb : 1 < b) : Stationary b (cdf μ) := by
  have hp : 0 < b := by linarith
  have H := hl.cdf_step hb
  have hm := monotone_cdf μ
  have ha := tendsto_pow_atTop_atTop_of_one_lt hb
  refine ⟨hm, cdf_nonneg μ, cdf_le_one μ, ?_, ?_, H⟩
  · intro x hx
    have h (n : ℕ) : cdf μ x ≤ cdf μ (b^n*x) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_assoc]
        linarith [H (b^n*x), hm (show b*(b^n*x)-1 ≤ b*(b^n*x) by linarith)]
    exact le_antisymm (ge_of_tendsto ((tendsto_cdf_atBot μ).comp
      (ha.atTop_mul_const_of_neg hx)) (Eventually.of_forall h)) (cdf_nonneg μ x)
  · let B := 1 / (b-1)
    have hd : 0 < b-1 := by linarith
    have hB : b*B = B+1 := by unfold B; field_simp; ring
    have hr (x : ℝ) (hx : B < x) : cdf μ x = 1 := by
      have ht : Tendsto (fun n : ℕ => b^n*(x-B)+B) atTop atTop :=
        tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by unfold B; positivity))
          (ha.atTop_mul_const (sub_pos.mpr hx))
      have h (n : ℕ) : cdf μ (b^n*(x-B)+B) ≤ cdf μ x := by
        induction n with
        | zero => simp
        | succ n ih =>
          let y := b^n*(x-B)+B
          rw [show b^(n+1)*(x-B)+B = b*y-1 by unfold y; rw [pow_succ']; linarith]
          change cdf μ y ≤ cdf μ x at ih
          linarith [H y, hm (show b*y-1 ≤ b*y by linarith)]
      exact le_antisymm (cdf_le_one μ x)
        (le_of_tendsto ((tendsto_cdf_atTop μ).comp ht) (Eventually.of_forall h))
    intro x hx
    rcases lt_or_eq_of_le hx with h|h
    · exact hr x h
    · change B = x at h
      subst x
      have he := H B
      rw [hB, add_sub_cancel_right, hr (B+1) (by linarith)] at he
      linarith

theorem cdf_derivative (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∀ᵐ x : ℝ, HasDerivAt (cdf μ) (μ.rnDeriv volume x).toReal x := by
  have he : (monotone_cdf μ).stieltjesFunction = cdf μ := by
    ext x
    rw [Monotone.stieltjesFunction_eq, StieltjesFunction.rightLim_eq]
  have h := (monotone_cdf μ).ae_hasDerivAt
  rwa [he, measure_cdf] at h

end Kempton
