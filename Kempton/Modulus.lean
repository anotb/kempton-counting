module

public import Kempton.Component
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-! # The decay witness supplied by the continuous component -/

@[expose] public section
noncomputable section
namespace Kempton

open MeasureTheory Filter Topology Set
open scoped Real ENNReal

variable {b : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]

private theorem half_char (ν ρ : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (t : ℝ) : charFun ((2 : ℝ≥0∞)⁻¹ • ν + (2 : ℝ≥0∞)⁻¹ • ρ) t =
      (2 : ℝ)⁻¹ • (charFun ν t + charFun ρ t) := by
  have h (m : Measure ℝ) [IsFiniteMeasure m] :
      Integrable (fun x : ℝ => Complex.exp (t * x * Complex.I)) ((2 : ℝ≥0∞)⁻¹ • m) := by
    apply Integrable.smul_measure _ (by simp)
    exact (integrable_const (1 : ℝ)).mono (by fun_prop) (by simp [Complex.norm_exp])
  rw [charFun_apply_real, integral_add_measure (h ν) (h ρ), integral_smul_measure,
    integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_add,
    charFun_apply_real, charFun_apply_real]

private theorem half_norm (t : ℝ) :
    ‖(2 : ℝ)⁻¹ • (Complex.exp (↑(2*(π*t)) * Complex.I) + 1)‖ = wave t := by
  apply (sq_eq_sq₀ (norm_nonneg _) (wave_nonneg _)).mp
  unfold wave
  rw [sq_abs, norm_smul, mul_pow, Complex.sq_norm, Complex.normSq_add,
    Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, map_one (starRingEnd ℂ), mul_one,
    Complex.exp_ofReal_mul_I_re, Real.cos_two_mul]
  norm_num
  ring

theorem char_step (h : IsLaw b μ) (hb : 1 < b) (t : ℝ) :
    charFun μ (b*t) = charFun μ t * ((2:ℝ)⁻¹ • (Complex.exp (t * Complex.I) + 1)) := by
  have hp : 0 < b := by linarith
  have h0 : μ.map (fun x => x / b) = μ.map (b⁻¹ * ·) := by
    congr 1
    ext x
    rw [div_eq_inv_mul]
  have h1 : μ.map (fun x => (x+1) / b) = (μ.map (1 + ·)).map (b⁻¹ * ·) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    ext x
    simp only [Function.comp_apply, div_eq_inv_mul, add_comm x]
  calc
    charFun μ (b*t) = charFun (stepMeasure b μ) (b*t) :=
      congrArg (fun ν => charFun ν (b*t)) h
    _ = _ := by
      rw [stepMeasure, half_char, h0, h1, charFun_map_mul, charFun_map_mul,
        inv_mul_cancel_left₀ hp.ne', charFun_map_const_add,
        Real.inner_apply, one_mul, mul_smul_comm, mul_add, mul_one, add_comm]

theorem decays_part (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Tendsto (fun t : ℝ => charFun (part μ) (2*π*t)) (cocompact ℝ) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => -t) (cocompact ℝ) (cocompact ℝ) := by
    rw [cocompact_eq_atBot_atTop]
    exact tendsto_sup.mpr ⟨tendsto_neg_atBot_atTop.mono_right le_sup_right,
      tendsto_neg_atTop_atBot.mono_right le_sup_left⟩
  let f (x : ℝ) : ℂ := ((μ.rnDeriv volume x).toReal : ℂ)
  refine ((Real.tendsto_integral_exp_smul_cocompact f).comp ht).congr ?_
  intro t
  rw [charFun_apply_real, part, integral_withDensity_eq_integral_toReal_smul
    (Measure.measurable_rnDeriv μ volume) (Measure.rnDeriv_lt_top μ volume)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Circle.smul_def, Real.fourierChar_apply, f, smul_eq_mul, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_neg]
  rw [mul_comm (↑(μ.rnDeriv volume x).toReal : ℂ)]
  congr 2
  ring

def IsLaw.decay (h : IsLaw b μ) (hb : 1 < b) (hn : part μ ≠ 0) : Decay b where
  F t := ‖charFun (part μ) (2*π*t)‖ / (part μ).real univ
  zero := by
    have hm : (part μ).real univ ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨mt Measure.measure_univ_eq_zero.mp hn, measure_ne_top _ _⟩
    rw [mul_zero, charFun_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg,
      div_self hm]
  cont := by
    have hc := continuous_charFun (μ := part μ)
    fun_prop
  step t := by
    rw [show 2*π*(b*t) = b*(2*(π*t)) by ring, char_step (h.part_law hb) hb, norm_mul,
      half_norm, mul_assoc 2 π, div_mul_eq_mul_div]
  vanish t ht := by
    have ha : Tendsto (fun n : ℕ => b^n*t) atTop (cocompact ℝ) := by
      rw [cocompact_eq_atBot_atTop]
      have he := tendsto_pow_atTop_atTop_of_one_lt hb
      rcases lt_or_gt_of_ne ht with hn | hp
      · exact (he.atTop_mul_const_of_neg hn).mono_right le_sup_left
      · exact (he.atTop_mul_const hp).mono_right le_sup_right
    simpa using (((decays_part μ).comp ha).norm.div_const ((part μ).real univ))

end Kempton
