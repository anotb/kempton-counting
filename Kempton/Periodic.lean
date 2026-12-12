module

public import Kempton.Trail
public import Kempton.Damping
public import Mathlib.Analysis.Fourier.AddCircle

/-! # Positivity and divisibility by finite translation averages on a circle -/

@[expose] public section
noncomputable section

namespace Kempton
open MeasureTheory AddCircle Filter
open scoped Topology Real

variable {P a b : ℝ} [Fact (0 < P)] {f : ℝ → ℝ}

def circleFun (h : Function.Periodic f P) (x : AddCircle P) : ℂ :=
  h.lift x

def coef (h : Function.Periodic f P) (l : ℤ) : ℂ := fourierCoeff (circleFun h) l

omit [Fact (0 < P)] in
theorem circle_cont (h : Function.Periodic f P) (hc : Continuous f) :
    Continuous (circleFun h) := by
  exact Complex.continuous_ofReal.comp (continuous_coinduced_dom.mpr hc : Continuous h.lift)

private theorem translate_coeff (g : AddCircle P → ℂ) (a : AddCircle P) (l : ℤ) :
    fourierCoeff (fun x => g (x - a)) l = fourier (-l) a * fourierCoeff g l := by
  unfold fourierCoeff
  rw [← integral_add_right_eq_self (fun x : AddCircle P => fourier (-l) x • g (x-a)) a,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [add_sub_cancel_right, smul_eq_mul, fourier_apply, smul_add, toCircle_add,
    Circle.coe_mul]
  ring

private theorem coef_avg (h : Function.Periodic f P) (hc : Continuous f) (a : ℝ) (l : ℤ) :
    coef (avg_periodic (a := a) h) l =
      (1 + fourier (-l) (a : AddCircle P)) / 2 * coef h l := by
  let g := circleFun h
  let q := fun x : AddCircle P => g (x - a)
  have hg : Continuous g := circle_cont h hc
  have hq : Continuous q := hg.comp (continuous_id.sub continuous_const)
  have he : circleFun (avg_periodic (a := a) h) = (2 : ℂ)⁻¹ • (g + q) := by
    ext1 x
    induction x using QuotientAddGroup.induction_on with
    | _ x =>
      change ((avg a f x : ℝ) : ℂ) = (2 : ℂ)⁻¹ * (g x + g ((x : AddCircle P) - a))
      rw [← QuotientAddGroup.mk_sub]
      change ((avg a f x : ℝ) : ℂ) = (2 : ℂ)⁻¹ * ((f x : ℂ) + (f (x-a) : ℂ))
      unfold avg
      push_cast
      ring
  have hgi : Integrable g haarAddCircle :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hqi : Integrable q haarAddCircle :=
    hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold coef
  rw [he, fourierCoeff.const_smul, fourierCoeff.add hgi hqi, Pi.add_apply, smul_eq_mul]
  change _ * (fourierCoeff g l + fourierCoeff (fun x : AddCircle P => g (x-a)) l) =
    _ * fourierCoeff g l
  rw [translate_coeff]
  ring

omit [Fact (0 < P)] in
private theorem coeff_wave (a : ℝ) (l : ℤ) :
    ‖(1 + fourier (-l) (a : AddCircle P)) / 2‖ = wave (a * (l/P)) := by
  let u := π * (a * (l / P))
  have he : fourier (-l) (a : AddCircle P) =
      Complex.exp (↑(2 * (-u)) * Complex.I) := by
    rw [fourier_coe_apply]
    unfold u
    push_cast
    congr 1
    ring
  rw [he, norm_div, Complex.norm_ofNat]
  apply (sq_eq_sq₀ (by positivity) (wave_nonneg _)).mp
  unfold wave
  rw [div_pow, sq_abs, Complex.sq_norm, Complex.normSq_add, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, norm_one]
  simp only [one_mul, Complex.conj_re, Complex.exp_ofReal_mul_I_re, Real.cos_two_mul, Real.cos_neg]
  unfold u
  ring

theorem coef_trail (h : Function.Periodic f P) (hc : Continuous f) (l : ℤ) (n : ℕ) :
    ‖coef (trail_periodic (b := b) h n) l‖ = walk b (l/P) n * ‖coef h l‖ := by
  induction n with
  | zero => rw [walk_zero, one_mul]; rfl
  | succ n ih =>
    change ‖coef (avg_periodic (a := b^n) (trail_periodic (b := b) h n)) l‖ = _
    rw [walk_succ]
    rw [coef_avg (trail_periodic h n) (trail_cont hc n), norm_mul, coeff_wave, ih]
    ring

private theorem coef_bd (h : Function.Periodic f P) (hf : ∀ x, 0 ≤ f x) (l : ℤ) :
    ‖coef h l‖ ≤ ‖coef h 0‖ := by
  have hpos (x : AddCircle P) : 0 ≤ h.lift x := by
    induction x using QuotientAddGroup.induction_on with
    | _ x => exact hf x
  have he : coef h 0 = ↑(∫ x, h.lift x ∂haarAddCircle) := by
    simp only [coef, fourierCoeff, neg_zero, fourier_zero, one_smul, circleFun,
      integral_complex_ofReal]
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg hpos)]
  apply le_trans (norm_integral_le_integral_norm _)
  exact le_of_eq (integral_congr_ae (Filter.Eventually.of_forall (fun x => by
    simp only [norm_smul, fourier_apply, Circle.norm_coe, one_mul, circleFun, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (hpos x)])))

private theorem const_of_zero (h : Function.Periodic f P) (hf : Continuous f)
    (hz : ∀ l : ℤ, l ≠ 0 → coef h l = 0) (x : ℝ) : f x = f 0 := by
  let g : C(AddCircle P, ℂ) := ⟨circleFun h, circle_cont h hf⟩
  have H (l : ℤ) (hl : l ≠ 0) : fourierCoeff g l = 0 := hz l hl
  have hs : Summable (fourierCoeff g) := summable_of_ne_finset_zero (s := {0})
    (by intro l hl; exact H l (by simpa using hl))
  have hv (y : ℝ) : (f y : ℂ) = fourierCoeff g 0 := by
    have hc := has_pointwise_sum_fourier_series_of_summable hs (y : AddCircle P)
    have hh := hasSum_single (f := fun l => fourierCoeff g l • fourier l (y : AddCircle P))
      (0:ℤ) (fun l hl => by rw [H l hl, zero_smul])
    have hh' := hc.unique hh
    rw [fourier_zero, smul_eq_mul, mul_one] at hh'
    exact hh'
  exact Complex.ofReal_injective ((hv x).trans (hv 0).symm)

/-- A periodic nonnegative function divisible by every finite binary orbit
average on its circle must be constant. -/
theorem periodic_constant (h : Function.Periodic f P) (hf : Continuous f)
    (hb : 1 < b) (hb' : b < 2) (d : Decay b) {k : ℕ} (hP : P = 2 / b^k)
    (fac : ∀ n : ℕ, ∃ g, Function.Periodic g P ∧ Continuous g ∧
      (∀ y, 0 ≤ g y) ∧ f = trail b n g) (x : ℝ) : f x = f 0 := by
  apply const_of_zero h hf _ x
  intro l hl
  have bd (n : ℕ) : ‖coef h l‖ ≤ walk b (l/P) n * ‖coef h 0‖ := by
    obtain ⟨g,hg,hgc,hpos,he⟩ := fac n
    subst f
    have hz := coef_trail (b := b) hg hgc 0 n
    have hw : walk b ((↑(0:ℤ) : ℝ) / P) n = 1 := by simp [walk, wave]
    rw [hw, one_mul] at hz
    rw [hz, coef_trail hg hgc l n]
    exact mul_le_mul_of_nonneg_left (coef_bd hg hpos l) (walk_nonneg _ _ _)
  have he : 2 * ((l : ℝ)/P) = b^k*l := by rw [hP]; field_simp
  have hv := (d.damped hb hb' hl he).mul_const ‖coef h 0‖
  rw [zero_mul] at hv
  exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds hv
    (Eventually.of_forall bd))

end Kempton
