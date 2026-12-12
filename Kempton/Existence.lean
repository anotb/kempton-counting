module

public import Kempton.Modulus
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Existence and uniqueness of the law in Kempton's convention -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section
namespace Kempton

private def digit (x : ℝ) : ℝ := if x < 1 / 2 then 0 else 1
private def shift (x : ℝ) : ℝ := 2 * x - digit x

private def code (b x : ℝ) : ℝ :=
   b⁻¹ * ∑' n : ℕ, (b⁻¹)^n * digit (shift^[n] x)

private theorem measurable_code (b : ℝ) : Measurable (code b) := by
  have hd : Measurable digit :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const
  have hs : Measurable shift := (measurable_const_mul (2 : ℝ)).sub hd
  exact measurable_const.mul (Measurable.tsum fun n => measurable_const.mul (hd.comp (hs.iterate n)))

private theorem code_step {b : ℝ} (hb : 1 < b) (x : ℝ) :
    code b x = (code b (shift x) + digit x) / b := by
  have hp : 0 < b := by linarith
  have h : Summable (fun n : ℕ => (b⁻¹)^n * digit (shift^[n] x)) := by
    apply Summable.of_nonneg_of_le _ _ (summable_geometric_of_lt_one
      (r := b⁻¹) (by positivity) (inv_lt_one_of_one_lt₀ hb))
    · intro n
      exact mul_nonneg (pow_nonneg (by positivity) _) (by unfold digit; split <;> norm_num)
    · intro n
      exact mul_le_of_le_one_right (pow_nonneg (by positivity) _) (by unfold digit; split <;> norm_num)
  unfold code
  rw [h.tsum_eq_zero_add, pow_zero, one_mul, Function.iterate_zero_apply,
    div_eq_inv_mul, add_comm _ (digit x), ← tsum_mul_left]
  congr 2
  apply tsum_congr
  intro n
  rw [pow_succ', Function.iterate_succ_apply, mul_assoc]

private theorem double_map (a : ℝ) (s : Set ℝ)
    (hp : (fun x : ℝ => 2 * x - a) ⁻¹' Ico 0 1 = s) :
    (volume.restrict s).map (fun x : ℝ => 2 * x - a) =
      (2 : ℝ≥0∞)⁻¹ • volume.restrict (Ico (0 : ℝ) 1) := by
  have hm : (volume : Measure ℝ).map (fun x => 2 * x - a) =
      (2 : ℝ≥0∞)⁻¹ • volume := by
    change (volume : Measure ℝ).map ((fun x => x - a) ∘ (fun x => 2 * x)) = _
    rw [← Measure.map_map (measurable_sub_const a) (measurable_const_mul (2 : ℝ)),
      Real.map_volume_mul_left (by norm_num : (2 : ℝ) ≠ 0),
      Measure.map_smul _ (measurable_sub_const a).aemeasurable, map_sub_right_eq_self,
      abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹),
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
  rw [← hp, ← Measure.restrict_map ((measurable_const_mul (2 : ℝ)).sub_const a)
    measurableSet_Ico, hm, Measure.restrict_smul]

private theorem code_branch {b : ℝ} (hb : 1 < b) (a : ℝ) (s : Set ℝ) (hs : MeasurableSet s)
    (hp : (fun x : ℝ => 2 * x - a) ⁻¹' Ico 0 1 = s)
    (hd : ∀ x ∈ s, digit x = a) :
    (volume.restrict s).map (code b) = (2 : ℝ≥0∞)⁻¹ •
      ((volume.restrict (Ico (0 : ℝ) 1)).map (code b)).map (fun y => (y+a) / b) := by
  let f := fun x : ℝ => 2 * x - a
  let g := fun y : ℝ => (y+a) / b
  have hf : Measurable f := (measurable_const_mul (2 : ℝ)).sub_const a
  have hg : Measurable g := by unfold g; fun_prop
  calc
    _ = (volume.restrict s).map ((g ∘ code b) ∘ f) := by
      apply Measure.map_congr
      apply ae_restrict_of_forall_mem hs
      intro x hx
      rw [code_step hb x]
      simp only [shift, hd x hx, Function.comp_apply, f, g]
    _ = ((volume.restrict s).map f).map (g ∘ code b) :=
      (Measure.map_map (hg.comp (measurable_code b)) hf).symm
    _ = _ := by
      unfold f
      rw [double_map a s hp, Measure.map_smul _ (hg.comp (measurable_code b)).aemeasurable,
        ← Measure.map_map hg (measurable_code b)]

/-- The image of uniform volume on [0,1) under the digit series is a probability
measure satisfying the fair Bernoulli convolution equation with first term D₁/b. -/
theorem invariant_exists {b : ℝ} (hb : 1 < b) : ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ IsLaw b μ := by
  have : IsProbabilityMeasure (volume.restrict (Ico (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]⟩
  refine ⟨(volume.restrict (Ico (0 : ℝ) 1)).map (code b), inferInstance, ?_⟩
  have split : volume.restrict (Ico (0 : ℝ) 1) =
      volume.restrict (Ico (0 : ℝ) (1 / 2)) + volume.restrict (Ico (1 / 2 : ℝ) 1) := by
    rw [← Ico_union_Ico_eq_Ico (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1), Measure.restrict_union Ico_disjoint_Ico_same measurableSet_Ico]
  have hp₀ : (fun x : ℝ => 2 * x - 0) ⁻¹' Ico 0 1 = Ico 0 (1 / 2) := by
    ext x
    simp only [mem_preimage, mem_Ico]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hp₁ : (fun x : ℝ => 2 * x - 1) ⁻¹' Ico 0 1 = Ico (1 / 2) 1 := by
    ext x
    simp only [mem_preimage, mem_Ico]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have left := code_branch hb 0 _ measurableSet_Ico hp₀ (fun _ hx => ite_eq_left hx.2)
  have right := code_branch hb 1 _ measurableSet_Ico hp₁ (fun _ hx => ite_eq_right (not_lt.mpr hx.1))
  simp only [add_zero] at left
  unfold IsLaw stepMeasure
  rw [← left, ← right, ← Measure.map_add _ _ (measurable_code b), ← split]

theorem invariant_unique {b : ℝ} (hb : 1 < b) (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsLaw b μ) (hν : IsLaw b ν) : μ = ν := by
  apply Measure.ext_of_charFun
  funext t
  let g (x : ℝ) := ‖charFun μ x - charFun ν x‖
  have hp : 0 < b := by linarith
  have step (x : ℝ) : g (b*x) ≤ g x := by
    unfold g
    rw [char_step hμ hb x, char_step hν hb x, ← sub_mul, norm_mul]
    apply mul_le_of_le_one_right (norm_nonneg _)
    rw [norm_smul]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans
    rw [Complex.norm_exp_ofReal_mul_I, norm_one]
    norm_num
  have it (n : ℕ) : g t ≤ g (t / b^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans ?_
      have he := step (t / b^(n+1))
      rwa [show b * (t / b^(n+1)) = t / b^n by rw [pow_succ]; field_simp] at he
  have hg : Continuous g := (continuous_charFun.sub continuous_charFun).norm
  have ht : Tendsto (fun n : ℕ => t / b^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hb)
  have he : g t ≤ g 0 := le_of_tendsto_of_tendsto tendsto_const_nhds
    ((hg.tendsto 0).comp ht) (Eventually.of_forall it)
  have hz : g 0 = 0 := by simp [g]
  rw [hz] at he
  exact sub_eq_zero.mp (norm_le_zero_iff.mp he)

theorem exists_unique_law {b : ℝ} (hb : 1 < b) :
    ∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧ IsLaw b μ := by
  obtain ⟨μ, hμ, h⟩ := invariant_exists hb
  refine ⟨μ, ⟨hμ,h⟩, ?_⟩
  rintro ν ⟨hν, hν'⟩
  exact invariant_unique hb ν μ hν' h

end Kempton
