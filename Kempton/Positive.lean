module

public import Kempton.Cylinders
public import Mathlib.MeasureTheory.Covering.Besicovitch

/-! # Positivity on the whole interval in the absolutely continuous case -/

@[expose] public section
noncomputable section
namespace Kempton

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology
variable {b x : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

lemma core_pos (h : IsLaw b μ) (hb : 1 < b) (ha : μ ≪ volume) :
    0 < volume (coreSet b μ) := by
  by_contra! hz
  have hv : μ (coreSet b μ) = 0 := ha (nonpos_iff_eq_zero.mp hz)
  obtain ⟨z,hz,hz'⟩ := ((h.core_full hb ha).and (measure_eq_zero_iff_ae_notMem.mp hv)).exists
  exact hz' hz

lemma core_inside (h : IsLaw b μ) (hb : 1 < b) (hb' : b < 2) (ha : μ ≪ volume)
    (hx : x ∈ hull b) (n : ℕ) :
    volume (coreSet b μ) ≤ ENNReal.ofReal (b^n) *
      volume (coreSet b μ ∩ closedBall x ((lengthI b+1)/b^n)) := by
  have hp : 0 < b := by linarith
  have hn : 0 < b^n := pow_pos hp _
  obtain ⟨r,hr,hrm⟩ := h.copy hb hb' hx n
  have hm : ∀ᵐ y ∂μ, x + (y-r)/b^n ∈ coreSet b μ :=
    ae_of_ae_map (by fun_prop) (hrm.ae_le (h.core_full hb ha))
  have hc := (ae_withDensity_iff (Measure.measurable_rnDeriv μ volume)
    (p := fun y => x + (y-r)/b^n ∈ coreSet b μ)).mp
    (by rw [Measure.withDensity_rnDeriv_eq _ _ ha]; exact hm)
  rw [← affine_volume _ x r _ hn]
  apply measure_mono_ae
  filter_upwards [hc] with y hy
  intro gy
  refine ⟨hy gy.2.ne', ?_⟩
  rw [mem_closedBall, Real.dist_eq, add_sub_cancel_left, abs_div, abs_of_pos hn]
  apply div_le_div_of_nonneg_right _ hn.le
  exact abs_le.mpr ⟨by linarith [gy.1.1, hr.2], by linarith [gy.1.2, hr.1]⟩


private lemma ratio_lower (h : IsLaw b μ) (hb : 1 < b) (hb' : b < 2) (ha : μ ≪ volume)
    (hx : x ∈ hull b) (n : ℕ) :
    volume (coreSet b μ) / ENNReal.ofReal (2*(lengthI b+1)) ≤
    volume (coreSet b μ ∩ closedBall x (radius b n)) / volume (closedBall x (radius b n)) := by
  have hp : 0 < b := by linarith
  have hh := length_pos hb
  have hr := radius_pos hb n
  have he : ENNReal.ofReal (2 * (lengthI b + 1)) =
      volume (closedBall x (radius b n)) * ENNReal.ofReal (b^n) := by
    rw [Real.volume_closedBall, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    change _ = 2 * ((lengthI b + 1) / b^n) * b^n
    field_simp
  rw [ENNReal.div_le_iff (by positivity) ENNReal.ofReal_ne_top, he, ← mul_assoc,
    ENNReal.div_mul_cancel (by rw [Real.volume_closedBall]; positivity)
      (by rw [Real.volume_closedBall]; exact ENNReal.ofReal_ne_top), mul_comm]
  exact core_inside h hb hb' ha hx n

theorem positive_ae (h : IsLaw b μ) (hb : 1 < b) (hb' : b < 2) (ha : μ ≪ volume) :
    ∀ᵐ x : ℝ, x ∈ hull b → 0 < (μ.rnDeriv volume x).toReal := by
  have ht : Tendsto (radius b) atTop (𝓝[>] 0) :=
    by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · exact radius_limit hb
      · exact Eventually.of_forall (radius_pos hb)
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet
    (volume : Measure ℝ) (core_measurable b μ), Measure.rnDeriv_ne_top μ volume] with x hx ht'
  intro hy
  have hpos : x ∈ coreSet b μ := by
    by_contra hz
    have hl := hx.comp ht
    rw [Set.indicator_of_notMem hz] at hl
    have hh := ge_of_tendsto hl (Eventually.of_forall (ratio_lower h hb hb' ha hy))
    exact (not_lt_of_ge hh) (ENNReal.div_pos (core_pos h hb ha).ne' ENNReal.ofReal_ne_top)
  exact ENNReal.toReal_pos hpos.2.ne' ht'

end Kempton
