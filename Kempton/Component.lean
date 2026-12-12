module

public import Kempton.Distribution
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! # The absolutely continuous component is invariant -/

@[expose] public section
noncomputable section
namespace Kempton

open MeasureTheory Set
open scoped ENNReal

def part (μ : Measure ℝ) := volume.withDensity (μ.rnDeriv volume)

instance finite_part (μ : Measure ℝ) [IsFiniteMeasure μ] : IsFiniteMeasure (part μ) :=
  isFiniteMeasure_of_le μ (Measure.withDensity_rnDeriv_le _ _)

variable {b : ℝ} {μ ν : Measure ℝ}

private theorem part_maximal (μ : Measure ℝ) [IsFiniteMeasure μ]
    (h : ν ≤ μ) (ha : ν ≪ volume) : ν ≤ part μ := by
  obtain ⟨s, hs, h0, h1⟩ := Measure.mutuallySingular_singularPart μ volume
  have hn : ν sᶜ = 0 := ha h1
  refine Measure.le_iff.mpr ?_
  intro t _
  have hz := measure_mono_null (inter_subset_right (s := t) (t := sᶜ)) hn
  calc
    ν t = ν (t ∩ s ∪ t ∩ sᶜ) := by rw [inter_union_compl]
    _ ≤ ν (t ∩ s) + ν (t ∩ sᶜ) := measure_union_le _ _
    _ ≤ μ (t ∩ s) := by rw [hz, add_zero]; exact h _
    _ = part μ (t ∩ s) := by
      conv_lhs => rw [μ.haveLebesgueDecomposition_add volume]
      rw [Measure.add_apply, measure_mono_null inter_subset_right h0, zero_add]
      rfl
    _ ≤ part μ t := measure_mono inter_subset_left

lemma step_mono (b : ℝ) (h : ν ≤ μ) : stepMeasure b ν ≤ stepMeasure b μ := by
  unfold stepMeasure
  apply add_le_add
  · exact smul_le_smul_left _ (Measure.map_mono h (by fun_prop))
  · exact smul_le_smul_left _ (Measure.map_mono h (by fun_prop))

lemma step_ac (hb : 1 < b) (ha : ν ≪ volume) : stepMeasure b ν ≪ volume := by
  have hp : 0 < b := by linarith
  have div_ac (m : Measure ℝ) (hm : m ≪ volume) : m.map (fun x => x / b) ≪ volume := by
    simp only [div_eq_mul_inv]
    refine (hm.map (by fun_prop)).trans ?_
    rw [Real.map_volume_mul_right (inv_ne_zero hp.ne')]
    exact Measure.AbsolutelyContinuous.rfl.smul_left _
  have h2 : ν.map (fun x => (x+1) / b) ≪ volume := by
    have he : ν.map (fun x => (x+1) / b) = (ν.map (fun x => x+1)).map (fun x => x/b) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    rw [he]
    apply div_ac
    have hm := ha.map (show Measurable (fun x : ℝ => x + 1) by fun_prop)
    rwa [(measurePreserving_add_right (volume : Measure ℝ) 1).map_eq] at hm
  refine Measure.AbsolutelyContinuous.mk (fun s _ h => ?_)
  rw [stepMeasure, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    div_ac ν ha h, h2 h, smul_zero, add_zero]

lemma step_total (b : ℝ) (μ : Measure ℝ) : stepMeasure b μ univ = μ univ := by
  rw [stepMeasure, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.map_apply (by fun_prop) MeasurableSet.univ,
    Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, preimage_univ,
    smul_eq_mul, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

theorem IsLaw.part_law [IsFiniteMeasure μ] (h : IsLaw b μ) (hb : 1 < b) : IsLaw b (part μ) := by
  have hh := step_mono b (show part μ ≤ μ from Measure.withDensity_rnDeriv_le _ _)
  have hl : stepMeasure b (part μ) ≤ μ := hh.trans_eq (show μ = stepMeasure b μ from h).symm
  have hm := part_maximal μ hl (step_ac hb (withDensity_absolutelyContinuous _ _))
  have : IsFiniteMeasure (stepMeasure b (part μ)) := isFiniteMeasure_of_le _ hm
  exact (Measure.eq_of_le_of_measure_univ_eq hm (step_total b _)).symm

end Kempton
