module

public import Kempton.Admissible
public import Kempton.Component

/-! # Copies of a positive set inside every cylinder -/

@[expose] public section
noncomputable section
namespace Kempton
open MeasureTheory Set Filter ProbabilityTheory Metric
open scoped Topology ENNReal

variable {b x : ℝ} {μ : Measure ℝ}

theorem IsLaw.branch (h : IsLaw b μ) (i : Fin 2) :
    μ.map (fun y => (y + i.val)/b) ≪ μ := by
  refine Measure.AbsolutelyContinuous.mk ?_
  intro s _ hs
  have hz : stepMeasure b μ s = 0 := (congrArg (fun ν : Measure ℝ => ν s)
    (show μ = stepMeasure b μ from h)).symm.trans hs
  rw [stepMeasure, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    add_eq_zero] at hz
  simp only [smul_eq_mul, mul_eq_zero] at hz
  have he : (2 : ℝ≥0∞)⁻¹ ≠ 0 := by simp
  fin_cases i
  · simpa using hz.1.resolve_left he
  · simpa using hz.2.resolve_left he

theorem IsLaw.copy (h : IsLaw b μ) (hb : 1 < b) (hb' : b < 2)
    (hx : x ∈ hull b) (n : ℕ) :
    ∃ r ∈ hull b, μ.map (fun y => x + (y-r)/b^n) ≪ μ := by
  induction n generalizing x with
  | zero =>
    refine ⟨x,hx,?_⟩
    rw [show (fun y : ℝ => x + (y-x) / b^0) = id by ext; simp, Measure.map_id]
  | succ n ih =>
    obtain ⟨r,hr,hrm⟩ := ih (move_mem hb hb' hx)
    refine ⟨r,hr,?_⟩
    let g (z : ℝ) := (z + (chooseBit b x).val)/b
    have hg : Measurable g := by unfold g; fun_prop
    have hm : (μ.map (fun y => move b x + (y-r)/b^n)).map g ≪ μ :=
      (hrm.map hg).trans (h.branch (chooseBit b x))
    have hp : 0 < b := by linarith
    rw [Measure.map_map hg (by fun_prop),
      show g ∘ (fun y => move b x + (y-r)/b^n) = (fun y => x + (y-r)/b^(n+1)) by
        ext y; simp only [g, Function.comp_apply, move, pow_succ]; field_simp; ring] at hm
    exact hm

def coreSet (b : ℝ) (μ : Measure ℝ) :=
  Ioc (-1) (lengthI b) ∩ {y | 0 < μ.rnDeriv volume y}

theorem core_measurable (b : ℝ) (μ : Measure ℝ) : MeasurableSet (coreSet b μ) :=
  measurableSet_Ioc.inter (measurableSet_lt measurable_const (Measure.measurable_rnDeriv _ _))

theorem IsLaw.core_full [IsProbabilityMeasure μ] (h : IsLaw b μ) (hb : 1 < b) (ha : μ ≪ volume) :
    ∀ᵐ z ∂μ, z ∈ coreSet b μ := by
  have hF := h.stationary hb
  have hlo : μ (Iic (-1)) = 0 := by
    rw [← ofReal_cdf, hF.left _ (by norm_num), ENNReal.ofReal_zero]
  have hhi : μ (Iic (lengthI b)) = 1 := by
    rw [← ofReal_cdf, lengthI, hF.right _ le_rfl, ENNReal.ofReal_one]
  have ha' : ∀ᵐ z ∂μ, -1 < z := by
    rw [ae_iff]; simpa only [not_lt, Iic] using hlo
  have hb' : ∀ᵐ z ∂μ, z ≤ lengthI b := by
    rw [ae_iff]
    change μ (Iic (lengthI b))ᶜ = 0
    rw [measure_compl measurableSet_Iic (measure_ne_top _ _), hhi, measure_univ, tsub_self]
  filter_upwards [ha',hb',Measure.rnDeriv_pos ha] with z hz hy hd
  exact ⟨⟨hz,hy⟩,hd⟩

theorem affine_volume (s : Set ℝ) (x r d : ℝ) (hd : 0 < d) :
    volume ((fun y => x + (y-r)/d) ⁻¹' s) = ENNReal.ofReal d * volume s := by
  have eq : (fun y => x + (y-r)/d) ⁻¹' s =
      (fun y => y + (-r)) ⁻¹' ((fun y => y * d⁻¹) ⁻¹' ((fun y => x+y) ⁻¹' s)) := by
    ext y
    simp only [mem_preimage, sub_eq_add_neg, div_eq_mul_inv]
  rw [eq, measure_preimage_add_right, Real.volume_preimage_mul_right (inv_ne_zero hd.ne'),
    inv_inv, abs_of_pos hd, measure_preimage_add]

end Kempton
