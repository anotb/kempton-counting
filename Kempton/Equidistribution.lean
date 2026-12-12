module

public import Kempton.Counting
public import Kempton.Positive
public import Kempton.Uniform

/-! # Equidistribution of all admissible remainders -/

@[expose] public section
noncomputable section
namespace Kempton
open MeasureTheory Filter Set
open scoped Topology

variable {b : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Each admissible word has equal weight, even when several words give the
same numerical residue. The ratio is used on intervals inside the hull. -/
def proportion (b x : ℝ) (n : ℕ) (u v : ℝ) : ℝ :=
  (count b x u v n : ℝ) / count b x 0 (lengthI b) n

/-- The conjecture following Theorem 5.3 in Kempton (2016), in the stronger
form of convergence uniformly over all closed subintervals of the hull. -/
theorem remainders (hb : 1 < b) (hb' : b < 2) (h : IsLaw b μ) (ha : μ ≪ volume) :
    ∀ᵐ x ∂volume.restrict (hull b), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ u v, 0 ≤ u → u ≤ v → v ≤ lengthI b →
        |proportion b x n u v - (b-1)*(v-u)| < ε := by
  apply (ae_restrict_iff' (show MeasurableSet (hull b) from measurableSet_Icc)).mpr
  filter_upwards [positive_ae h hb hb' ha, local_limit hb hb' h] with x hx ht
  intro hi ε he
  have hpos := hx hi
  have hp : 0 < b := by linarith
  have hz := length_pos hb
  have hd : 0 < b-1 := by linarith
  apply uniform_intervals hd _ _ _ _ _ he
  · intro n u v
    unfold proportion
    positivity
  · intro n u v u' v' hu hv
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (count_mono b x hu hv n))
      (Nat.cast_nonneg _)
  · intro u v huv
    have den := ht 0 (lengthI b) hz.le
    rw [sub_zero] at den
    have hl := (ht u v huv).div den (mul_pos hpos hz).ne'
    have heq : (v-u) / lengthI b = (b-1)*(v-u) := by
      unfold lengthI
      rw [div_eq_mul_inv, one_div, inv_inv, mul_comm]
    rw [mul_div_mul_left _ _ hpos.ne', heq] at hl
    refine hl.congr (fun n => ?_)
    exact mul_div_mul_left _ _ (by positivity : (b/2)^n ≠ 0)

end Kempton
