module

public import Kempton.Equidistribution
public import Kempton.Existence

/-! # Counting binary expansions and equidistribution of the remainders -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Kempton

/-- Number of binary words whose remainder is in [u,v]. A word w contributes
b^n (x − ∑ᵢ wᵢ / b^(i+1)), with indices i starting at zero. Coincident
values from different words are counted separately. -/
def prefixCount (b x u v : ℝ) (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun w : Fin n → Fin 2 =>
    b^n * (x - ∑ i : Fin n, (w i).val / b^(i.val+1)) ∈ Icc u v)).card

theorem prefixCount_eq {b : ℝ} (hb : 1 < b) (x u v : ℝ) (n : ℕ) :
    prefixCount b x u v n = count b x u v n := by
  classical
  unfold prefixCount count
  simp only [residue_expansion hb]

private theorem has_prefix {b : ℝ} (hb : 1 < b) (hb' : b < 2)
    (n : ℕ) {x : ℝ} (hx : x ∈ hull b) :
    ∃ w : Fin n → Fin 2, residue b x w ∈ hull b := by
  induction n generalizing x with
  | zero =>
    refine ⟨fun _ => 0, ?_⟩
    simpa [residue, value] using hx
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih (move_mem hb hb' hx)
    refine ⟨Fin.cons (chooseBit b x) w, ?_⟩
    have he : residue b x (Fin.cons (chooseBit b x) w : Fin (n+1) → Fin 2) =
        residue b (move b x) w := by
      rw [residue, residue, value_cons, move, pow_succ]
      ring
    rwa [he]

/-- The denominator in the empirical distribution is positive at every
level, including both endpoints of the interval. -/
theorem positive_count {b x : ℝ} (hb : 1 < b) (hb' : b < 2)
    (hx : x ∈ Icc 0 (1/(b-1))) (n : ℕ) : 0 < prefixCount b x 0 (1/(b-1)) n := by
  obtain ⟨w,hw⟩ := has_prefix hb hb' n hx
  rw [prefixCount_eq hb]
  exact Finset.card_pos.mpr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ w,hw⟩⟩

/-- The probability law of the sum of independent fair binary digits with
weights 1/b, 1/b², ... is characterized by the two-branch equation. -/
theorem binary_law (b : ℝ) (hb : 1 < b) :
    ∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧ IsLaw b μ := by
  exact exists_unique_law hb

/-- For each base, at Lebesgue almost every center, the rescaled counts on
all bounded closed intervals converge to their length times the density of
the absolutely continuous part. -/
theorem interval_counts (b : ℝ) (hb : 1 < b) (hb' : b < 2)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : IsLaw b μ) :
    ∀ᵐ x : ℝ, ∀ u v : ℝ, u ≤ v →
      Tendsto (fun n : ℕ => (b/2)^n * (prefixCount b x u v n : ℝ)) atTop
        (𝓝 ((μ.rnDeriv volume x).toReal * (v-u))) := by
  simpa only [prefixCount_eq hb] using local_limit hb hb' h

/-- Kempton's Conjecture 1. On the full remainder interval the count is
the number of prefixes that can be completed to an expansion. The limiting
density is zero almost everywhere for a singular law. -/
theorem prefix_limit (b : ℝ) (hb : 1 < b) (hb' : b < 2)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : IsLaw b μ) :
    ∀ᵐ x : ℝ, Tendsto (fun n : ℕ =>
      (b-1) * (b/2)^n * (prefixCount b x 0 (1/(b-1)) n : ℝ)) atTop
      (𝓝 (μ.rnDeriv volume x).toReal) := by
  simpa only [prefixCount_eq hb] using kempton_conjecture_one hb hb' h

/-- When the law is absolutely continuous, give each admissible word equal
weight. For almost every center in [0,1/(b−1)], the fraction of remainders
in [u,v] tends to (b−1)(v−u), uniformly over all closed subintervals.
The base and center are fixed before taking the limit. -/
theorem uniform_remainders (b : ℝ) (hb : 1 < b) (hb' : b < 2)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : IsLaw b μ) (ha : μ ≪ volume) :
    ∀ᵐ x ∂volume.restrict (Icc 0 (1/(b-1))), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1/(b-1) →
        |(prefixCount b x u v n : ℝ) / (prefixCount b x 0 (1/(b-1)) n : ℝ)
          - (b-1)*(v-u)| < ε := by
  simpa only [prefixCount_eq hb, proportion, hull, lengthI] using remainders hb hb' h ha

end Kempton
