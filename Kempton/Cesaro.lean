module

public import Kempton.Trail
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp

/-! # Periodizing a nonnegative factor -/

@[expose] public section
noncomputable section

namespace Kempton
open Filter
open scoped Topology

lemma ultralimit_Icc (l : Ultrafilter ℕ) (f : ℕ → ℝ) (u v : ℝ)
    (h : ∀ᶠ n in (l : Filter ℕ), f n ∈ Set.Icc u v) :
    ∃ a, a ∈ Set.Icc u v ∧ Tendsto f l (𝓝 a) := by
  exact isCompact_Icc.ultrafilter_le_nhds' (l.map f) h

lemma tendsto_trail {l : Filter ℕ} {F : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ x, Tendsto (fun n => F n x) l (𝓝 (g x))) (b : ℝ) (m : ℕ) (x : ℝ) :
    Tendsto (fun n => trail b m (F n) x) l (𝓝 (trail b m g x)) := by
  induction m generalizing x with
  | zero => exact hf x
  | succ m ih => exact ((ih x).add (ih (x-b^m))).div_const 2

def SlopeBound (C : ℝ) (g : ℝ → ℝ) :=
  ∀ x y, x ≤ y → g y - g x ≤ C*(y-x) ∧ g x - g y ≤ C*(y-x)

lemma SlopeBound.continuous {C : ℝ} {g : ℝ → ℝ} (h : SlopeBound C g) :
    Continuous g := by
  apply LipschitzWith.continuous (K := ⟨|C|, abs_nonneg _⟩)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq]
  change |g x - g y| ≤ |C| * |x-y|
  rcases le_total y x with hxy|hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    obtain ⟨hu,hv⟩ := h _ _ hxy
    have hc := mul_le_mul_of_nonneg_right (le_abs_self C) (sub_nonneg.mpr hxy)
    exact abs_le.mpr ⟨by linarith, hu.trans hc⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
    obtain ⟨hu,hv⟩ := h _ _ hxy
    have hc := mul_le_mul_of_nonneg_right (le_abs_self C) (sub_nonneg.mpr hxy)
    exact abs_le.mpr ⟨by linarith, hv.trans hc⟩

def meanShift (P : ℝ) (n : ℕ) (g : ℝ → ℝ) (x : ℝ) :=
  (∑ j ∈ Finset.range n, g (x + j * P)) / n

theorem mean_trail (P b : ℝ) (n m : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    trail b m (meanShift P n g) x = meanShift P n (trail b m g) x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    simp only [trail, avg, ih, meanShift, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib,
      show ∀ j : ℕ, x - b^m + j * P = x + j * P - b^m by intro; ring]
    ring

theorem mean_shift (P : ℝ) (n : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    meanShift P n g (x+P) - meanShift P n g x = (g (x+n*P) - g x) / n := by
  unfold meanShift
  rw [← sub_div]
  have h := Finset.sum_range_succ' (fun j : ℕ => g (x+j*P)) n
  rw [Finset.sum_range_succ] at h
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, add_zero,
    show ∀ j : ℕ, x + ((j:ℝ)+1) * P = x + P + j * P by intro; ring] at h
  congr 1
  linarith
private theorem mean_bound {C P : ℝ} {g : ℝ → ℝ} (h : ∀ x, g x ≤ C)
    {n : ℕ} (hn : 0 < n) (x : ℝ) : meanShift P n g x ≤ C := by
  unfold meanShift
  rw [div_le_iff₀ (by positivity : (0:ℝ) < n), mul_comm C]
  have he := Finset.sum_le_sum (s := Finset.range n)
      (f := fun j : ℕ => g (x + j * P)) (g := fun _ => C) (fun i _ => h _)
  simpa using he

theorem periodize {b P C M : ℝ} {f g : ℝ → ℝ} {m : ℕ}
    (hp : Function.Periodic f P) (hc : SlopeBound C g)
    (hg : ∀ x, 0 ≤ g x) (hb : ∀ x, g x ≤ M) (he : f = trail b m g) :
    ∃ u, Function.Periodic u P ∧ Continuous u ∧ (∀ z, 0 ≤ u z) ∧ f = trail b m u := by
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hn : ∀ᶠ n in (l : Filter ℕ), 0 < n := (eventually_gt_atTop 0).filter_mono hl
  have ex (x : ℝ) : ∃ y, y ∈ Set.Icc 0 M ∧
      Tendsto (fun n => meanShift P n g x) l (𝓝 y) := by
    apply ultralimit_Icc
    filter_upwards [hn] with n h
    exact ⟨div_nonneg (Finset.sum_nonneg fun _ _ => hg _) (by positivity),
      mean_bound hb h x⟩
  choose u hu htu using ex
  have per : Function.Periodic u P := by
    intro x
    have ha : Tendsto (fun n : ℕ => M / n) l (𝓝 0) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).mono_left hl
    have hz : Tendsto (fun n => meanShift P n g (x+P) - meanShift P n g x) l (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using ha.neg) ha ?_ ?_
      · intro n; dsimp only; rw [mean_shift, ← neg_div]
        exact div_le_div_of_nonneg_right (by linarith [hb x, hg (x + n * P)]) (by positivity)
      · intro n; dsimp only; rw [mean_shift]
        exact div_le_div_of_nonneg_right (by linarith [hg x, hb (x + n * P)]) (by positivity)
    exact sub_eq_zero.mp (tendsto_nhds_unique ((htu (x+P)).sub (htu x)) hz)
  have sc : SlopeBound C u := by
    intro x y hxy
    constructor
    · apply le_of_tendsto ((htu y).sub (htu x))
      filter_upwards [hn] with n h
      change meanShift P n g y - meanShift P n g x ≤ _
      unfold meanShift
      rw [← sub_div, ← Finset.sum_sub_distrib]
      simpa only [meanShift, zero_add] using mean_bound (P := P)
        (g := fun z => g (y+z) - g (x+z)) (C := C*(y-x))
        (fun z => by simpa using (hc _ _ (add_le_add_left hxy z)).1) h 0
    · apply le_of_tendsto ((htu x).sub (htu y))
      filter_upwards [hn] with n h
      change meanShift P n g x - meanShift P n g y ≤ _
      unfold meanShift
      rw [← sub_div, ← Finset.sum_sub_distrib]
      simpa only [meanShift, zero_add] using mean_bound (P := P)
        (g := fun z => g (x+z) - g (y+z)) (C := C*(y-x))
        (fun z => by simpa using (hc _ _ (add_le_add_left hxy z)).2) h 0
  refine ⟨u, per, sc.continuous, fun x => (hu x).1, ?_⟩
  ext x
  refine tendsto_nhds_unique (f := fun n => trail b m (meanShift P n g) x)
    ?_ (tendsto_trail htu b m x)
  apply tendsto_const_nhds.congr'
  filter_upwards [hn] with n h
  rw [mean_trail, ← he, meanShift]
  have ht (j : ℕ) : f (x + j*P) = f x := by simpa only [nsmul_eq_mul] using hp.nsmul j x
  simp only [ht, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]

end Kempton
