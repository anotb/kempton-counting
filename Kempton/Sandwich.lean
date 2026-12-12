module

public import Kempton.Smoothing

/-! # Returning to counts on intervals -/

@[expose] public section
noncomputable section
namespace Kempton
open Filter
open scoped Topology

variable {b x c u v : ℝ} {F : ℝ → ℝ}

def window (b x u v : ℝ) (n : ℕ) :=
  b^n * trail b n (Set.indicator (Set.Icc u v) (fun _ => (1:ℝ))) (b^n*x)

def radius (b : ℝ) (k : ℕ) := (1 / (b - 1) + 1) / b^k

lemma radius_pos (hb : 1 < b) (k : ℕ) : 0 < radius b k := by
  have hp : 0 < b := by linarith
  have hd : 0 < b - 1 := by linarith
  unfold radius
  positivity

lemma radius_limit (hb : 1 < b) : Tendsto (radius b) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hb)

lemma window_nonneg (hb : 1 < b) (n : ℕ) : 0 ≤ window b x u v n := by
  have hp : 0 < b := by linarith
  exact mul_nonneg (pow_nonneg hp.le n)
    (trail_nonneg (fun y => Set.indicator_nonneg (fun _ _ => zero_le_one) y) n _)

lemma LinearLimit.all {V : ℕ → ℝ → ℝ} (h : LinearLimit c V) (x y : ℝ) :
    Tendsto (fun n => V n y - V n x) atTop (𝓝 (c*(y-x))) := by
  rcases le_total x y with hxy | hxy
  · exact h x y hxy
  · simpa only [← mul_neg, neg_sub] using (h y x hxy).neg

private lemma observe_diff (b x u v : ℝ) (n : ℕ) (F : ℝ → ℝ) :
    observe b x F n v - observe b x F n u =
    b^n * trail b n (fun z => F (z+v) - F (z+u)) (b^n*x) := by
  unfold observe
  rw [trail_sub, trail_shift, trail_shift, mul_sub, add_comm v, add_comm u]

lemma window_le (hF : Stationary b F) (hb : 1 < b) (huv : u ≤ v) (n k : ℕ) :
    window b x u v n ≤
      observe b x (zoom b k F) n (-u+radius b k) -
      observe b x (zoom b k F) n (-v-radius b k) := by
  have hp : 0 < b := by linarith
  have hh : 0 < b^k := pow_pos hp k
  have hd := radius_pos hb k
  have he : b^k * radius b k = 1 / (b-1) + 1 := by unfold radius; field_simp
  rw [observe_diff]
  unfold window
  refine mul_le_mul_of_nonneg_left (trail_order (fun z => ?_) n _) (pow_nonneg hp.le _)
  by_cases h : z ∈ Set.Icc u v
  · rw [Set.indicator_of_mem h]
    unfold zoom
    rw [hF.right _ (by nlinarith [mul_le_mul_of_nonneg_left h.1 hh.le]),
        hF.left _ (mul_neg_of_pos_of_neg hh (by linarith [h.2]))]
    norm_num
  · rw [Set.indicator_of_notMem h]
    exact sub_nonneg.mpr (hF.mono (mul_le_mul_of_nonneg_left (by linarith) hh.le))

lemma le_window (hF : Stationary b F) (hb : 1 < b) (n k : ℕ) :
    observe b x (zoom b k F) n (-u-radius b k) -
    observe b x (zoom b k F) n (-v+radius b k) ≤ window b x u v n := by
  have hp : 0 < b := by linarith
  have hh : 0 < b^k := pow_pos hp k
  have hd := radius_pos hb k
  have he : b^k * radius b k = 1 / (b-1) + 1 := by unfold radius; field_simp
  rw [observe_diff]
  unfold window
  refine mul_le_mul_of_nonneg_left (trail_order (fun z => ?_) n _) (pow_nonneg hp.le _)
  unfold zoom
  by_cases h : z ∈ Set.Icc u v
  · rw [Set.indicator_of_mem h]
    exact (sub_le_self _ (hF.nonneg _)).trans (hF.le_one _)
  rw [Set.indicator_of_notMem h]
  simp only [Set.mem_Icc, not_and_or, not_le] at h
  rcases h with h|h
  · rw [hF.left _ (mul_neg_of_pos_of_neg hh (by linarith))]
    exact sub_nonpos.mpr (hF.nonneg _)
  · rw [hF.right (b^k*(z+(-v+radius b k))) (by nlinarith [mul_le_mul_of_nonneg_left h.le hh.le])]
    exact sub_nonpos.mpr (hF.le_one _)

theorem window_zero (hF : Stationary b F) (hb : 1 < b) (hx : HasDerivAt F 0 x)
    (huv : u ≤ v) : Tendsto (window b x u v) atTop (𝓝 0) := by
  have he := (observe_base hF hb hx).all (-v-radius b 0) (-u+radius b 0)
  rw [zero_mul] at he
  have hz : zoom b 0 F = F := by ext; simp [zoom]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (window_nonneg hb) (fun n => by simpa only [hz] using window_le (x := x) hF hb huv n 0)

theorem window_limit (hF : Stationary b F) (hb : 1 < b) (hb' : b < 2)
    (hx : HasDerivAt F c x) (d : Decay b) (huv : u ≤ v) :
    Tendsto (window b x u v) atTop (𝓝 (c*(v-u))) := by
  have hh := observe_limit hF hb hb' hx d
  have hl := radius_limit hb
  rw [tendsto_order]
  constructor
  · intro q hq
    have ht : Tendsto (fun k => c*((-u-radius b k)-(-v+radius b k))) atTop (𝓝 (c*(v-u))) := by
      rw [show v-u = (-u-0)-(-v+0) by ring]
      exact ((hl.const_sub _).sub (hl.const_add _)).const_mul _
    obtain ⟨k,hk⟩ := (ht.eventually (lt_mem_nhds hq)).exists
    filter_upwards [((hh k).all (-v+radius b k) (-u-radius b k)).eventually
      (lt_mem_nhds hk)] with n hn
    exact lt_of_lt_of_le hn (le_window hF hb n k)
  · intro q hq
    have ht : Tendsto (fun k => c*((-u+radius b k)-(-v-radius b k))) atTop (𝓝 (c*(v-u))) := by
      rw [show v-u = (-u+0)-(-v-0) by ring]
      exact ((hl.const_add _).sub (hl.const_sub _)).const_mul _
    obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds hq)).exists
    filter_upwards [((hh k).all (-v-radius b k) (-u+radius b k)).eventually
      (gt_mem_nhds hk)] with n hn
    exact lt_of_le_of_lt (window_le hF hb huv n k) hn

end Kempton
