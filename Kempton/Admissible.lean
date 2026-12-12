module

public import Kempton.Words

/-! # Every counted word extends to a binary expansion -/

@[expose] public section
noncomputable section
namespace Kempton

open Filter Set
open scoped Topology

def lengthI (b : ℝ) := 1/(b-1)

def hull (b : ℝ) := Icc 0 (lengthI b)

def chooseBit (b t : ℝ) : Fin 2 := if b*t ≤ lengthI b then 0 else 1

def move (b t : ℝ) := b*t - (chooseBit b t).val

variable {b x : ℝ}

theorem length_pos (hb : 1 < b) : 0 < lengthI b := by
  unfold lengthI
  exact one_div_pos.mpr (by linarith)

theorem length_rec (hb : 1 < b) : b * lengthI b = lengthI b + 1 := by
  have hp : 0 < b-1 := by linarith
  unfold lengthI
  field_simp
  ring

theorem move_mem (hb : 1 < b) (hb' : b < 2) (hx : x ∈ hull b) : move b x ∈ hull b := by
  have hp : 0 < b := by linarith
  have hh := mul_le_mul_of_nonneg_left hx.2 hp.le
  have hu : 1 ≤ lengthI b := by
    unfold lengthI
    rw [le_div_iff₀ (by linarith : 0 < b-1)]
    linarith
  unfold move chooseBit
  split
  · rename_i hs
    simp only [Fin.val_zero, Nat.cast_zero, sub_zero]
    exact ⟨mul_nonneg hp.le hx.1, hs⟩
  · rename_i hs
    simp only [Fin.val_one, Nat.cast_one]
    exact ⟨by linarith, by linarith [length_rec hb]⟩

theorem iterate_mem (hb : 1 < b) (hb' : b < 2) (hx : x ∈ hull b) (n : ℕ) :
    (move b)^[n] x ∈ hull b := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact move_mem hb hb' ih

def term (b : ℝ) (d : ℕ → Fin 2) (j : ℕ) : ℝ := (d j).val / b^(j+1)

lemma digit_sum (hb : 1 < b) (d : ℕ → Fin 2) :
    Summable (term b d) ∧ ∑' j, term b d j ∈ hull b := by
  have hp : 0 < b := by linarith
  have ht : HasSum (fun j : ℕ => b⁻¹ * b⁻¹^j) (lengthI b) := by
    have hh := (hasSum_geometric_of_lt_one (inv_nonneg.mpr hp.le)
      (inv_lt_one_of_one_lt₀ hb)).mul_left b⁻¹
    have he : b⁻¹ * (1-b⁻¹)⁻¹ = lengthI b := by
      unfold lengthI
      have hd : 0 < b-1 := by linarith
      have ha : 0 < 1-b⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hb)
      field_simp
    rwa [he] at hh
  have h0 (j : ℕ) : 0 ≤ term b d j := by unfold term; positivity
  have h2 (j : ℕ) : term b d j ≤ b⁻¹ * b⁻¹^j := by
    have hi : (d j).val ≤ 1 := Nat.le_of_lt_succ (d j).isLt
    have hc : ((d j).val : ℝ) ≤ 1 := by exact_mod_cast hi
    rw [term, div_eq_mul_inv, ← inv_pow, pow_succ']
    exact mul_le_of_le_one_left (by positivity) hc
  have hs := Summable.of_nonneg_of_le h0 h2 ht.summable
  exact ⟨hs, tsum_nonneg h0, ht.tsum_eq ▸ hs.tsum_le_tsum h2 ht.summable⟩

theorem has_digits (hb : 1 < b) (hb' : b < 2) (hx : x ∈ hull b) :
    ∃ d : ℕ → Fin 2, HasSum (term b d) x := by
  let y (n : ℕ) := (move b)^[n] x
  let d (n : ℕ) := chooseBit b (y n)
  have hp : 0 < b := by linarith
  have hh (n : ℕ) : y n ∈ hull b := iterate_mem hb hb' hx n
  have hy (n : ℕ) : y (n+1) = b*y n - (d n).val := by
    unfold y
    rw [Function.iterate_succ_apply']
    rfl
  have he (n : ℕ) : (∑ i ∈ Finset.range n, term b d i) = x - y n / b^n := by
    induction n with
    | zero => simp [y]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, term, hy, pow_succ]
      field_simp
      ring
  have hz : Tendsto (fun n => y n / b^n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_const_nhds (x := lengthI b)).div_atTop (tendsto_pow_atTop_atTop_of_one_lt hb))
      (fun i => div_nonneg (hh i).1 (by positivity))
      (fun i => div_le_div_of_nonneg_right (hh i).2 (by positivity))
  have hlim := hz.const_sub x
  rw [sub_zero] at hlim
  have hs := (digit_sum hb d).1.hasSum
  exact ⟨d, (tendsto_nhds_unique hs.tendsto_sum_nat
    (hlim.congr fun i => (he i).symm)) ▸ hs⟩

/-- A finite word passes the interval test exactly when an infinite binary
tail completes the displayed expansion with those leading digits. -/
theorem extends_iff (hb : 1 < b) (hb' : b < 2) (x : ℝ) {n : ℕ} (w : Fin n → Fin 2) :
    residue b x w ∈ hull b ↔
    ∃ d : ℕ → Fin 2, x = (∑ i : Fin n, (w i).val / b^(i.val+1)) +
      (∑' j, term b d j) / b^n := by
  have hp : 0 < b := by linarith
  constructor
  · intro h
    obtain ⟨d, hd⟩ := has_digits hb hb' h
    refine ⟨d, ?_⟩
    rw [hd.tsum_eq, residue_expansion hb, mul_div_cancel_left₀ _ (pow_ne_zero n hp.ne')]
    ring
  · rintro ⟨d,h⟩
    rw [residue_expansion hb, h, add_sub_cancel_left, mul_div_cancel₀ _ (pow_ne_zero n hp.ne')]
    exact (digit_sum hb d).2

end Kempton
