module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # An arithmetic obstruction to a nondecaying Fourier mode -/
@[expose] public section
noncomputable section

open Filter
open scoped Topology Real

namespace Kempton

def error (x : ℝ) : ℝ := x - round x

def Close (b t : ℝ) : Prop :=
  Tendsto (fun n : ℕ => error (b ^ n * t)) atTop (𝓝 0)

private lemma int_abs {z : ℤ} (h : |(z : ℝ)| < 1) : z = 0 := by
  have : |z| < (1 : ℤ) := by exact_mod_cast h
  have := abs_lt.mp this
  omega

private lemma no_integer_orbit {b t : ℝ} (hb : 1 < b) (hb' : b < 2) (ht : t ≠ 0)
    (H : ∀ n : ℕ, ∃ z : ℤ, b ^ n * t = z) : False := by
  have step (k n : ℕ) : ∃ z : ℤ, b ^ n * ((b - 1) ^ k * t) = z := by
    induction k generalizing n with
    | zero => simpa using H n
    | succ k ih =>
      obtain ⟨p, hp⟩ := ih (n + 1)
      obtain ⟨q, hq⟩ := ih n
      refine ⟨p - q, ?_⟩
      rw [Int.cast_sub, ← hp, ← hq, pow_succ, pow_succ]; ring
  have h : 0 < b - 1 := sub_pos.mpr hb
  have lim : Tendsto (fun k : ℕ => (b-1)^k * t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h.le (by linarith)).mul_const t
  obtain ⟨k, hk⟩ := (lim.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by simp))).exists
  obtain ⟨z, hz⟩ := step k 0
  rw [pow_zero, one_mul] at hz
  have h0 := int_abs (z := z) (by rw [← hz]; exact hk)
  exact mul_ne_zero (pow_ne_zero _ h.ne') ht (by rw [hz, h0, Int.cast_zero])

private lemma close_no_ratio {b t : ℝ} (hb : 1 < b) (hb' : b < 2)
    (ht : t ≠ 0) (hc : Close b t) {s : ℕ} (hs : 0 < s)
    {p q : ℤ} (hq : q ≠ 0) (hr : b ^ s * (q : ℝ) = p) : False := by
  let e (n : ℕ) := error (b ^ n * t)
  have he : Tendsto e atTop (𝓝 0) := hc
  have hshift : Tendsto (fun n : ℕ => e (n+s)) atTop (𝓝 0) :=
    he.comp (tendsto_add_atTop_nat s)
  have hl : Tendsto (fun n : ℕ => |(q : ℝ) * e (n+s) - p * e n|) atTop (𝓝 0) := by
    simpa using ((hshift.const_mul (q : ℝ)).sub (he.const_mul (p : ℝ))).abs
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hl.eventually (gt_mem_nhds zero_lt_one))
  have recE (n : ℕ) (hn : N ≤ n) : e (n+s) = b ^ s * e n := by
    have hw : (q : ℝ) * e (n+s) - p * e n =
        ↑(p * round (b ^ n * t) - q * round (b ^ (n+s) * t) : ℤ) := by
      simp only [e, error, Int.cast_sub, Int.cast_mul]
      rw [← hr, pow_add]; ring
    have hz := int_abs (z := p * round (b ^ n * t) - q * round (b ^ (n+s) * t))
      (by rw [← hw]; exact hN n hn)
    rw [hz, Int.cast_zero] at hw
    apply mul_left_cancel₀ (show (q : ℝ) ≠ 0 by exact_mod_cast hq)
    rw [sub_eq_zero.mp hw, ← hr]; ring
  have allzero (n : ℕ) (hn : N ≤ n) : e n = 0 := by
    have mono (k : ℕ) : |e n| ≤ |e (n+k*s)| := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_mul, ← Nat.add_assoc, recE _ (by omega), abs_mul,
          abs_of_pos (pow_pos (by linarith : 0 < b) s)]
        exact ih.trans (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hb.le))
    by_contra hf
    obtain ⟨M,hM⟩ := eventually_atTop.1 (he.abs.eventually (gt_mem_nhds
      (show |(0 : ℝ)| < |e n| by simpa using abs_pos.mpr hf)))
    exact (not_lt_of_ge (mono M)) (hM _ (by nlinarith))
  apply no_integer_orbit hb hb' (mul_ne_zero (pow_ne_zero N (by linarith : b ≠ 0)) ht)
  intro n
  refine ⟨round (b ^ (N+n) * t), ?_⟩
  have hz : b ^ (N+n) * t = round (b ^ (N+n) * t) := sub_eq_zero.mp (allzero _ (by omega))
  rw [← hz, pow_add]; ring

private lemma unequal_powers {b t : ℝ} (hb : 1 < b) (hb' : b < 2)
    (ht : t ≠ 0) (hc : Close b t)
    {i j : ℕ} {p q : ℤ} (h : b ^ i * (p : ℝ) = b ^ j * (q : ℝ))
    (hp : p ≠ 0) (hq : q ≠ 0) : p = q := by
  have bn (n : ℕ) : b ^ n ≠ 0 := pow_ne_zero n (by linarith)
  rcases lt_trichotomy i j with hij|hij|hij
  · exfalso
    apply close_no_ratio hb hb' ht hc (Nat.sub_pos_of_lt hij) hq (p := p)
    apply mul_left_cancel₀ (bn i)
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hij.le, h]
  · subst j
    exact_mod_cast mul_left_cancel₀ (bn i) h
  · exfalso
    apply close_no_ratio hb hb' ht hc (Nat.sub_pos_of_lt hij) hp (p := q)
    apply mul_left_cancel₀ (bn j)
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hij.le, h]

/-- An orbit with vanishing distance to the integers precludes half-integers
on the entire orbit of any nonzero integer, including negative iterates. -/
theorem Close.ne_half {b t : ℝ} (hc : Close b t) (hb : 1 < b) (hb' : b < 2)
    (ht : t ≠ 0) {l : ℤ} (hl : l ≠ 0) (i j : ℕ) :
    Real.cos (π * (b ^ i * l / b ^ j)) ≠ 0 := by
  intro hz
  obtain ⟨k,hk⟩ := Real.cos_eq_zero_iff.mp hz
  have hb0 : 0 < b := by linarith
  have h : b ^ i * ↑(2*l : ℤ) = b ^ j * ↑(2*k+1 : ℤ) := by
    push_cast
    field_simp at hk
    linarith
  have := unequal_powers hb hb' ht hc h (by omega) (by omega)
  omega

theorem close_of_cos {b t : ℝ}
    (h : Tendsto (fun n : ℕ => |Real.cos (π * (b ^ n * t))|) atTop (𝓝 1)) :
    Close b t := by
  have he (x : ℝ) : |error x| ≤ |Real.sin (π * x)| := by
    have hu : |π * error x| ≤ π / 2 := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      have : |error x| ≤ 1/2 := abs_sub_round x
      nlinarith [Real.pi_pos]
    have hv := Real.mul_abs_le_abs_sin hu
    rw [show π * error x = π * x - ↑(round x) * π by unfold error; ring,
      Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
      show π * x - ↑(round x) * π = π * error x by unfold error; ring,
      abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc,
      div_mul_cancel₀ _ Real.pi_ne_zero] at hv
    linarith [abs_nonneg (error x)]
  have hs : Tendsto (fun n : ℕ => |Real.sin (π * (b ^ n * t))|) atTop (𝓝 0) := by
    have H := (((tendsto_const_nhds (x := (1:ℝ))).sub (h.pow 2))).sqrt
    simpa only [one_pow, sub_self, Real.sqrt_zero, sq_abs, ← Real.sin_sq,
      Real.sqrt_sq_eq_abs] using H
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hs.neg) hs
    (fun n => (abs_le.mp (he _)).1) (fun n => (abs_le.mp (he _)).2)

end Kempton
