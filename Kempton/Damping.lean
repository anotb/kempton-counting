module

public import Kempton.Arithmetic

/-! # Every nonzero frequency is damped in the expanding direction -/

@[expose] public section
noncomputable section
namespace Kempton

open Filter
open scoped Topology Real

def wave (x : ℝ) := |Real.cos (π * x)|

def walk (b t : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, wave (b ^ j * t)

@[simp] theorem walk_zero (b t : ℝ) : walk b t 0 = 1 := by simp [walk]

theorem walk_succ (b t : ℝ) (n : ℕ) :
    walk b t (n+1) = walk b t n * wave (b^n*t) := Finset.prod_range_succ _ _

theorem wave_nonneg (t : ℝ) : 0 ≤ wave t := abs_nonneg _

theorem wave_le (t : ℝ) : wave t ≤ 1 := Real.abs_cos_le_one _

theorem walk_nonneg (b t : ℝ) (n : ℕ) : 0 ≤ walk b t n :=
  Finset.prod_nonneg fun _ _ => wave_nonneg _

theorem walk_anti (b t : ℝ) : Antitone (walk b t) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [walk_succ]
  exact mul_le_of_le_one_right (walk_nonneg _ _ _) (wave_le _)

theorem walk_le (b t : ℝ) (n : ℕ) : walk b t n ≤ 1 :=
  (walk_anti b t (Nat.zero_le n)).trans_eq (walk_zero b t)

theorem walk_add (b t : ℝ) (n k : ℕ) :
    walk b t (n+k) = walk b t n * walk b (b^n*t) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, walk_succ, ih, walk_succ b (b^n*t), pow_add, mul_comm (b^n) (b^k),
      mul_assoc (b^k), mul_assoc]

private lemma wave_double (t : ℝ) : 1 - wave (2*t) ≤ 4 * (1-wave t) := by
  have h : 2 * wave t ^ 2 - 1 ≤ wave (2*t) := by
    unfold wave
    rw [sq_abs, ← Real.cos_two_mul, mul_left_comm π]
    exact le_abs_self _
  nlinarith [sq_nonneg (1-wave t)]

/-- A product arbitrarily near one remains near one after doubling. -/
theorem walk_double (b t : ℝ) (n : ℕ) :
    walk b t n * (1 - walk b (2*t) n) ≤ 4 * (1 - walk b t n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [walk_succ, walk_succ, mul_left_comm (b^n) 2]
    set a := walk b t n
    set c := walk b (2*t) n
    set x := wave (b^n*t)
    set y := wave (2*(b^n*t))
    have ha : 0 ≤ a := walk_nonneg _ _ _
    have hc : c ≤ 1 := walk_le _ _ _
    have hx : x ≤ 1 := wave_le _
    have h1 : 1 - c*y ≤ (1 - c) + 4*(1 - x) := by
      have hz : 1-y ≤ 4*(1-x) := wave_double _
      have hy : y ≤ 1 := wave_le _
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hy)]
    calc
      a*x*(1-c*y) ≤ a*(1-c*y) :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ha hx)
          (sub_nonneg.mpr ((mul_le_of_le_one_left (wave_nonneg _) hc).trans (wave_le _)))
      _ ≤ a*((1-c)+4*(1-x)) := mul_le_mul_of_nonneg_left h1 ha
      _ ≤ 4*(1-a*x) := by linarith

/-- The two properties of a normalized absolutely continuous stationary law
used by the arithmetic argument, expressed on its real Fourier modulus. -/
structure Decay (b : ℝ) where
  F : ℝ → ℝ
  zero : F 0 = 1
  cont : ContinuousAt F 0
  step (t : ℝ) : F (b * t) = F t * wave t
  vanish (t : ℝ) (ht : t ≠ 0) :
    Tendsto (fun n : ℕ => F (b^n*t)) atTop (𝓝 0)

theorem Decay.iterate {b : ℝ} (d : Decay b) (t : ℝ) (n : ℕ) :
    d.F (b^n*t) = d.F t * walk b t n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, d.step, ih, walk_succ, mul_assoc]

private theorem Decay.not_root {b : ℝ} (d : Decay b) (hb : 1 < b) (hb' : b < 2)
    {t : ℝ} (ht : t ≠ 0) (hc : Close b t) {l : ℤ} (hl : l ≠ 0) (m : ℕ) :
    d.F (b^m*l) ≠ 0 := by
  have hpos : 0 < b := by linarith
  let y := b^m * (l : ℝ)
  have H : Tendsto (fun n : ℕ => y / b^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hb)
  have hn : d.F 0 ≠ 0 := by rw [d.zero]; norm_num
  obtain ⟨n,hn⟩ := ((d.cont.tendsto.comp H).eventually (eventually_ne_nhds hn)).exists
  have hg : d.F (b^n * (y / b^n)) ≠ 0 := by
    rw [d.iterate]
    refine mul_ne_zero hn (Finset.prod_ne_zero_iff.mpr ?_)
    intro j _
    change |Real.cos (π * (b^j * (y / b^n)))| ≠ 0
    rw [← mul_div_assoc, show b^j*y = b^(j+m)*l by unfold y; rw [pow_add, mul_assoc]]
    exact abs_ne_zero.mpr (hc.ne_half hb hb' ht hl _ _)
  rwa [mul_div_cancel₀ y (pow_ne_zero n hpos.ne')] at hg

/-- All the nonconstant modes on the circle of period 2/b^k die. -/
theorem Decay.damped {b : ℝ} (d : Decay b) (hb : 1 < b) (hb' : b < 2)
    {l : ℤ} (hl : l ≠ 0) {k : ℕ} {t : ℝ} (ht : 2*t = b^k*l) :
    Tendsto (walk b t) atTop (𝓝 0) := by
  have hpos : 0 < b := by linarith
  have ht0 : t ≠ 0 := by
    have : b^k*(l:ℝ) ≠ 0 := mul_ne_zero (pow_ne_zero k hpos.ne') (by exact_mod_cast hl)
    intro hy; apply this; rw [← ht, hy, mul_zero]
  let a := ⨅ n, walk b t n
  have hnon : 0 ≤ a := le_ciInf (walk_nonneg b t)
  have hbd : BddBelow (Set.range (walk b t)) := ⟨0, Set.forall_mem_range.mpr (walk_nonneg b t)⟩
  have hlm : Tendsto (walk b t) atTop (𝓝 a) := tendsto_atTop_ciInf (walk_anti b t) hbd
  rcases hnon.eq_or_lt with rfl'|ha
  · rwa [rfl']
  have hp (n : ℕ) : 0 < walk b t n := ha.trans_le (ciInf_le hbd n)
  have hw : Tendsto (fun n : ℕ => wave (b^n*t)) atTop (𝓝 1) := by
    have h1 := (hlm.comp (tendsto_add_atTop_nat 1)).div hlm ha.ne'
    rw [div_self ha.ne'] at h1
    exact h1.congr (fun n => by simp [Function.comp, walk_succ, (hp n).ne'])
  have hc : Close b t := close_of_cos hw
  obtain ⟨N,hN⟩ := (hlm.eventually (gt_mem_nhds (show a < 10/9 * a by linarith))).exists
  let u := b^N*t
  have h2 : 2*u = b^(N+k)*l := by unfold u; rw [mul_left_comm, ht, pow_add, mul_assoc]
  have hu : d.F (2*u) ≠ 0 := by rw [h2]; exact d.not_root hb hb' ht0 hc hl _
  have hu0 : 2*u ≠ 0 := by rw [h2]; exact mul_ne_zero (pow_ne_zero _ hpos.ne') (by exact_mod_cast hl)
  have dec := (d.vanish (2*u) hu0).div_const (d.F (2*u))
  rw [zero_div] at dec
  obtain ⟨m,hm⟩ := (dec.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))).exists
  simp only [d.iterate, mul_div_cancel_left₀ _ hu] at hm
  have hh : 9/10 < walk b u m := by
    apply lt_of_mul_lt_mul_left _ (hp N).le
    rw [show walk b t N * walk b u m = walk b t (N+m) from (walk_add b t N m).symm]
    refine lt_of_lt_of_le ?_ (ciInf_le hbd (N+m))
    change walk b t N < 10/9*a at hN
    linarith
  exfalso
  nlinarith [walk_double b u m, mul_pos (show 0 < walk b u m by linarith)
    (show 0 < 1/2 - walk b (2*u) m by linarith)]

end Kempton
