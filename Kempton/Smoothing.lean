module

public import Kempton.Rigidity
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Local counting after smoothing by a small copy of the invariant law -/

@[expose] public section
noncomputable section
namespace Kempton
open Filter
open scoped Topology

structure Stationary (b : ℝ) (F : ℝ → ℝ) : Prop where
  mono : Monotone F
  nonneg : ∀ x, 0 ≤ F x
  le_one : ∀ x, F x ≤ 1
  left : ∀ x, x < 0 → F x = 0
  right : ∀ x, 1 / (b - 1) ≤ x → F x = 1
  step : ∀ x, F x = (F (b*x) + F (b*x-1)) / 2

def observe (b x : ℝ) (F : ℝ → ℝ) (n : ℕ) (y : ℝ) :=
  b^n * trail b n F (y + b^n*x)

def zoom (b : ℝ) (k : ℕ) (F : ℝ → ℝ) (t : ℝ) := F (b^k*t)

variable {b x c : ℝ} {F : ℝ → ℝ}

theorem Stationary.finite (hF : Stationary b F) (hb : 1 < b) (n : ℕ) (t : ℝ) :
    trail b n F t = F (t / b^n) := by
  have h : 0 < b := by linarith
  induction n generalizing t with
  | zero => simp [trail]
  | succ n ih =>
    rw [trail, avg, ih, ih, hF.step (t / b^(n+1))]
    rw [show b * (t / b^(n+1)) = t / b^n by rw [pow_succ]; field_simp,
      show t / b^n - 1 = (t - b^n) / b^n by field_simp]

private theorem zoom_avg (hF : Stationary b F) (hb : 1 < b) (k : ℕ) :
    avg (1/b^(k+1)) (zoom b (k+1) F) = zoom b k F := by
  have h : 0 < b := by linarith
  ext z
  unfold avg zoom
  rw [hF.step (b^k*z), mul_sub, mul_one_div_cancel (pow_ne_zero _ h.ne'), pow_succ',
    mul_assoc]

theorem observe_avg (b x a : ℝ) (F : ℝ → ℝ) (n : ℕ) :
    avg a (observe b x F n) = observe b x (avg a F) n := by
  ext z
  unfold observe
  rw [trail_comm]
  simp only [avg, show z-a+b^n*x=z+b^n*x-a by ring]
  ring

theorem observe_mono (hb : 0 < b) (h : Monotone F) (n : ℕ) :
    Monotone (observe b x F n) := fun _ _ hxy =>
  mul_le_mul_of_nonneg_left (trail_mono h n (add_le_add_left hxy _)) (pow_nonneg hb.le _)

theorem observe_factor (hb : 0 < b) (h : Monotone F) (m n : ℕ) (hn : m ≤ n) :
    ∃ g, Monotone g ∧ observe b x F n = trail b m g := by
  obtain ⟨g,hg,he⟩ := trail_factor (b := b) h hn
  refine ⟨fun z => b^n * g (z + b^n*x), fun _ _ hu =>
    mul_le_mul_of_nonneg_left (hg (add_le_add_left hu _)) (pow_nonneg hb.le _), ?_⟩
  ext z
  rw [observe, he, trail_mul, trail_shift]

theorem slope_limit (hb : 1 < b) (hx : HasDerivAt F c x) (z : ℝ) :
    Tendsto (fun n : ℕ => b^n * (F (x+z/b^n) - F x)) atTop (𝓝 (c*z)) := by
  have hp : 0 < b := by linarith
  by_cases hz : z = 0
  · simp [hz]
  have hz' : Tendsto (fun n : ℕ => z / b^n) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hb)
    · exact Eventually.of_forall (fun n => div_ne_zero hz (pow_ne_zero n hp.ne'))
  have ht := (hx.tendsto_slope_zero.comp hz').mul_const z
  refine ht.congr (fun n => ?_)
  simp only [Function.comp, smul_eq_mul]
  field_simp

theorem observe_base (hF : Stationary b F) (hb : 1 < b) (hx : HasDerivAt F c x) :
    LinearLimit c (observe b x F) := by
  intro u v _
  have hp : 0 < b := by linarith
  rw [mul_sub]
  refine ((slope_limit hb hx v).sub (slope_limit hb hx u)).congr ?_
  intro n
  simp only [observe, hF.finite hb, add_div, mul_div_cancel_left₀ _ (pow_ne_zero n hp.ne'),
    add_comm _ x]
  ring

theorem observe_limit (hF : Stationary b F) (hb : 1 < b) (hb' : b < 2)
    (hx : HasDerivAt F c x) (d : Decay b) (k : ℕ) :
    LinearLimit c (observe b x (zoom b k F)) := by
  have hp : 0 < b := by linarith
  induction k with
  | zero =>
    simpa [show zoom b 0 F = F by ext; simp [zoom]] using observe_base hF hb hx
  | succ k ih =>
    have hm : Monotone (zoom b (k+1) F) :=
      fun _ _ h => hF.mono (mul_le_mul_of_nonneg_left h (pow_nonneg hp.le _))
    apply remove_bit hb hb' d (k+1) _ (observe_mono hp hm) (observe_factor hp hm)
    simp only [observe_avg, zoom_avg hF hb]
    exact ih

end Kempton
