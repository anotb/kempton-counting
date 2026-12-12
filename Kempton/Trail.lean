module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Backwards averaging over the most recent binary digits -/

@[expose] public section
noncomputable section
namespace Kempton

def avg (a : ℝ) (f : ℝ → ℝ) (z : ℝ) := (f z + f (z-a)) / 2

def trail (b : ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f => f
  | n+1, f => avg (b^n) (trail b n f)

variable {b a P : ℝ} {f g : ℝ → ℝ}

theorem avg_periodic (hp : Function.Periodic f P) : Function.Periodic (avg a f) P := by
  intro x
  simp only [avg, show x + P - a = x - a + P by ring, hp x, hp (x-a)]

theorem avg_cont (hf : Continuous f) : Continuous (avg a f) := by
  unfold avg
  fun_prop

theorem avg_nonneg (hf : ∀ z, 0 ≤ f z) (x : ℝ) : 0 ≤ avg a f x :=
  div_nonneg (add_nonneg (hf _) (hf _)) (by norm_num)

theorem avg_mono (hf : Monotone f) : Monotone (avg a f) := by
  intro x y h
  exact div_le_div_of_nonneg_right (add_le_add (hf h) (hf (sub_le_sub h (le_refl a))))
    (by norm_num)

theorem trail_periodic (hp : Function.Periodic f P) (n : ℕ) :
    Function.Periodic (trail b n f) P := by
  induction n with
  | zero => exact hp
  | succ n ih => exact avg_periodic ih

theorem trail_cont (hf : Continuous f) (n : ℕ) : Continuous (trail b n f) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact avg_cont ih

theorem trail_nonneg (hf : ∀ z, 0 ≤ f z) (n : ℕ) : ∀ z, 0 ≤ trail b n f z := by
  induction n with
  | zero => exact hf
  | succ n ih => exact avg_nonneg ih

theorem trail_mono (hf : Monotone f) (n : ℕ) : Monotone (trail b n f) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact avg_mono ih

theorem trail_comm (b : ℝ) (n : ℕ) (a : ℝ) (f : ℝ → ℝ) :
    trail b n (avg a f) = avg a (trail b n f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext x
    rw [trail, ih, trail]
    unfold avg
    rw [show x - b^n - a = x - a - b^n by ring]
    ring

theorem trail_shift (b : ℝ) (n : ℕ) (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    trail b n (fun z => f (z+a)) x = trail b n f (x+a) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [trail, avg, ih, show x - b^n + a = x + a - b^n by ring]

theorem trail_sub (b : ℝ) (n : ℕ) (f g : ℝ → ℝ) (x : ℝ) :
    trail b n (fun z => f z - g z) x = trail b n f x - trail b n g x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [trail, avg, ih]; ring

theorem trail_mul (b : ℝ) (n : ℕ) (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    trail b n (fun z => a * f z) x = a * trail b n f x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [trail, avg, ih]; ring

@[simp] theorem trail_const (b : ℝ) (n : ℕ) (a : ℝ) (x : ℝ) :
    trail b n (fun _ => a) x = a := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [trail, avg, ih]; ring

theorem trail_order (h : ∀ x, f x ≤ g x) (n : ℕ) : ∀ x, trail b n f x ≤ trail b n g x := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro x
    simp only [trail, avg]
    exact div_le_div_of_nonneg_right (add_le_add (ih _) (ih _)) (by norm_num)

theorem trail_charge (hf : ∀ z, 0 ≤ f z) (n : ℕ) (x : ℝ) :
    f x ≤ 2^n * trail b n f x := by
  induction n with
  | zero => simp [trail]
  | succ n ih =>
    have h := trail_nonneg (b := b) hf n (x-b^n)
    rw [trail, avg, pow_succ]
    nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ 2^n) h]

theorem trail_factor (hf : Monotone f) {m n : ℕ} (h : m ≤ n) :
    ∃ g, Monotone g ∧ trail b n f = trail b m g := by
  induction h with
  | refl => exact ⟨f, hf, rfl⟩
  | @step n h ih =>
    obtain ⟨g, hg, he⟩ := ih
    exact ⟨avg (b^n) g, avg_mono hg, by rw [trail, he, trail_comm]⟩

end Kempton
