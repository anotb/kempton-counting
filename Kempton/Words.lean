module

public import Kempton.Sandwich
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin

/-! # The count uses full binary words, including multiplicities -/

@[expose] public section
noncomputable section
namespace Kempton

/-- Contribution of the word after dilation by b^n, with the first digit
having coefficient b^(n-1) and the last digit having coefficient 1. -/
def value (b : ℝ) {n : ℕ} (w : Fin n → Fin 2) : ℝ :=
  ∑ i : Fin n, b ^ (n - 1 - i.val) * (w i).val

def residue (b x : ℝ) {n : ℕ} (w : Fin n → Fin 2) := b^n * x - value b w

def count (b x u v : ℝ) (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun w : Fin n → Fin 2 =>
    residue b x w ∈ Set.Icc u v)).card

theorem value_cons (b : ℝ) (n : ℕ) (i : Fin 2) (w : Fin n → Fin 2) :
    value b (Fin.cons i w : Fin (n+1) → Fin 2) = b^n * i.val + value b w := by
  unfold value
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel,
    Fin.cons_succ, Fin.val_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [show n - (j.val + 1) = n - 1 - j.val by omega]

theorem trail_words (g : ℝ → ℝ) (b : ℝ) (n : ℕ) (z : ℝ) :
    trail b n g z = (∑ w : Fin n → Fin 2, g (z - value b w)) / 2^n := by
  induction n generalizing z with
  | zero => simp [trail, value]
  | succ n ih =>
    let e := Fin.consEquiv (n := n) (fun _ => Fin 2)
    rw [trail, avg, ih, ih, ← Equiv.sum_comp e (fun w : Fin (n+1) → Fin 2 => g (z - value b w)),
      Fintype.sum_prod_type]
    have eq (i : Fin 2) (w : Fin n → Fin 2) :
        value b (e (i,w)) = b^n*i.val + value b w := value_cons b n i w
    simp only [eq, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
      mul_zero, mul_one, sub_zero, ← sub_sub, pow_succ]
    ring

theorem window_eq (b x u v : ℝ) (n : ℕ) :
    window b x u v n = (b / 2)^n * count b x u v n := by
  classical
  unfold count window
  rw [trail_words, div_pow]
  have hs : (∑ w : Fin n → Fin 2, (Set.Icc u v).indicator (fun _ => (1:ℝ))
      (b^n*x - value b w)) =
      ((Finset.univ.filter (fun w : Fin n → Fin 2 =>
        residue b x w ∈ Set.Icc u v)).card : ℝ) := by
    simp [Set.indicator, residue]
  rw [hs]
  ring

theorem residue_expansion {b : ℝ} (hb : 1 < b) (x : ℝ) {n : ℕ} (w : Fin n → Fin 2) :
    residue b x w = b^n*(x - ∑ i : Fin n, (w i).val / b^(i.val+1)) := by
  have h : 0 < b := by linarith
  rw [residue, mul_sub, Finset.mul_sum, value]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  have he : b^n = b^(n-1-i.val) * b^(i.val+1) := by
    rw [← pow_add, show n-1-i.val+(i.val+1) = n by omega]
  rw [he]; field_simp

end Kempton
