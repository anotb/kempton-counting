module

public import Kempton.Cesaro
public import Kempton.Periodic

/-! # A one-digit Tauberian step for increasing functions -/

@[expose] public section
noncomputable section
namespace Kempton

open Filter
open scoped Topology

def inc (r : ℝ) (g : ℝ → ℝ) (x : ℝ) := g (x+r) - g x

theorem inc_trail (b : ℝ) (m : ℕ) (r : ℝ) (g : ℝ → ℝ) :
    inc r (trail b m g) = trail b m (inc r g) := by
  ext x
  unfold inc
  rw [trail_sub, trail_shift]

theorem inc_avg (a : ℝ) (r : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    inc r (avg a g) x = avg a (inc r g) x := by
  simp only [inc, avg, show x+r-a=x-a+r by ring]
  ring

def LinearLimit (c : ℝ) (V : ℕ → ℝ → ℝ) : Prop :=
  ∀ x y, x ≤ y → Tendsto (fun n => V n y - V n x) atTop (𝓝 (c*(y-x)))

private theorem lift_bound {b a : ℝ} {V G : ℝ → ℝ} {m : ℕ}
    (hg : Monotone G) (he : V = trail b m G) (x y : ℝ) (h : x ≤ y) :
    0 ≤ G y - G x ∧ G y - G x ≤ 2^m * 2 * (avg a V y - avg a V x) := by
  have hv : Monotone V := he.symm ▸ trail_mono hg m
  refine ⟨sub_nonneg.mpr (hg h), ?_⟩
  have ha : G y - G x ≤ 2^m * (V y - V x) := by
    have hi (z : ℝ) : 0 ≤ inc (y-x) G z := sub_nonneg.mpr (hg (by linarith))
    have hh := trail_charge (b := b) hi m x
    rw [← inc_trail, ← he] at hh
    simpa only [inc, add_sub_cancel] using hh
  rw [mul_assoc]
  refine ha.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold avg
  linarith [hv (sub_le_sub h (le_refl a))]

private theorem lift_limit {b a c r : ℝ} {V G : ℕ → ℝ → ℝ} {m : ℕ}
    (hr : 0 ≤ r) (hprev : LinearLimit c (fun n => avg a (V n)))
    (l : Ultrafilter ℕ) (hl : (l : Filter ℕ) ≤ atTop)
    (hg : ∀ᶠ n in (l : Filter ℕ), Monotone (G n) ∧ V n = trail b m (G n)) :
    ∃ g : ℝ → ℝ, SlopeBound (2^m * 2 * c) g ∧
      (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ 2^m * 2 * (c*r)) ∧
      ∀ x, Tendsto (fun n => inc r (G n) x) l (𝓝 (g x)) := by
  let U (x y : ℝ) (n : ℕ) := 2^m * 2 * (avg a (V n) y - avg a (V n) x)
  have hu (x y : ℝ) (h : x ≤ y) : Tendsto (U x y) l (𝓝 (2^m * 2 * (c*(y-x)))) :=
    ((hprev x y h).const_mul (2^m*2)).mono_left hl
  have hi (x : ℝ) : Tendsto (U x (x+r)) l (𝓝 (2^m * 2 * (c*r))) := by
    simpa using hu x (x+r) (by linarith)
  have ex (x : ℝ) : ∃ z, z ∈ Set.Icc 0 (2^m * 2 * (c*r) + 1) ∧
      Tendsto (fun n => inc r (G n) x) l (𝓝 z) := by
    apply ultralimit_Icc
    filter_upwards [hg, (hi x).eventually (gt_mem_nhds (lt_add_one _))] with n hn h
    obtain ⟨h0,hb⟩ := lift_bound (a := a) hn.1 hn.2 x (x+r) (by linarith)
    exact ⟨h0, hb.trans h.le⟩
  choose g hbox hlim using ex
  refine ⟨g, ?_, fun x => (hbox x).1, ?_, hlim⟩
  · intro x y h
    constructor
    · have hh := hu (x+r) (y+r) (add_le_add_left h r)
      rw [add_sub_add_right_eq_sub, ← mul_assoc] at hh
      refine le_of_tendsto_of_tendsto ((hlim y).sub (hlim x)) hh ?_
      filter_upwards [hg] with n hn
      have h1 := (lift_bound (a := a) hn.1 hn.2 (x+r) (y+r) (by linarith)).2
      change inc r (G n) y - inc r (G n) x ≤ U _ _ n
      unfold inc U
      linarith [hn.1 h]
    · have hh := hu x y h
      rw [← mul_assoc] at hh
      refine le_of_tendsto_of_tendsto ((hlim x).sub (hlim y)) hh ?_
      filter_upwards [hg] with n hn
      have h1 := (lift_bound (a := a) hn.1 hn.2 x y h).2
      change inc r (G n) x - inc r (G n) y ≤ U _ _ n
      unfold inc U
      linarith [hn.1 (add_le_add_left h r)]
  · intro x
    apply le_of_tendsto_of_tendsto (hlim x) (hi x)
    filter_upwards [hg] with n hn
    exact (lift_bound (a := a) hn.1 hn.2 x (x+r) (by linarith)).2

/-- Divisibility of an increasing function by all final digit averages up
to its level is enough to undo the smoothing by one extra digit. -/
theorem remove_bit {b c : ℝ} (hb : 1 < b) (hb' : b < 2) (d : Decay b) (k : ℕ)
    (V : ℕ → ℝ → ℝ) (hmono : ∀ n, Monotone (V n))
    (hfac : ∀ m n : ℕ, m ≤ n → ∃ g, Monotone g ∧ V n = trail b m g)
    (hprev : LinearLimit c (fun n => avg (1 / b^k) (V n))) : LinearLimit c V := by
  intro x y hxy
  rw [tendsto_iff_ultrafilter]
  intro l hl
  let r := y - x
  let a := 1 / b^k
  have hr : 0 ≤ r := sub_nonneg.mpr hxy
  obtain ⟨f,hf,hpos,hbd,hlim⟩ := lift_limit (b := b) (m := 0) (G := V) hr hprev l hl
    (Eventually.of_forall (fun n => ⟨hmono n, rfl⟩))
  have ha (z : ℝ) : avg a f z = c*r := by
    have hx : Tendsto (fun n => avg a (inc r (V n)) z) l (𝓝 (avg a f z)) :=
      ((hlim z).add (hlim (z-a))).div_const 2
    have hy := (hprev z (z+r) (by linarith)).mono_left hl
    rw [add_sub_cancel_left] at hy
    exact tendsto_nhds_unique hx (hy.congr (fun n => inc_avg a r (V n) z))
  let P := 2/b^k
  have hpos' : 0 < b := by linarith
  have : Fact (0 < P) := ⟨by unfold P; positivity⟩
  have per : Function.Periodic f P := by
    intro z
    have h₁ := ha (z+P)
    have h₂ := ha (z+a)
    unfold avg at h₁ h₂
    rw [show z+P-a=z+a by unfold P a; ring] at h₁
    rw [add_sub_cancel_right] at h₂
    linarith
  have fac (m : ℕ) : ∃ g, Function.Periodic g P ∧ Continuous g ∧
      (∀ z, 0 ≤ g z) ∧ f = trail b m g := by
    have ex (n : ℕ) : ∃ g, m ≤ n → Monotone g ∧ V n = trail b m g := by
      by_cases h : m ≤ n
      · obtain ⟨g,hg⟩ := hfac m n h
        exact ⟨g,fun _ => hg⟩
      · exact ⟨V n,fun hn => (h hn).elim⟩
    choose G hG using ex
    have HG : ∀ᶠ n in (l : Filter ℕ), Monotone (G n) ∧ V n = trail b m (G n) := by
      filter_upwards [(eventually_ge_atTop m).filter_mono hl] with n hn
      exact hG n hn
    obtain ⟨g,hg,hp,hm,hL⟩ := lift_limit hr hprev l hl HG
    refine periodize per hg hp hm ?_
    ext z
    refine tendsto_nhds_unique (hlim z) (Tendsto.congr' ?_ (tendsto_trail hL b m z))
    filter_upwards [HG] with n hn
    rw [hn.2, inc_trail]
  have hf0 := periodic_constant per hf.continuous hb hb' d (k := k) rfl fac
  have hfx : f x = c * r := by
    have hv := ha x
    unfold avg at hv
    rw [hf0 x, hf0 (x-a)] at hv
    rw [hf0]
    linarith
  have hz := hlim x
  rw [hfx] at hz
  simpa only [inc, r, add_sub_cancel] using hz

end Kempton
