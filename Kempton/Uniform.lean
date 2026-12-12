module

public import Kempton.Words

/-! # From pointwise interval limits to uniform discrepancy -/

@[expose] public section
noncomputable section
namespace Kempton

open Set Filter
open scoped Topology

theorem count_mono (b x : ℝ) {u v u' v' : ℝ} (hu : u' ≤ u) (hv : v ≤ v') (n : ℕ) :
    count b x u v n ≤ count b x u' v' n := by
  classical
  apply Finset.card_le_card
  intro w hw
  rw [Finset.mem_filter] at hw ⊢
  exact ⟨hw.1, hu.trans hw.2.1, hw.2.2.trans hv⟩

theorem uniform_intervals {G : ℕ → ℝ → ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hpos : ∀ n u v, 0 ≤ G n u v)
    (hmon : ∀ n u v u' v', u' ≤ u → v ≤ v' → G n u v ≤ G n u' v')
    (hlim : ∀ u v, u ≤ v → Tendsto (fun n => G n u v) atTop (𝓝 (c*(v-u))))
    (a b : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u v, a ≤ u → u ≤ v → v ≤ b →
      |G n u v - c*(v-u)| < ε := by
  let d := ε/(10*c)
  have hd : 0 < d := by unfold d; positivity
  have hed : 10*c*d = ε := by unfold d; field_simp
  let K : Set (ℝ × ℝ) := (Icc a b ×ˢ Icc a b) ∩ {p | p.1 ≤ p.2}
  have hK : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_fst continuous_snd)
  let U (N : ℕ) := interior {p : ℝ × ℝ | ∀ n ≥ N, |G n p.1 p.2 - c*(p.2-p.1)| < ε}
  have hi : Monotone U := by
    intro N M hNM
    exact interior_mono (fun p hp n hn => hp n (hNM.trans hn))
  have hcov : K ⊆ ⋃ n, U n := by
    rintro ⟨x,y⟩ ⟨_,hxy⟩
    change x ≤ y at hxy
    have upper := (hlim (x-d) (y+d) (by linarith)).eventually
      (gt_mem_nhds (show c*(y+d-(x-d)) < c*(y+d-(x-d))+ε/2 by linarith))
    have lower : ∀ᶠ n in atTop, c*(y-d-(x+d)) - ε/2 < G n (x+d) (y-d) := by
      by_cases h : x+d ≤ y-d
      · exact (hlim _ _ h).eventually (lt_mem_nhds (by linarith))
      · exact Eventually.of_forall (fun n => by nlinarith [hpos n (x+d) (y-d)])
    obtain ⟨N,hN⟩ := eventually_atTop.1 (upper.and lower)
    refine mem_iUnion.mpr ⟨N,mem_interior_iff_mem_nhds.mpr ?_⟩
    have hv : Ioo (x-d) (x+d) ×ˢ Ioo (y-d) (y+d) ∈ 𝓝 (x,y) :=
      prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
        (Ioo_mem_nhds (by linarith) (by linarith))
    refine mem_of_superset hv ?_
    rintro ⟨u,v⟩ ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ n hn
    change x-d < u at h1
    change u < x+d at h2
    change y-d < v at h3
    change v < y+d at h4
    change |G n u v - c*(v-u)| < ε
    obtain ⟨hu,hl⟩ := hN n hn
    change G n (x-d) (y+d) < c*(y+d-(x-d))+ε/2 at hu
    have h5 := hmon n u v _ _ h1.le h4.le
    have h6 := hmon n _ _ u v h2.le h3.le
    exact abs_lt.mpr ⟨by nlinarith,by nlinarith⟩
  obtain ⟨N,hN⟩ := hK.elim_directed_cover U (fun _ => isOpen_interior) hcov hi.directed_le
  filter_upwards [eventually_ge_atTop N] with n hn u v hu huv hv
  have ht : (u,v) ∈ K := ⟨⟨⟨hu,huv.trans hv⟩,⟨hu.trans huv,hv⟩⟩, huv⟩
  exact interior_subset (hN ht) n hn

end Kempton
