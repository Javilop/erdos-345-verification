import Erdos345.Conclusion

/-!
Quantitative adjacent drops from the published upper and lower bounds.
The two inputs and their Lean proofs are due to Howe, Huffman, Kohlmeyer and Kruer.
-/

namespace Drops
open Erdos345

theorem positive {k : ℕ} (hk : 2 ≤ k) : 0 < leastPowerThreshold k := by
  by_contra! h
  have ht := (leastPowerThreshold_spec k (by omega)).1
  obtain ⟨B,hB,e⟩ := ht 2 (by omega)
  have hu : B ⊆ {1} := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := hB hx
    have low : y ^ k ≤ 2 := by
      conv_rhs => rw [e]
      exact Finset.single_le_sum (f := fun z : ℕ => z) (fun _ _ => Nat.zero_le _) hx
    have uy : y = 1 := by
      by_contra! no
      have aux : 2^2 ≤ y^k :=
        (Nat.pow_le_pow_left (show 2 ≤ y by omega) 2).trans (Nat.pow_le_pow_right hy hk)
      omega
    simp [uy]
  have small : (∑ b ∈ B, b) ≤ ∑ b ∈ ({1} : Finset ℕ), b :=
    Finset.sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => Nat.zero_le _)
  simp only [Finset.sum_singleton] at small
  omega

noncomputable def L (k : ℕ) := Real.log (leastPowerThreshold k : ℝ)

theorem one_drop (f : ℕ → ℝ) (p q : ℕ) (hp : p ≤ q) (δ : ℝ)
    (gap : f q + ((q:ℝ)-p)*δ < f p) :
    ∃ i, p ≤ i ∧ i < q ∧ f (i+1) + δ < f i := by
  by_contra! h
  have step : ∀ i, p ≤ i → i ≤ q → f p ≤ f i + ((i:ℝ)-p)*δ := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => simp
    | succ i hpi ih =>
      intro hiq
      have hs := h i hpi hiq
      have prior := ih (by omega)
      push_cast
      linarith
  exact not_lt_of_ge (step q hp le_rfl) gap

theorem adjacent (t k : ℕ) (ht : 2 ≤ t) (hk : t+1 ≤ k) (hub : k ≤ 2*(t+1))
    (hgood : leastPowerThreshold k ≤ 256 * (fourierN k) ^ (k+1))
    (hmany : 32768 * logScale (2*(t+1)) ^ 8 ≤ ((shiftedPrimes t).card : ℝ)) :
    ∃ i, t+1 ≤ i ∧ i < k ∧ L (i+1) + 1536 * logScale i ^ 8 < L i := by
  obtain ⟨hc, hr⟩ := many_shifted_primes_half_lower t hmany
  have low := shifted_prime_log_threshold_lower t ht hc
  have up : L k ≤ 512 * ((2*(t+1) : ℕ) : ℝ) * logScale (2*(t+1)) ^ 8 := by
    have pos : 0 < leastPowerThreshold k := positive (by omega)
    exact (Real.log_le_log (by exact_mod_cast pos) (by exact_mod_cast hgood)).trans
      (log_threshold_envelope_le_at_larger (by omega) hub)
  let Q : ℝ := logScale (2*(t+1)) ^ 8
  have hl : (1/2:ℝ) ≤ Real.log 2 := by
    have hm := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hm
    linarith
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have t2 : 2 ≤ (t:ℝ) := by exact_mod_cast ht
  have hbase : 4096 * (t:ℝ) * Q < L (t+1) := by
    exact lt_of_le_of_lt (by
      have prod := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) t)
      have shift := mul_le_mul_of_nonneg_left hl
        (mul_nonneg (Nat.cast_nonneg ((shiftedPrimes t).card / 2)) (Nat.cast_nonneg t))
      dsimp [Q]
      linarith only [prod,shift]) low
  have k2 : (k : ℝ) ≤ ((2*(t+1):ℕ):ℝ) := by exact_mod_cast hub
  push_cast at up k2
  have gap : L k + ((k:ℝ)-((t+1:ℕ):ℝ))*(1536*Q) < L (t+1) := by
    push_cast
    change L k ≤ 512 * (2 * ((t:ℝ)+1)) * Q at up
    have kk := mul_le_mul_of_nonneg_right k2 hQ
    have tt := mul_le_mul_of_nonneg_right t2 hQ
    linarith only [up,hbase,kk,tt,hQ]
  obtain ⟨i, hi, il, hd⟩ := one_drop L (t+1) k hk _ gap
  have le : logScale i ^ 8 ≤ Q := by
    apply pow_le_pow_left₀ _ (logScale_mono (by omega) (by omega))
    exact zero_le_one.trans (logScale_ge_one _ (by omega))
  exact ⟨i,hi,il, by linarith only [le,hd]⟩

theorem many (B : ℕ) :
    ∃ i : ℕ, B ≤ i ∧ 2 ≤ i ∧ L (i+1) + 1536 * logScale i ^ 8 < L i := by
  obtain ⟨K, hK⟩ := good_degrees_threshold_upper_unconditional
  obtain ⟨t,tB,ht,hpr⟩ := shifted_prime_abundance_proved (max B K)
  obtain ⟨k,hk,hb,_,hgood⟩ := hK (t+1) (by omega)
  obtain ⟨i,hi,_,gap⟩ := adjacent t k ht hk hb hgood hpr
  exact ⟨i,by omega,by omega,gap⟩

end Drops
