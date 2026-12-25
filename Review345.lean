import Bridge

open FC345

#print axioms Erdos345.erdos_345
#print axioms Erdos345.leastPowerThreshold_spec
#print axioms Erdos345.intended_of_many_shifted_primes
#print axioms Erdos345.shifted_prime_abundance_proved
#print axioms OAI.LargePrimeGaps.bombieriVinogradov
#print axioms Erdos345.good_degrees_threshold_upper_unconditional
#print axioms Drops.positive
#print axioms Drops.one_drop
#print axioms Drops.adjacent
#print axioms Drops.many
#print axioms FC345.erdos_345
#print axioms FC345.kthPowers_isAddComplete
#print axioms FC345.threshold_eq
#print axioms FC345.isLeast_thresholds_one
#print axioms FC345.threshold_one
#print axioms FC345.convention
#print axioms FC345.last_exception
#print axioms FC345.quantitative

set_option maxHeartbeats 2400000 in
example : True := by
  let _target : Prop := {k : ℕ | 0 ≤ k ∧ ∃ a b : ℕ, IsLeast (thresholds (kthPowers k)) a ∧
      IsLeast (thresholds (kthPowers (k + 1))) b ∧ b < a}.Infinite
  fail_if_success
    have _changed : _target := FC345.erdos_345
  let _target : Prop := {k : ℕ | 0 < k ∧ ∀ a b : ℕ, IsLeast (thresholds (kthPowers k)) a ∧
      IsLeast (thresholds (kthPowers (k + 1))) b ∧ b < a}.Infinite
  fail_if_success
    have _changed : _target := FC345.erdos_345
  let _target : Prop := {k : ℕ | 0 < k ∧ ∃ a b : ℕ, IsGreatest (thresholds (kthPowers k)) a ∧
      IsLeast (thresholds (kthPowers (k + 1))) b ∧ b < a}.Infinite
  fail_if_success
    have _changed : _target := FC345.erdos_345
  let _target : Prop := {k : ℕ | 0 < k ∧ ∃ a b : ℕ, IsLeast (thresholds (kthPowers k)) a ∧
      IsLeast (thresholds (kthPowers (k + 2))) b ∧ b < a}.Infinite
  fail_if_success
    have _changed : _target := FC345.erdos_345
  let _target : Prop := {k : ℕ | 0 < k ∧ ∃ a b : ℕ, IsLeast (thresholds (kthPowers k)) a ∧
      IsLeast (thresholds (kthPowers (k + 1))) b ∧ b ≤ a}.Infinite
  fail_if_success
    have _changed : _target := FC345.erdos_345
  let _target : Prop := {k : ℕ | 0 < k ∧ ∃ a b : ℕ, IsLeast (thresholds (kthPowers k)) a ∧
      IsLeast (thresholds (kthPowers (k + 1))) b ∧ a < b}.Infinite
  fail_if_success
    have _changed : _target := FC345.erdos_345
  let _target : Prop := {k : ℕ | 0 < k ∧ ∃ a b : ℕ, IsLeast (thresholds (kthPowers k)) a ∧
      IsLeast (thresholds (kthPowers (k + 1))) b ∧ b < a}.Finite
  fail_if_success
    have _changed : _target := FC345.erdos_345
  let _target : Prop := ∃ k : ℕ, 0 < k → IsAddComplete (kthPowers k)
  fail_if_success
    have _changed : _target := kthPowers_isAddComplete
  let _target : Prop := ∀ k : ℕ, 0 ≤ k → IsAddComplete (kthPowers k)
  fail_if_success
    have _changed : _target := kthPowers_isAddComplete
  let _target : Prop := ∀ k : ℕ, 0 < k → IsAddComplete (kthPowers (k+1))
  fail_if_success
    have _changed : _target := kthPowers_isAddComplete
  let _target : Prop := IsGreatest (thresholds (kthPowers 1)) 0
  fail_if_success
    have _changed : _target := isLeast_thresholds_one
  let _target : Prop := IsLeast (thresholds (kthPowers 2)) 0
  fail_if_success
    have _changed : _target := isLeast_thresholds_one
  let _target : Prop := threshold (kthPowers 1) = 1
  fail_if_success
    have _changed : _target := threshold_one
  let _target : Prop := threshold (kthPowers 2) = 0
  fail_if_success
    have _changed : _target := threshold_one
  let _target : Prop := {i : ℕ | 1 ≤ i ∧ (threshold (kthPowers (i+1)) : ℝ) *
      Real.exp (1536 * (1 + Real.log ((2 * i : ℕ) : ℝ)) ^ 8) <
        (threshold (kthPowers i) : ℝ)}.Infinite
  fail_if_success
    have _changed : _target := quantitative
  let _target : Prop := {i : ℕ | 2 ≤ i ∧ (threshold (kthPowers (i+1)) : ℝ) *
      Real.exp (1537 * (1 + Real.log ((2 * i : ℕ) : ℝ)) ^ 8) <
        (threshold (kthPowers i) : ℝ)}.Infinite
  fail_if_success
    have _changed : _target := quantitative
  let _target : Prop := {i : ℕ | 2 ≤ i ∧ (threshold (kthPowers (i+1)) : ℝ) *
      Real.exp (1536 * (1 + Real.log ((3 * i : ℕ) : ℝ)) ^ 8) <
        (threshold (kthPowers i) : ℝ)}.Infinite
  fail_if_success
    have _changed : _target := quantitative
  let _target : Prop := {i : ℕ | 2 ≤ i ∧ (threshold (kthPowers (i+1)) : ℝ) *
      Real.exp (1536 * (1 + Real.log ((2 * i : ℕ) : ℝ)) ^ 9) <
        (threshold (kthPowers i) : ℝ)}.Infinite
  fail_if_success
    have _changed : _target := quantitative
  let _target : Prop := {i : ℕ | 2 ≤ i ∧ (threshold (kthPowers (i+2)) : ℝ) *
      Real.exp (1536 * (1 + Real.log ((2 * i : ℕ) : ℝ)) ^ 8) <
        (threshold (kthPowers i) : ℝ)}.Infinite
  fail_if_success
    have _changed : _target := quantitative
  let _target : Prop := {i : ℕ | 2 ≤ i ∧ (threshold (kthPowers (i+1)) : ℝ) *
      Real.exp (1536 * (1 + Real.log ((2 * i : ℕ) : ℝ)) ^ 8) ≤
        (threshold (kthPowers i) : ℝ)}.Infinite
  fail_if_success
    have _changed : _target := quantitative
  let _target : Prop := {i : ℕ | 2 ≤ i ∧ (threshold (kthPowers (i+1)) : ℝ) *
      Real.exp (1536 * (1 + Real.log ((2 * i : ℕ) : ℝ)) ^ 8) <
        (threshold (kthPowers i) : ℝ)}.Finite
  fail_if_success
    have _changed : _target := quantitative
  trivial
