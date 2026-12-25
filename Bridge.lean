import Drops

/-!
The four question and test declarations use the definitions of Formal Conjectures,
specialized to naturals. The source checks compare each declaration separately.
-/
namespace FC345

def subsetSums (A : Set ℕ) : Set ℕ :=
  {n | ∃ B : Finset ℕ, ↑B ⊆ A ∧ n = ∑ i ∈ B, i}

def IsAddComplete (A : Set ℕ) : Prop :=
  ∀ᶠ k in Filter.atTop, k ∈ subsetSums A

def thresholds (A : Set ℕ) : Set ℕ :=
  {m | ∀ n, m ≤ n → n ∈ subsetSums A}

noncomputable def threshold (A : Set ℕ) : ℕ :=
  sInf (thresholds A)

def kthPowers (k : ℕ) : Set ℕ :=
  {x | ∃ n : ℕ, 0 < n ∧ n ^ k = x}

theorem erdos_345 :
    {k : ℕ | 0 < k ∧ ∃ a b : ℕ, IsLeast (thresholds (kthPowers k)) a ∧
      IsLeast (thresholds (kthPowers (k + 1))) b ∧ b < a}.Infinite :=
  Erdos345.erdos_345

theorem kthPowers_isAddComplete : ∀ k : ℕ, 0 < k → IsAddComplete (kthPowers k) := by
  intro k hk
  exact Filter.eventually_atTop.mpr ⟨_, (Erdos345.leastPowerThreshold_spec k hk).1⟩

theorem threshold_eq {A : Set ℕ} {a : ℕ} (h : IsLeast (thresholds A) a) :
    threshold A = a :=
  le_antisymm (Nat.sInf_le h.1) (h.2 (Nat.sInf_mem ⟨a, h.1⟩))

theorem isLeast_thresholds_one : IsLeast (thresholds (kthPowers 1)) 0 :=
  Erdos345.isLeast_thresholds_one

theorem threshold_one : threshold (kthPowers 1) = 0 :=
  threshold_eq isLeast_thresholds_one

theorem convention (k : ℕ) (hk : 0 < k) :
    threshold (kthPowers k) = Erdos345.leastPowerThreshold k :=
  threshold_eq (Erdos345.leastPowerThreshold_spec k hk)

theorem last_exception (k : ℕ) (hk : 2 ≤ k) :
    IsGreatest {n : ℕ | n ∉ subsetSums (kthPowers k)} (threshold (kthPowers k) - 1) := by
  rw [convention k (by omega)]
  have least := Erdos345.leastPowerThreshold_spec k (by omega)
  have pos := Drops.positive hk
  constructor
  · intro hn
    have low : Erdos345.leastPowerThreshold k - 1 ∈ Erdos345.thresholds (Erdos345.kthPowers k) := by
      intro n hn'
      rcases eq_or_ne n (Erdos345.leastPowerThreshold k - 1) with rfl | ne
      · exact hn
      · exact least.1 n (by omega)
    have := least.2 low
    omega
  · intro n hn
    by_contra! h
    exact hn (least.1 n (by omega))

theorem quantitative :
    {i : ℕ | 2 ≤ i ∧ (threshold (kthPowers (i+1)) : ℝ) *
      Real.exp (1536 * (1 + Real.log ((2 * i : ℕ) : ℝ)) ^ 8) <
        (threshold (kthPowers i) : ℝ)}.Infinite := by
  intro fin
  obtain ⟨B,hB⟩ := fin.bddAbove
  obtain ⟨i,hi,lo,gap⟩ := Drops.many (B+1)
  have inc := Real.exp_lt_exp.mpr gap
  unfold Drops.L at inc
  rw [Real.exp_add,
    Real.exp_log (by exact_mod_cast Drops.positive (k := i+1) (by omega)),
    Real.exp_log (by exact_mod_cast Drops.positive lo)] at inc
  have up : i ≤ B := by
    apply hB
    refine ⟨lo, ?_⟩
    rw [convention i (by omega), convention (i+1) (by omega)]
    exact inc
  omega

end FC345
