import DegreeTypes

namespace DeterministicSimplicialDegreeTypes

open Finset

private theorem simplexSum_succ (f : ℕ → ℕ) (r : ℕ) :
    simplexSum f (r + 1) = simplexSum f r + simplexSum (fun j => f (j + 1)) r := by
  simpa [simplexSum] using (Finset.sum_choose_succ_mul (fun (j _ : ℕ) => f j) r)

private theorem simplexSum_add (f h : ℕ → ℕ) (r : ℕ) :
    simplexSum (fun j => f j + h j) r = simplexSum f r + simplexSum h r := by
  simp only [simplexSum, Nat.mul_add, sum_add_distrib]

private theorem simplexSum_mono {f h : ℕ → ℕ} (le : ∀ j, f j ≤ h j) (r : ℕ) :
    simplexSum f r ≤ simplexSum h r :=
  sum_le_sum fun j _ => Nat.mul_le_mul_left _ (le j)

private theorem le_simplexSum_last (f : ℕ → ℕ) (r : ℕ) : f r ≤ simplexSum f r := by
  unfold simplexSum
  simpa using (single_le_sum (f := fun j => r.choose j * f j)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self r)))

private theorem g_size_mono (t : ℕ) : Monotone (g t) := by
  apply monotone_nat_of_le_succ
  intro r
  unfold g
  rw [simplexSum_succ]
  omega

private theorem g_age_mono (r : ℕ) : Monotone (fun t => g t r) := by
  apply monotone_nat_of_le_succ
  intro t
  exact simplexSum_mono (fun j => by rw [weight]; omega) r

private theorem exchange_size_for_age (t r : ℕ) : g t (r + 1) ≤ g (t + 1) r := by
  unfold g
  rw [simplexSum_succ]
  simp only [weight, simplexSum_add]
  exact Nat.add_le_add_left (simplexSum_mono
    (fun j => le_simplexSum_last (fun k => weight t (k + 1)) j) r) _

private theorem g_size_two_bounds (t r : ℕ) (hr : 2 ≤ r) :
    g t r ≤ g (t + (r - 2)) 2 := by
  induction r generalizing t with
  | zero => omega
  | succ r ih =>
    by_cases h : r = 1
    · subst r
      simp
    · have hr' : 2 ≤ r := by omega
      calc
        g t (r + 1) ≤ g (t + 1) r := exchange_size_for_age t r
        _ ≤ g ((t + 1) + (r - 2)) 2 := ih (t + 1) hr'
        _ = g (t + (r + 1 - 2)) 2 := by
          congr 1
          omega

private theorem g_root_shift (t : ℕ) : g (t + 1) 0 = g t 1 := by
  simp [g, simplexSum, weight, sum_range_succ]

private theorem g_gap_exact (t : ℕ) : g (t + 1) 1 = g t 2 + weight t 1 := by
  simp [g, simplexSum, weight, sum_range_succ]
  omega

private theorem weight_one_pos (t : ℕ) : 0 < weight t 1 := by
  induction t with
  | zero => simp [weight]
  | succ t ih => rw [weight]; omega

private def kernel : ℕ → ℕ → ℕ
  | 0 => weight 0
  | j + 1 => fun r => simplexSum (fun i => kernel j (i + 1)) r

private theorem kernel_formula (j r : ℕ) :
    kernel (j + 1) r = j.factorial * (j + 1) ^ r := by
  induction j generalizing r with
  | zero =>
    simp [kernel, weight, simplexSum]
  | succ j ih =>
    rw [kernel]
    unfold simplexSum
    simp_rw [ih, pow_succ]
    have binomial : (∑ i ∈ range (r + 1), r.choose i * (j + 1) ^ i) =
        (j + 1 + 1) ^ r := by
      simpa [one_pow, mul_one, mul_comm] using
        (add_pow (j + 1 : ℕ) 1 r).symm
    calc
      (∑ i ∈ range (r + 1), r.choose i *
          (j.factorial * ((j + 1) ^ i * (j + 1)))) =
          (j.factorial * (j + 1)) *
            (∑ i ∈ range (r + 1), r.choose i * (j + 1) ^ i) := by
              rw [mul_sum]
              exact sum_congr rfl fun _ _ => by ac_rfl
      _ = (j + 1).factorial * (j + 1 + 1) ^ r := by
            rw [binomial, Nat.factorial_succ, Nat.mul_comm (j.factorial) (j + 1)]

private theorem kernel_one (j : ℕ) : kernel j 1 = j.factorial := by
  cases j with
  | zero => simp [kernel, weight]
  | succ j => rw [kernel_formula, pow_one, Nat.factorial_succ, Nat.mul_comm]

private theorem weight_expansion (t r : ℕ) :
    weight t r = ∑ j ∈ range (t + 1), t.choose j * kernel j r := by
  induction t generalizing r with
  | zero => simp [kernel]
  | succ t ih =>
    rw [weight, ih r]
    have expanded :
        simplexSum (fun i => weight t (i + 1)) r =
          ∑ j ∈ range (t + 1), t.choose j * kernel (j + 1) r := by
      unfold simplexSum
      simp_rw [ih, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro j _
      change (∑ i ∈ range (r + 1), r.choose i * (t.choose j * kernel j (i + 1))) =
        t.choose j * (∑ i ∈ range (r + 1), r.choose i * kernel j (i + 1))
      rw [Finset.mul_sum]
      exact sum_congr rfl fun _ _ => by ac_rfl
    rw [expanded]
    symm
    simpa using (Finset.sum_choose_succ_mul (fun (j _ : ℕ) => kernel j r) t)

theorem gap_value (m : ℕ) :
    g (m + 1) 1 = g m 2 + ∑ j ∈ range (m + 1), m.choose j * (m - j).factorial := by
  rw [g_gap_exact, weight_expansion]
  simp_rw [kernel_one]
  congr 1
  calc
    (∑ j ∈ range (m + 1), m.choose j * j.factorial) =
        ∑ j ∈ range (m + 1), m.choose (m - j) * (m - j).factorial := by
          exact (sum_range_reflect (fun j => m.choose j * j.factorial) (m + 1)).symm
    _ = ∑ j ∈ range (m + 1), m.choose j * (m - j).factorial := by
        apply sum_congr rfl
        intro j hj
        rw [Nat.choose_symm (by simpa using hj : j ≤ m)]

theorem strict_gap (m : ℕ) : g m 2 < g (m + 1) 1 := by
  rw [g_gap_exact]
  have := weight_one_pos m
  omega

theorem ordered_degree_types (m k : ℕ)
    (hk : k = g (m + 2) 0 ∨ ∃ t r : ℕ, 1 ≤ r ∧ t + r ≤ m + 2 ∧ g t r = k) :
    k = g (m + 1) 1 ∨ k ≤ g m 2 := by
  rcases hk with rfl | ⟨t, r, hr, bound, rfl⟩
  · exact Or.inl (g_root_shift (m + 1))
  · by_cases rone : r = 1
    · subst r
      by_cases top : t = m + 1
      · exact Or.inl (by rw [top])
      · have small : t ≤ m := by omega
        exact Or.inr ((g_age_mono 1 small).trans (g_size_mono m (by decide)))
    · have rlarge : 2 ≤ r := by omega
      exact Or.inr ((g_size_two_bounds t r rlarge).trans (g_age_mono 2 (by omega)))

end DeterministicSimplicialDegreeTypes
